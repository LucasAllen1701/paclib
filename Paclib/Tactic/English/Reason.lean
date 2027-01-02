import Paclib.Tactic.Patterns
import Paclib.Tactic.English.Sentence

/-!
# `paclib english`: what a proof is based on

`gather` finds the facts and lemmas of a term, and `usesOf` and `taken` those of a tactic. What only puts facts together, such as `Iff.mp` or
`le_trans`, is left out (`glue`), and so is a rule such as "a larger base gives a larger power" (`isRule`), where the facts that it got are said instead.
-/

namespace Paclib.English

open Lean Meta Elab Paclib.Census

structure PCtx where
  pat : Patterns.Ctx
  eng : Ctx
  /-- the steps that tactics found themselves, with the place of the tactic -/
  found : Array (String × Nat) := #[]

structure PSt where
  pat : Patterns.St := {}
  eng : St := {}
  /-- the steps that the text has proved, with what it said if that was not all of the step. Then the variables and facts that the step got are there too -/
  steps : Array (String × Option (Clause × Array FVarId)) := #[]
  /-- how many of them there are in this part of the proof -/
  count : Nat := 0
  /-- the last fact in the text -/
  last : String := ""
  /-- the induction hypotheses, by what they say -/
  hypotheses : Array String := #[]
  /-- the facts that were shown and have no name of a step, by what they say -/
  shown : Array String := #[]
  /-- the short steps that are said in the last sentence, with their lemmas and what those need -/
  asides : Array (String × Array Doc × Array Doc) := #[]
  /-- the steps that are said later, with the place of the case that they are for -/
  moved : Array (Nat × Syntax) := #[]
  /-- the steps that are said where the proof applies them -/
  inline : Array (String × Syntax) := #[]
  /-- the variables of a step that always stand for the same thing, with its name -/
  names : Std.HashMap FVarId String := {}
  /-- the variables of a case that replace an old one, and that one -/
  replaced : Std.HashMap FVarId FVarId := {}
  /-- the facts and variables of a step that the reader knows from before it -/
  known : Std.HashMap FVarId FVarId := {}
  /-- the proofs for the `?_` that are still to come -/
  holes : Array (List Syntax) := #[]
  /-- the hypotheses that the reader knows, inside a part that becomes one sentence -/
  scope : Option LocalContext := none
  /-- inside a tactic that runs for many goals -/
  many : Bool := false
  /-- the long facts that need a number -/
  long : Std.HashSet String := {}
  found : Array (String × Nat) := #[]
  /-- the lemmas in the text -/
  uses : Array Name := #[]
  /-- the tactics that stay in Lean -/
  inLean : Array String := #[]
  /-- how often something had no English at all -/
  failed : Nat := 0

abbrev P := ReaderT PCtx (StateRefT PSt IO)

/-- Run a function of `Patterns`. -/
def pat {α : Type} (x : Patterns.M α) : P α := do
  let (a, s) ← (x.run (← read).pat).run (← get).pat
  modify fun t => { t with pat := s }
  return a

/-- Go back to the steps of now after `x`. -/
def kept {α : Type} (x : P α) : P α := do
  let s ← get
  let a ← x
  modify fun t => { t with steps := s.steps, scope := s.scope, inline := s.inline, asides := s.asides, hypotheses := s.hypotheses, eng := { t.eng with given := s.eng.given } }
  return a

/-- A part of a proof with its own steps. -/
def part {α : Type} (x : P α) : P α := do
  let s ← get
  set { s with count := 0 }
  let a ← kept x
  modify fun t => { t with count := s.count, last := "" }
  return a

/-! ### What Lean knows -/

/-- A place in a proof: what is known there. -/
structure Place where
  c : ContextInfo
  lctx : LocalContext
  /-- what is to be shown there -/
  goal : Option Expr := none

/-- A goal at a place. -/
structure Goal extends Place where
  id : MVarId
  type : Expr


/-- Give the variables of a step the names that `PSt.names` has. -/
def renamed (names : Std.HashMap FVarId String) (replaced : Std.HashMap FVarId FVarId) (lctx : LocalContext) : LocalContext := Id.run do
  let mut out := lctx
  for d in lctx do
    if let some n := names.get? d.fvarId then
      -- the earlier variable that had this name means the same, or is gone
      for d' in out do
        if d'.index < d.index && d'.fvarId != d.fvarId && cleanName d'.userName == n && !names.contains d'.fvarId then out := out.setUserName d'.fvarId (.mkSimple (n ++ "ₒ"))
      if let some x := replaced.get? d.fvarId then out := out.setUserName x (.mkSimple (n ++ "ₒ"))
      out := out.setUserName d.fvarId (.mkSimple n)
  return out

/-- Write something in English at a place. -/
def at? {α : Type} (p : Place) (x : E α) : P (Option α) := do
  let eng := (← read).eng
  let s := (← get).eng
  let names := (← get).names
  let replaced := (← get).replaced
  try
    let (a, s') ← p.c.runMetaM p.lctx do
      withLCtx p.lctx (← localInstancesOf p.lctx) do
        withLCtx (← apart (renamed names replaced p.lctx)) (← getLocalInstances) do
          (x.run { eng with scope := some p.lctx }).run s
    modify fun t => { t with eng := s' }
    return some a
  catch _ =>
    modify fun t => { t with failed := t.failed + 1 }
    return none

/-- With the values of its holes. -/
def instantiateGoal (m : MetavarContext) (t : Expr) : Expr := (instantiateMVarsCore m t).1

def goalAt (c : ContextInfo) (m : MetavarContext) (g : MVarId) : Option Goal := do
  let d ← m.findDecl? g
  return { c := { c with mctx := m }, lctx := d.lctx, id := g, type := d.type, goal := instantiateGoal m d.type }

/-- The goals before and after a tactic. After it, only those that are new. -/
def effect (it : Syntax) : P (Option (Goal × Array Goal)) := do
  let some r := rangeOf it | return none
  let some (c, ti) := (← read).pat.tacs.get? r | return none
  let some g := ti.goalsBefore.head? | return none
  let some g0 := goalAt c ti.mctxBefore g | return none
  let old := ti.goalsBefore.tail
  let new := (ti.goalsAfter.filter (!old.contains ·)).filterMap (goalAt c ti.mctxAfter ·)
  return some (g0, new.toArray)

def items (by_ : Syntax) : List Syntax := (mainSeq by_).toList

/-- The place of a term, or of the first tactic of a block. -/
def placeOf (e : Syntax) : P (Option Place) := do
  let e := noParens e
  if e.getKind == ``Lean.Parser.Term.byTactic then
    for it in items e do
      if let some (g, _) ← effect it then return some g.toPlace
    return none
  let some r := rangeOf e | return none
  let some (c, ti) := (((← read).pat.terms.get? r).getD #[])[0]? | return none
  return some { c, lctx := ti.lctx }

/-- What the proof `e` proves, and where. -/
def factOf (e : Syntax) : P (Option (Place × Expr)) := do
  let e := noParens e
  if e.getKind == ``Lean.Parser.Term.byTactic then
    for it in items e do
      if let some (g, _) ← effect it then return some (g.toPlace, g.type)
    return none
  if e.getKind == ``Lean.Parser.Term.syntheticHole then
    for it in ((← get).holes[0]?).getD [] do
      if let some (g, _) ← effect it then return some (g.toPlace, g.type)
  let some r := rangeOf e | return none
  for (c, ti) in ((← read).pat.terms.get? r).getD #[] do
    let p : Place := { c, lctx := ti.lctx }
    let t? ← try c.runMetaM ti.lctx (do
        let x ← instantiateMVars ti.expr
        if !(← Meta.isProof x) then return none
        if let some t := ti.expectedType? then
          let t ← instantiateMVars t
          if !t.hasExprMVar then return some t
        return some (← inferType x))
      catch _ => pure none
    if let some t := t? then return some (p, t)
  return none

def claimOf (e : Syntax) : P (Option Clause) := do
  let some (p, t) ← factOf e | return none
  at? p (do clause (← Core.betaReduce (← instantiateMVars t)))

/-! ### What a sentence is based on -/

/-- Lemmas that only put facts together. -/
def glue (n : Name) : Bool :=
  let s := toString n
  ["And", "Or", "Iff", "Eq", "HEq", "Ne", "Exists", "Not", "False", "True", "Classical", "Decidable", "Subtype", "PUnit", "Trans"].contains (toString n.getRoot) ||
  ["LE.le.", "LT.lt.", "GE.ge.", "GT.gt."].any (fun t => s.startsWith t) ||
  ["rfl", "le_rfl", "le_refl", "lt_irrefl", "id", "trivial", "absurd", "congrArg", "congrFun", "congr", "congrArg₂", "congr_arg", "congr_fun", "funext", "funext_iff", "propext", "mt", "not_not",
    "le_trans", "lt_trans", "lt_of_lt_of_le", "lt_of_le_of_lt", "le_of_lt", "le_of_eq", "ne_of_gt", "ne_of_lt", "le_antisymm", "not_le_of_gt", "not_lt_of_ge", "not_lt_of_gt", "Nat.not_le_of_gt", "Nat.not_lt_of_ge", "Nat.not_lt_of_le", "eq_comm", "ne_comm",
    "iff_of_true", "iff_of_false", "by_contra", "by_contradiction", "of_not_not", "false_or_by_contra", "of_eq_true", "forall_congr'", "exists_congr", "inferInstance",
    "Function.comp_apply", "Fact.out", "And.imp", "Set.mem_setOf_eq", "imp_self", "eq_self_iff_true", "true_and", "and_true", "if_pos", "if_neg", "dif_pos", "dif_neg", "apply"].contains s

/-- Rules of algebra that a reader does not need the name of. -/
def basic (n : Name) : Bool :=
  let s := toString n
  let s := match ["Nat.", "Int.", "Real.", "ENNReal.", "Set.", "Finset."].find? (fun p => s.startsWith p) with
    | some p => (s.drop p.length).toString
    | none => s
  ["mul_assoc", "mul_comm", "mul_left_comm", "mul_right_comm", "add_assoc", "add_comm", "add_left_comm", "add_right_comm", "one_mul", "mul_one", "zero_mul", "mul_zero", "zero_add", "add_zero",
    "add_mul", "mul_add", "right_distrib", "left_distrib", "mul_sub", "sub_mul", "sub_self", "sub_zero", "zero_sub", "neg_neg", "neg_mul", "mul_neg", "neg_mul_neg", "neg_zero", "neg_add_rev", "sub_eq_add_neg", "add_sub_cancel_left", "add_sub_cancel_right",
    "sub_add_cancel", "add_sub_cancel", "sub_neg_eq_add", "neg_sub", "pow_succ", "pow_succ'", "pow_zero", "pow_one", "one_pow", "pow_add", "pow_two", "sq", "two_mul", "mul_two", "one_smul", "zero_smul", "smul_zero", "smul_eq_mul", "nsmul_eq_mul", "inv_inv",
    "div_one", "zero_div", "and_assoc", "and_comm", "and_left_comm", "or_comm", "or_assoc", "not_lt", "not_le", "not_and", "not_or", "not_exists", "not_forall", "Classical.not_not", "zero_lt_one", "zero_lt_two", "two_pos", "one_pos", "Nat.cast_zero", "Nat.cast_one"].contains s

def isRel (t : Expr) : Bool :=
  [``Eq, ``LE.le, ``LT.lt, ``GE.ge, ``GT.gt, ``HasSubset.Subset, ``HasSSubset.SSubset, ``Dvd.dvd, ``Iff].any (some · == t.getAppFn.constName?)

/-- Is `n` a rule like `a ≤ b → a ^ n ≤ b ^ n`, that takes a relation to the same relation of larger expressions? Then the facts that it gets say more
than its name. -/
def isRule (n : Name) : MetaM Bool := do
  let some ci := (← getEnv).find? n | return false
  forallTelescope ci.type fun xs t => do
    let rel (t : Expr) : Option (Expr × Expr) := if t.getAppNumArgs ≥ 2 && t.getAppFn.isConst then some (t.appFn!.appArg!, t.appArg!) else none
    let some (a, b) := rel t | return false
    if !isRel t then return false
    let (some f, some g) := (a.getAppFn.constName?, b.getAppFn.constName?) | return false
    if f != g || a.getAppNumArgs != b.getAppNumArgs then return false
    let mut n := 0
    for (x, y) in a.getAppArgs.zip b.getAppArgs do
      if x == y then continue
      let (x, y) := (x.eta, y.eta)
      if !x.isFVar || !y.isFVar then
        if ← (do return !(← isProof x) && (← isClass? (← inferType x)).isNone) then return false else continue
      if (← isClass? (← inferType x)).isSome then continue
      let ok ← xs.anyM fun h => do
        let t ← inferType h
        if !(← isProp t) then return false
        forallTelescope t fun _ t => return isRel t && match rel t with
          | some (c, d) => (c.containsFVar x.fvarId! && d.containsFVar y.fvarId!) || (c.containsFVar y.fvarId! && d.containsFVar x.fvarId!)
          | none => false
      if !ok then return false
      n := n + 1
    return n > 0

/-- The definition at the head of `e`, if it is a rule. -/
def ruleAt (e : Syntax) : P (Option Name) := do
  let some n ← pat (Patterns.spine' e) | return none
  let env := (← read).pat.env
  let n ← Patterns.unalias env n
  let ctx : Core.Context := { fileName := "", fileMap := default }
  let b ← try (do return (← (isRule n).run'.toIO ctx { env }).1) catch _ => pure false
  return if b then some n else none

/-- The fact with what it says, or its number. -/
def refTo (c : Clause) (vars : Array FVarId) : P Ref := do
  if (← get).hypotheses.contains c.key then return { hypothesis with clause := c, vars }
  -- "we have" does not make it a long fact
  let size := width c.whole - (((c.whole.render.splitOn ", we have ").length - 1) * 8)
  if c.key != (← get).last && (isLong c.whole || (size > 60 && (!c.pre.isEmpty || startsWith c.whole ["if "]))) then
    if let some k := (← get).eng.given.get? c.key then return { kind := .place, doc := text s!"({k})", clause := c, vars }
    modify fun t => { t with long := t.long.insert c.key }
  return { kind := .fact, clause := c, vars }

/-- How a fact with a name is called: by the number of the step, as what it says, or by its label. -/
partial def nameRef (p : Place) (x : FVarId) : P (Option Ref) := do
  let some d := p.lctx.find? x | return none
  -- a proof by recursion uses the theorem itself
  if d.isAuxDecl then return some { kind := .place, doc := text "this result for smaller cases" }
  let n := d.userName
  let t := d.type
  let s := cleanName n
  if let some sc := (← get).scope then
    if !sc.contains x then
      -- a fact that a tactic has changed is still the one that the reader knows, but a new one with the same name is not
      let some old := sc.findFromUserName? n | return none
      if p.lctx.contains old.fvarId then return none
      return ← nameRef { p with lctx := sc } old.fvarId
  if let some (_, some (c, _)) := (← get).steps.reverse.find? (·.1 == s) then return some (← refTo c #[x])
  let some o ← at? p (do if ← skipped t then return none else some <$> clause t) | return none
  let some c := o | return none
  let r ← refTo c #[x]
  if let some (_, by_, since) := (← get).asides.reverse.find? (·.1 == s) then return some { r with by_, since }
  if (← get).steps.any (·.1 == s) || (← get).shown.contains c.key then return some r
  return some { r with given := true }

/-- The letter of the object `e`, if it is a set that the proof has a letter for. The first time, the set is marked as one that needs a letter. -/
def letterAt (e : Syntax) : P (Option String) := do
  let some r := rangeOf (noParens e) | return none
  let some (c, ti) := (((← read).pat.terms.get? r).getD #[])[0]? | return none
  let l? ← at? { c, lctx := ti.lctx } do
    let x := (← instantiateMVars ti.expr).consumeMData
    if ← Meta.isProof x then return none
    let l ← letterOf x
    if l.isNone then if let some (key, true) := ← (if x.isAppOfArity `Set.ofPred 2 || x.isAppOfArity `setOf 2 then do setKey (← anonymous x) else pure none) then
      modify fun s => { s with sets := s.sets.map fun n => if n.key == key then { n with isNeeded := true } else n }
    return l
  return l?.join

/-- What `⟨x, h⟩` says about `x`, if it is that `x` is or is not in a set with a letter. -/
def pairFact (e : Syntax) : P (Option Ref) := do
  let #[x, _] := e[1].getSepArgs | return none
  let some (p, t) ← factOf e | return none
  let some r := rangeOf (noParens x) | return none
  let some (_, ti) := (((← read).pat.terms.get? r).getD #[])[0]? | return none
  let c? ← at? p do
    let t ← whnfR (← instantiateMVars t)
    let some t ← if t.isAppOf ``Exists then pure (some t) else unfoldDefinition? t | return none
    if !t.isAppOfArity ``Exists 2 then return none
    let f := (mkApp (t.getArg! 1) (← instantiateMVars ti.expr)).headBeta.consumeMData
    let m := if f.isAppOfArity ``Not 1 then (f.getArg! 0).consumeMData else f
    if !m.isAppOfArity ``Membership.mem 5 || !(← hasLetter (m.getArg! 3).consumeMData) then return none
    -- in the words of the set, this is not a fact that the text has said
    let c ← clause f
    return some ({ c with key := "in a set: " ++ c.key }, (collectFVars {} f).fvarIds)
  let some (some (c, vars)) := c? | return none
  return some { kind := .fact, clause := c, vars }

/-- The conditions on the objects that a lemma needs, such as that `M` is finitely generated, if they are hypotheses of the theorem. -/
def conditions (e : Syntax) : P (Array Ref) := do
  let some r := rangeOf (noParens e) | return #[]
  for (c, ti) in ((← read).pat.terms.get? r).getD #[] do
    let xs ← try c.runMetaM ti.lctx (do
        let e := (← instantiateMVars ti.expr).consumeMData
        let some n := e.getAppFn.constName? | return #[]
        let mut ty := (← getConstInfo n).type
        let mut out := #[]
        for a in e.getAppArgs do
          let .forallE _ _ b bi := ty | break
          if bi.isInstImplicit && (← isProof a) then
            for x in (collectFVars {} a).fvarIds do
              let t ← x.getType
              if (← isClass? t).isSome && (← isProp t) && !out.contains x then out := out.push x
          ty := b
        return out)
      catch _ => pure #[]
    if !xs.isEmpty then return ← xs.filterMapM (nameRef { c, lctx := ti.lctx })
  return #[]

/-- What the name at the place `r` refers to: a hypothesis, or a lemma. Nothing for an object. -/
def refAt (r : Nat × Nat) : P (Option (Array Ref)) := do
  for (c, ti) in ((← read).pat.terms.get? r).getD #[] do
    let h ← try c.runMetaM ti.lctx (do
        let e := (← instantiateMVars ti.expr).consumeMData
        let f := match e.getAppFn with
          | .lam .. => e.eta.getAppFn
          | f => f
        match f with
        | .const n _ => return some (none, n)
        | .fvar x => return some (some (x, ← Meta.isProof f), .anonymous)
        | _ => return none)
      catch _ => pure none
    match h with
    | some (some (x, isProof), _) => 
      if !isProof then return some #[]
      return some (← nameRef { c, lctx := ti.lctx } x).toArray
    | some (none, n) =>
      let n ← Patterns.unalias (← read).pat.env n
      if isInduction (← read).pat.env n then return some #[{ kind := .place, doc := text "induction" }]
      if glue n || (← read).pat.env.isProjectionFn n || isStructureCtor (← read).pat.env n then return some #[]
      if !(← pat (Patterns.provesSomething n)) then return some #[]
      if basic n then return some #[method "algebra"]
      modify fun s => if s.uses.contains n then s else { s with uses := s.uses.push n }
      return some #[{ kind := .lemma, doc := leanName n }]
    | none => continue
  return none
where
  isInduction (env : Environment) (n : Name) : Bool := match n with
    | .str t s => ["rec", "recOn", "induction", "inductionOn"].contains s && (match env.find? t with | some (.inductInfo v) => v.isRec | _ => false)
    | _ => false
  isStructureCtor (env : Environment) (n : Name) : Bool := (env.find? n) matches some (.ctorInfo _)

/-- One word for how a tactic works. -/
def methods : List (String × String) := [
  ("simp", "simplification"), ("simpa", "simplification"), ("simp_all", "simplification"), ("dsimp", "simplification"), ("simp?", "simplification"), ("simp_rw", "rewriting"), ("norm_num1", "a calculation"),
  ("rw", "rewriting"), ("rwa", "rewriting"), ("erw", "rewriting"), ("nth_rw", "rewriting"), ("nth_rewrite", "rewriting"), ("rewrite", "rewriting"), ("grw", "replacing parts by larger or smaller ones"), ("subst", "substitution"), ("subst_vars", "substitution"),
  ("omega", "linear arithmetic"), ("lia", "linear arithmetic"), ("linarith", "linear arithmetic"), ("nlinarith", "arithmetic with products"), ("polyrith", "algebra"), ("bound", "arithmetic"),
  ("linear_combination", "algebra"), ("ring", "algebra"), ("ring_nf", "algebra"), ("ring1", "algebra"), ("abel", "algebra"), ("abel_nf", "algebra"), ("group", "algebra"), ("noncomm_ring", "algebra"), ("module", "algebra"), ("match_scalars", "algebra"),
  ("norm_num", "a calculation"), ("decide", "checking each case"), ("interval_cases", "checking each value"), ("fin_cases", "checking each value"), ("native_decide", "checking each case"),
  ("positivity", "the signs of the parts"), ("gcongr", "comparing the two sides part by part"), ("congr", "comparing the two sides part by part"), ("congr!", "comparing the two sides part by part"), ("field_simp", "clearing denominators"),
  ("grind", "an automatic search"), ("aesop", "an automatic search"), ("tauto", "logic"), ("itauto", "logic"), ("push_neg", "logic"), ("push", "logic"), ("contradiction", "a contradiction between these facts"), ("nofun", "logic"), ("nomatch", "logic"),
  ("fun_prop", "the rules for functions of this kind"), ("continuity", "the rules for continuous functions"), ("measurability", "the rules for measurable sets"), ("finiteness", "the rules for finite numbers"),
  ("push_cast", "changing between kinds of numbers"), ("norm_cast", "changing between kinds of numbers"), ("exact_mod_cast", "changing between kinds of numbers"), ("mod_cast", "changing between kinds of numbers"), ("zify", "changing between kinds of numbers"), ("qify", "changing between kinds of numbers"), ("rify", "changing between kinds of numbers"), ("lift", "changing between kinds of numbers"), ("apply_mod_cast", "changing between kinds of numbers"),
  ("unfold", "the definition"), ("delta", "the definition"), ("change", "the definitions"), ("show", "the definitions"), ("eta_reduce", "the definitions"), ("beta_reduce", "the definitions"),
  ("ext", "comparing elements"), ("ext1", "comparing elements"), ("funext", "comparing values"), ("infer_instance", "the general rules for these objects"), ("split", "looking at each case"), ("split_ifs", "looking at each case"), ("reduce_mod_char", "a calculation"), ("conv", "rewriting"), ("conv_lhs", "rewriting"), ("conv_rhs", "rewriting"), ("compute_degree", "a calculation"), ("compute_degree!", "a calculation"), ("monicity", "a calculation")]

/-- Tactics that say nothing to a reader. -/
def silent : List String := ["classical", "skip", "clear", "rename_i", "rename", "open", "set_option", "revert", "generalizing", "assumption_mod_cast", "clear_value", "letI", "haveI", "swap", "rotate_left", "rotate_right", "pick_goal", "stop", "done", "borelize"]

def isLit (s : Syntax) (t : String) : Bool := s.isAtom && s.getAtomVal.trimAscii.toString == t

/-- The entries of the lists `[a, ← b, -c]` of a tactic. -/
partial def entries (it : Syntax) : Array Syntax := Id.run do
  let k := it.getKind
  if k == ``Lean.Parser.Tactic.location then return #[]
  if k == ``Lean.Parser.Tactic.simpErase || k == ``Lean.Parser.Tactic.simpStar then return #[]
  if k == ``Lean.Parser.Tactic.tacticSeq then return #[]
  if k == ``Lean.Parser.Tactic.simpLemma || k == ``Lean.Parser.Tactic.rwRule then return #[it.getArgs.back!]
  let args := it.getArgs
  if args.size ≥ 3 && isLit args[0]! "[" && firstAtom args.back! == "]" then
    let es := args[1]!.getSepArgs
    return es.flatMap fun e =>
      let es := entries e
      if es.isEmpty && ![``Lean.Parser.Tactic.simpErase, ``Lean.Parser.Tactic.simpStar].contains e.getKind then #[e] else es
  return args.flatMap entries

/-- The term after `using`. -/
partial def usingTerm? (it : Syntax) : Option Syntax := Id.run do
  let args := it.getArgs
  for h : i in [0:args.size] do
    if isLit args[i] "using" then return args[i + 1]?
    if args[i].getKind == ``Lean.Parser.Tactic.tacticSeq then continue
    if let some t := usingTerm? args[i] then return some t
  return none

def isSplit (w : String) : Bool := ["constructor", "by_cases", "by_cases!", "cases", "rcases", "obtain", "intro", "intros", "rintro", "ext", "funext", "split_ifs", "split", "induction", "cases'", "ext1", "fin_cases", "interval_cases"].contains w

def closers : List String := ["exact", "refine", "apply", "rfl", "assumption", "trivial", "exact_mod_cast", "apply_mod_cast", "refine'"]

/-- The tactics that look for facts themselves. -/
def finders : List String := ["gcongr", "omega", "lia", "linarith", "nlinarith", "positivity", "grind", "tauto", "aesop", "itauto", "assumption", "bound", "order"]

/-- The facts that such a tactic took: those in the proof that it made. -/
def taken (it : Syntax) : P (Array Ref) := do
  if (← get).many || !finders.contains (firstAtom it) then return #[]
  let some r := rangeOf it | return #[]
  let some (c, ti) := (← read).pat.tacs.get? r | return #[]
  let some g := ti.goalsBefore.head? | return #[]
  let some g0 := goalAt c ti.mctxBefore g | return #[]
  let at_ := r.1
  let after : ContextInfo := { c with mctx := ti.mctxAfter }
  let fs ← try after.runMetaM g0.lctx (do
      let used := (collectFVars {} (← instantiateMVars (.mvar g))).fvarSet
      g0.lctx.foldlM (init := #[]) fun fs d => do
        if !d.isImplementationDetail && used.contains d.fvarId && (← isProp d.type) && (← isClass? d.type).isNone then return fs.push d.fvarId
        return fs)
    catch _ => pure #[]
  for x in fs do
    if let some d := g0.lctx.find? x then
      let n := cleanName d.userName
      modify fun s => { s with found := s.found.push (n, at_) }
  return (← fs.filterMapM (nameRef g0.toPlace)).foldl (fun a r => addRefs a #[r]) #[]

/-- `x` is about a tactic that runs for many goals, and what it took is only known for one. -/
def forMany {α : Type} (x : P α) : P α := do
  let old := (← get).many
  modify fun s => { s with many := true }
  let a ← x
  modify fun s => { s with many := old }
  return a

mutual

/-- What the proof `e` is made of: facts, lemmas and methods, and the parts that need a proof of their own. -/
partial def gather (e : Syntax) : P (Array Ref × Array Syntax) := do
  let (rs, hs) ← gather' e
  -- the name of a rule is left out if there are facts
  let some n ← ruleAt e | return (rs, hs)
  let isIt (r : Ref) : Bool := r.kind == .lemma && r.doc.render == (leanName n).render
  let others := rs.filter (!isIt ·)
  if hs.isEmpty && !others.any (fun r => r.kind == .fact || r.kind == .place) then return (rs, hs)
  return (others, hs)

/-- `gather` for a part of a proof whose fact is worth saying: "since `n/k · k ≤ n`". -/
partial def stated (e : Syntax) : P (Array Ref × Array Syntax) := do
  let (rs, hs) ← gather e
  if !hs.isEmpty || !rs.any (·.kind == .lemma) || rs.any (!·.by_.isEmpty) then return (rs, hs)
  let some (p, t) ← factOf e | return (rs, hs)
  let some (some c) ← at? p (do
    let t ← Core.betaReduce (← instantiateMVars t)
    if t.hasExprMVar then return none
    return some (← clause t)) | return (rs, hs)
  let vars := (collectFVars {} (instantiateGoal p.c.mctx t)).fvarIds
  let isObj ← at? p (do vars.anyM fun x => return (← roleOf (.fvar x)) == .obj && !(← isType (.fvar x)))
  -- a fact about numbers such as `0 < 2`
  if isObj != some true then return (if vars.isEmpty then #[] else rs, hs)
  if width c.whole > 60 then return (rs, hs)
  let by_ := (rs.filter (·.kind == .lemma)).map (·.doc)
  return ((rs.filter fun r => r.kind == .fact || r.kind == .place).map ({ · with side := true }) ++ #[{ kind := .fact, clause := c, by_, vars }], hs)

partial def gather' (e : Syntax) : P (Array Ref × Array Syntax) := do
  let e := noParens e
  let k := e.getKind
  let all (es : Array Syntax) : P (Array Ref × Array Syntax) := do
    let mut rs := #[]
    for a in es do
      if !(← pat (Patterns.isFact a)) then continue
      let (r, h) ← gather a
      if !h.isEmpty then return (#[], #[e])
      rs := addRefs rs r
    return (rs, #[])
  if k == ``Lean.Parser.Term.byTactic then
    let its := (items e).filter fun it => firstAtom it != "classical"
    if its.length ≤ 3 then if let some rs ← flat its then return (rs, #[])
    return (#[], #[e])
  if k == ``Lean.Parser.Term.syntheticHole then return (#[], #[e])
  if k == ``Lean.Parser.Term.hole || k == `«term‹_›» then return (#[], #[])
  if k == ``Lean.Parser.Term.fun then
    if e[1].getKind == ``Lean.Parser.Term.basicFun then return ← all #[e[1][3]]
    return ← all ((findNodes (·.getKind == ``Lean.Parser.Term.matchAlt) e[1]).map (·[3]))
  if k == ``Lean.Parser.Term.anonymousCtor then
    let r ← all e[1].getSepArgs
    if r.2.isEmpty && r.1.size ≤ 1 && r.1.all (·.kind == .fact) then if let some f ← pairFact e then return (#[f], #[])
    return r
  if k == ``Lean.Parser.Term.structInst then
    return ← all ((findNodes (·.getKind == ``Lean.Parser.Term.structInstFieldDef) e).map (·.getArgs.back!))
  if k == ``Lean.Parser.Term.subst then
    return ← all (e.getArgs.flatMap fun a => if a.getKind == nullKind then a.getArgs.filter (!·.isAtom) else if a.isAtom then #[] else #[a])
  if k == ``Lean.Parser.Term.show then
    let inner := e.getArgs.back!
    if firstAtom inner == "by" then
      let some b := (findNodes (fun s => s.getKind == ``Lean.Parser.Term.byTactic' || s.getKind == ``Lean.Parser.Term.byTactic) inner)[0]? | return (#[], #[e])
      if let some rs ← flat (items b) then return (rs, #[])
      return (#[], #[e])
    return ← gather inner[1]
  if k == ``Lean.calc then
    return ← all ((calcParts e).map (·.2))
  if k == ``termDepIfThenElse || k == ``termIfThenElse || k == ``Lean.Parser.Term.match || k == ``Lean.Parser.Term.have || k == ``Lean.Parser.Term.let ||
      k == ``Lean.Parser.Term.suffices then
    return (#[], #[e])
  gatherApp e (← ruleAt e).isSome

/-- `gather'` for a lemma or a fact with its arguments. For a rule, the facts that it gets are said. -/
partial def gatherApp (e : Syntax) (isRule : Bool) : P (Array Ref × Array Syntax) := do
  let (rs, hs) ← gatherApp' e isRule
  -- what a step always gets is not said again
  if e.getKind == ``Lean.Parser.Term.app && e[0].isIdent then
    if let some (_, some (_, xs)) := (← get).steps.reverse.find? (·.1 == cleanName e[0].getId) then
      let known := (← get).known
      let rec same (n : Nat) (x : FVarId) : Bool := xs.contains x || match n, known.get? x with
        | n + 1, some y => same n y
        | _, _ => false
      return (rs.filter fun r => !(r.vars.size == 1 && r.vars.all (same 8)), hs)
  return (rs, hs)

partial def gatherApp' (e : Syntax) (isRule : Bool) : P (Array Ref × Array Syntax) := do
  let k := e.getKind
  if k == ``Lean.Parser.Term.app then
    let (r, h) ← gather e[0]
    let mut rs := r
    let mut hs := h
    -- "by (2) for `T`"
    if let #[{ kind := .place, .. }] := rs then
      let ls ← e[1].getArgs.filterMapM letterAt
      if !ls.isEmpty then rs := rs.map fun r => { r with doc := r.doc ++ text " for " ++ listOf (ls.map math) }
    for a in e[1].getArgs do
      let (r, h) ← argOf a isRule
      rs := addRefs rs r; hs := hs ++ h
    return (rs, hs)
  if k == `«term_<|_» || k == `«term_$__» then
    let (r, h) ← gather e[0]
    let (r', h') ← argOf e[2] isRule
    return (addRefs r r', h ++ h')
  if k == `«term_|>_» then
    let (r, h) ← argOf e[0] isRule
    let (r', h') ← gather e[2]
    return (addRefs r' r, h ++ h')
  if k == ``Lean.Parser.Term.proj || k == ``Lean.Parser.Term.pipeProj then
    -- Lean does not record what `h.1` is in `h.1.2`, so there its first part decides
    let known := !(((← read).pat.terms.get? ((rangeOf (noParens e[0])).getD (0, 0))).isNone)
    let (r, h) ← if !known || (← pat (Patterns.isFact e[0])) then gather e[0] else pure (#[], #[])
    let mut rs := #[]
    for q in ← pat (Patterns.pieces e[2]) do rs := addRefs rs ((← refAt q).getD #[])
    let mut out := (addRefs rs r, h)
    if k == ``Lean.Parser.Term.pipeProj then
      for a in e[3].getArgs do
        let (r, h) ← argOf a isRule
        out := (addRefs out.1 r, out.2 ++ h)
    return out
  if k == ``Lean.Parser.Term.explicit then return ← gather e[1]
  if k == ``Lean.Parser.Term.explicitUniv then return ← gather e[0]
  if k == ``Lean.Parser.Term.dotIdent then
    let some r := rangeOf e | return (#[], #[])
    return ((← refAt r).getD #[], #[])
  if e.isIdent then
    let ps ← pat (Patterns.pieces e)
    for i in [0:ps.size] do
      let some rs ← refAt (ps[0]!.1, ps[i]!.2) | continue
      if i + 1 == ps.size then return (rs, #[])
      let mut out := rs
      let mut lemmas := #[]
      for j in [i + 1:ps.size] do lemmas := addRefs lemmas ((← refAt ps[j]!).getD #[])
      return (addRefs lemmas out, #[])
    return (#[], #[])
  -- any other term: the proofs in it
  let mut rs := #[]
  let mut hs := #[]
  for a in e.getArgs do
    if a.isAtom || (rangeOf a).isNone then continue
    if ← pat (Patterns.isFact a) then
      let (r, h) ← gather a
      rs := addRefs rs r; hs := hs ++ h
  return (rs, hs)

partial def argOf (a : Syntax) (isStated : Bool) : P (Array Ref × Array Syntax) := do
  let a := if a.getKind == ``Lean.Parser.Term.namedArgument then a[3] else a
  if (noParens a).getKind == ``Lean.Parser.Term.syntheticHole then return (#[], #[noParens a])
  if ← pat (Patterns.isFact a) then (if isStated then stated a else gather a) else return (#[], #[])

/-- The parts `a = b` and their proofs of a `calc`. -/
partial def calcParts (e : Syntax) : Array (Syntax × Syntax) :=
  let sq := (findNodes (fun s => s.getKind == ``Lean.calcSteps) e)[0]?.getD .missing
  (#[sq[0]] ++ sq[1].getArgs).filterMap fun s =>
    if s.getKind == ``Lean.calcFirstStep then (if s[1].getNumArgs ≥ 2 then some (s[0], s[1][1]) else none) else some (s[0], s[2])

/-- What a tactic uses, apart from the goal: its lists, the term after `using`, and the facts that it found. -/
partial def usesOf (it : Syntax) : P (Array Ref × Array Syntax) := do
  let mut rs := #[]
  let mut hs := #[]
  let isArith := ["linarith", "nlinarith", "positivity", "polyrith"].contains (firstAtom it)
  for e in entries it do
    if ← pat (Patterns.isFact e) then
      let (r, h) ← if isArith then stated e else gather e
      rs := addRefs rs r
      hs := hs ++ h
    else if let some n ← pat (Patterns.spine' e) then
      if glue n then continue
      let env := (← read).pat.env
      if (env.find? n).isNone || n.isInternal then continue
      -- a definition, which is unfolded
      let isLemma := env.find? n matches some (.thmInfo _)
      if basic n then
        rs := addRefs rs #[method "algebra"]
        continue
      if isLemma then modify fun s => if s.uses.contains n then s else { s with uses := s.uses.push n }
      -- the text has the meaning of a definition with a phrase
      if !isLemma && (← read).eng.phrases.single.contains n then continue
      rs := addRefs rs #[{ kind := if isLemma then .lemma else .defn, doc := leanName n }]
  return (addRefs rs (← taken it), hs)

/-- A short block of tactics as one reason. Nothing if it is more than that. -/
partial def flat (its : List Syntax) : P (Option (Array Ref)) := do
  let mut rs := #[]
  let mut isPart := false
  for it in its do
    let some r ← flatTac it isPart | return none
    -- what comes next proves facts about the parts
    if ["gcongr", "congr", "congr!"].contains (firstAtom it) then isPart := true
    rs := addRefs rs r
  return some rs

partial def flatTac (it : Syntax) (isPart : Bool := false) : P (Option (Array Ref)) := do
  let k := it.getKind
  let w := firstAtom it
  if k == ``Lean.Parser.Tactic.paren then return ← flat (Patterns.itemsOf it[1]).toList
  if k == ``Lean.Parser.Tactic.«tactic_<;>_» then
    let some a ← flatTac it[0] | return none
    let some b ← forMany (flatTac it[2]) | return none
    return some (addRefs a b)
  if Patterns.isBullet it then return none
  if w == "all_goals" || w == "any_goals" || w == "try" || w == "repeat" then
    let some sq := (findNodes (·.getKind == ``Lean.Parser.Tactic.tacticSeq) it)[0]? | return none
    return ← forMany (flat (Patterns.itemsOf sq).toList)
  if closers.contains w && it.getNumArgs ≥ 2 && w != "rfl" then
    let e := it[1]
    let (r, h) ← if isPart then stated e else gather e
    if !h.isEmpty then return none
    -- `apply` and `refine` may leave goals
    if let some (_, new) ← effect it then if !new.isEmpty then return none
    return some (if w == "exact_mod_cast" || w == "apply_mod_cast" then r.push (method "changing between kinds of numbers") else r)
  if w == "assumption" then return some (← taken it)
  if ["rfl", "trivial", "exact?", "eq_refl"].contains w || silent.contains w then return some #[]
  if isSplit w then
    if w == "intro" || w == "intros" then return some #[]
    if w == "ext" || w == "funext" || w == "ext1" then return some #[method (if w == "funext" then "comparing values" else "comparing elements")]
    if ["by_cases", "by_cases!", "split_ifs", "split", "constructor", "fin_cases", "interval_cases"].contains w then return some (if w == "constructor" then #[] else #[method "looking at each case"])
    return none
  let some (_, m) := methods.find? (·.1 == w) | return none
  let (r, h) ← usesOf it
  if !h.isEmpty then return none
  let mut rs := r
  if let some u := usingTerm? it then
    let (r, h) ← stated u
    if !h.isEmpty then return none
    rs := addRefs r rs
  if w == "linear_combination" then rs := addRefs rs (← gather it.getArgs.back!).1
  return some (addRefs rs #[method m])

end

end Paclib.English
