import Paclib.Tactic.Patterns
import Paclib.Tactic.English.Statement

/-!
# `paclib english`: proofs

Goes through the text of a proof, and asks Lean what each part of it proves. Every `have` becomes a numbered step with its own proof, and the
rest is the proof of the goal.

* A term made of lemmas and facts is one sentence: `(h.trans h').le` with a step `h` and a lemma `h'` is "This follows from step 1 and `h'`".
  Steps are called by their number, hypotheses are written out if they are short, and lemmas keep their names. What only puts facts
  together, such as `Iff.mp` or `le_trans`, is left out (`glue`).
* A part of a term that needs more than that is said on its own: what it proves, and then why.
* A tactic is described by what it did: the new facts, the new goal, or that there is nothing left. So a tactic that this file does not
  know still gives the right goals. How it did that is one word from `methods`, or the tactic in Lean.
-/

namespace Paclib.English

open Lean Meta Elab Paclib.Census

/-- A piece of a proof in English. -/
inductive Block
  | para (d : Doc)
  /-- a numbered step: what it says, and its proof -/
  | step (n : String) (claim : Doc) (proof : Array Block)
  /-- cases, or parts to prove -/
  | list (items : Array (Array Block))
deriving Inhabited

partial def Block.toJson : Block → Json
  | .para d => Json.mkObj [("p", Lean.toJson d.render)]
  | .step n c bs => Json.mkObj [("step", Json.str n), ("claim", Lean.toJson c.render), ("proof", Json.arr (bs.map Block.toJson))]
  | .list is => Json.mkObj [("list", Json.arr (is.map fun bs => Json.arr (bs.map Block.toJson)))]

structure PCtx where
  pat : Patterns.Ctx
  eng : Ctx

structure PSt where
  pat : Patterns.St := {}
  eng : St := {}
  /-- the number of each step that can be used here -/
  steps : Array (String × String) := #[]
  /-- the number of the step that this is in, and how many steps there are in it so far -/
  outer : String := ""
  count : Nat := 0
  /-- the proofs for the `?_` that are still to come -/
  holes : Array (List Syntax) := #[]
  /-- the hypotheses that the reader knows, inside a part that becomes one sentence -/
  scope : Option LocalContext := none
  /-- inside a tactic that runs for many goals -/
  many : Bool := false
  /-- the hypotheses that were called by their names -/
  labels : Std.HashSet String := {}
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
  modify fun t => { t with steps := s.steps, scope := s.scope }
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


/-- Write something in English at a place. -/
def at? {α : Type} (p : Place) (x : E α) : P (Option α) := do
  let eng := (← read).eng
  let s := (← get).eng
  try
    let (a, s') ← p.c.runMetaM p.lctx do
      withLCtx p.lctx (← localInstancesOf p.lctx) do
        withLCtx (← apart p.lctx) (← getLocalInstances) do
          (x.run eng).run s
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

def claimOf (e : Syntax) : P (Option Doc) := do
  let some (p, t) ← factOf e | return none
  return (← at? p (do prop (← Core.betaReduce (← instantiateMVars t)))).map (·.doc)

/-! ### What a sentence is based on -/

inductive RefKind | fact | lemma | method
deriving BEq, Inhabited

structure Ref where
  kind : RefKind
  doc : Doc
deriving Inhabited

def addRefs (a b : Array Ref) : Array Ref := b.foldl (fun a r => if a.any (·.doc.render == r.doc.render) then a else a.push r) a

def method (s : String) : Ref := { kind := .method, doc := text s }

/-- Lemmas that only put facts together. -/
def glue (n : Name) : Bool :=
  let s := toString n
  ["And", "Or", "Iff", "Eq", "HEq", "Ne", "Exists", "Not", "False", "True", "Classical", "Decidable", "Subtype", "PUnit", "Trans"].contains (toString n.getRoot) ||
  ["LE.le.", "LT.lt.", "GE.ge.", "GT.gt."].any (fun t => s.startsWith t) ||
  ["rfl", "le_rfl", "le_refl", "lt_irrefl", "id", "trivial", "absurd", "congrArg", "congrFun", "congr", "congrArg₂", "congr_arg", "congr_fun", "funext", "funext_iff", "propext", "mt", "not_not",
    "le_trans", "lt_trans", "lt_of_lt_of_le", "lt_of_le_of_lt", "le_of_lt", "le_of_eq", "ne_of_gt", "ne_of_lt", "le_antisymm", "eq_comm", "ne_comm",
    "iff_of_true", "iff_of_false", "by_contra", "by_contradiction", "of_not_not", "false_or_by_contra", "of_eq_true", "forall_congr'", "exists_congr", "inferInstance",
    "Function.comp_apply", "Fact.out", "And.imp", "Set.mem_setOf_eq", "imp_self", "eq_self_iff_true", "true_and", "and_true", "if_pos", "if_neg", "dif_pos", "dif_neg", "apply"].contains s

def isStepName (n : String) : P (Option String) := return ((← get).steps.reverse.find? (·.1 == n)).map (·.2)

/-- How a fact with a name is called: by the number of the step, as what it says, or by its label. -/
partial def nameRef (p : Place) (x : FVarId) : P (Option Ref) := do
  let some d := p.lctx.find? x | return none
  -- a proof by recursion uses the theorem itself
  if d.isAuxDecl then return some { kind := .fact, doc := text "this result for smaller cases" }
  let n := d.userName
  let t := d.type
  let s := cleanName n
  if let some sc := (← get).scope then
    if !sc.contains x then
      -- a fact that a tactic has changed is still the one that the reader knows, but a new one with the same name is not
      let some old := sc.findFromUserName? n | return none
      if p.lctx.contains old.fvarId then return none
      return ← nameRef { p with lctx := sc } old.fvarId
  if let some k ← isStepName s then return some { kind := .fact, doc := text s!"step {k}" }
  let some o ← at? p (do condOrFact t) | return none
  let some o := o | return none
  if isLong o.doc && !n.hasMacroScopes && n != `a then
    modify fun t => { t with labels := t.labels.insert s }
    -- a short fact without a name can become long, when a variable is replaced by its value
    if (← get).eng.given.contains s then return some { kind := .fact, doc := math s }
  return some { kind := .fact, doc := if o.doc.isMath then o.doc else text "the fact that " ++ o.doc }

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
      if glue n || (← read).pat.env.isProjectionFn n || isStructureCtor (← read).pat.env n then return some #[]
      if !(← pat (Patterns.provesSomething n)) then return some #[]
      modify fun s => if s.uses.contains n then s else { s with uses := s.uses.push n }
      return some #[{ kind := .lemma, doc := lean (shortName n) }]
    | none => continue
  return none
where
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

def isSplit (w : String) : Bool := ["constructor", "by_cases", "cases", "rcases", "obtain", "intro", "intros", "rintro", "ext", "funext", "split_ifs", "split", "induction", "cases'", "ext1", "fin_cases", "interval_cases"].contains w

def closers : List String := ["exact", "refine", "apply", "rfl", "assumption", "trivial", "exact_mod_cast", "apply_mod_cast", "refine'"]

/-- The tactics that look for facts themselves. -/
def finders : List String := ["omega", "lia", "linarith", "nlinarith", "positivity", "grind", "tauto", "aesop", "itauto", "assumption", "bound", "order"]

/-- The facts that such a tactic took: those in the proof that it made. -/
def taken (it : Syntax) : P (Array Ref) := do
  if (← get).many || !finders.contains (firstAtom it) then return #[]
  let some r := rangeOf it | return #[]
  let some (c, ti) := (← read).pat.tacs.get? r | return #[]
  let some g := ti.goalsBefore.head? | return #[]
  let some g0 := goalAt c ti.mctxBefore g | return #[]
  let after : ContextInfo := { c with mctx := ti.mctxAfter }
  let fs ← try after.runMetaM g0.lctx (do
      let used := (collectFVars {} (← instantiateMVars (.mvar g))).fvarSet
      g0.lctx.foldlM (init := #[]) fun fs d => do
        if !d.isImplementationDetail && used.contains d.fvarId && (← isProp d.type) && (← isClass? d.type).isNone then return fs.push d.fvarId
        return fs)
    catch _ => pure #[]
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
  if k == ``Lean.Parser.Term.anonymousCtor then return ← all e[1].getSepArgs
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
  if k == ``Lean.Parser.Term.app then
    let (r, h) ← gather e[0]
    let mut rs := r
    let mut hs := h
    for a in e[1].getArgs do
      let (r, h) ← argOf a
      rs := addRefs rs r; hs := hs ++ h
    return (rs, hs)
  if k == `«term_<|_» || k == `«term_$__» then
    let (r, h) ← gather e[0]
    let (r', h') ← argOf e[2]
    return (addRefs r r', h ++ h')
  if k == `«term_|>_» then
    let (r, h) ← argOf e[0]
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
        let (r, h) ← argOf a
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

partial def argOf (a : Syntax) : P (Array Ref × Array Syntax) := do
  let a := if a.getKind == ``Lean.Parser.Term.namedArgument then a[3] else a
  if (noParens a).getKind == ``Lean.Parser.Term.syntheticHole then return (#[], #[noParens a])
  if ← pat (Patterns.isFact a) then gather a else return (#[], #[])

/-- The parts `a = b` and their proofs of a `calc`. -/
partial def calcParts (e : Syntax) : Array (Syntax × Syntax) :=
  let sq := (findNodes (fun s => s.getKind == ``Lean.calcSteps) e)[0]?.getD .missing
  (#[sq[0]] ++ sq[1].getArgs).filterMap fun s =>
    if s.getKind == ``Lean.calcFirstStep then (if s[1].getNumArgs ≥ 2 then some (s[0], s[1][1]) else none) else some (s[0], s[2])

/-- What a tactic uses, apart from the goal: its lists, the term after `using`, and the facts that it found. -/
partial def usesOf (it : Syntax) : P (Array Ref × Array Syntax) := do
  let mut rs := #[]
  let mut hs := #[]
  for e in entries it do
    if ← pat (Patterns.isFact e) then
      let (r, h) ← gather e
      rs := addRefs rs r
      hs := hs ++ h
    else if let some n ← pat (Patterns.spine' e) then
      if glue n then continue
      let env := (← read).pat.env
      if (env.find? n).isNone || n.isInternal then continue
      -- a definition, which is unfolded
      let isLemma := env.find? n matches some (.thmInfo _)
      if isLemma then modify fun s => if s.uses.contains n then s else { s with uses := s.uses.push n }
      rs := addRefs rs #[{ kind := .lemma, doc := if isLemma then lean (shortName n) else text "the definition of " ++ lean (shortName n) }]
  return (addRefs rs (← taken it), hs)

/-- A short block of tactics as one reason. Nothing if it is more than that. -/
partial def flat (its : List Syntax) : P (Option (Array Ref)) := do
  let mut rs := #[]
  for it in its do
    let some r ← flatTac it | return none
    rs := addRefs rs r
  return some rs

partial def flatTac (it : Syntax) : P (Option (Array Ref)) := do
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
    let (r, h) ← gather e
    if !h.isEmpty then return none
    -- `apply` and `refine` may leave goals
    if let some (_, new) ← effect it then if !new.isEmpty then return none
    return some (if w == "exact_mod_cast" || w == "apply_mod_cast" then r.push (method "changing between kinds of numbers") else r)
  if w == "assumption" then return some (← taken it)
  if ["rfl", "trivial", "exact?", "eq_refl"].contains w || silent.contains w then return some #[]
  if isSplit w then
    if w == "intro" || w == "intros" then return some #[]
    if w == "ext" || w == "funext" || w == "ext1" then return some #[method (if w == "funext" then "comparing values" else "comparing elements")]
    if ["by_cases", "split_ifs", "split", "constructor", "fin_cases", "interval_cases"].contains w then return some (if w == "constructor" then #[] else #[method "looking at each case"])
    return none
  let some (_, m) := methods.find? (·.1 == w) | return none
  let (r, h) ← usesOf it
  if !h.isEmpty then return none
  let mut rs := r
  if let some u := usingTerm? it then
    let (r, h) ← gather u
    if !h.isEmpty then return none
    rs := addRefs r rs
  if w == "linear_combination" then rs := addRefs rs (← gather it.getArgs.back!).1
  return some (addRefs rs #[method m])

end

/-! ### Sentences -/

/-- Lemmas and facts, and the methods. "The fact that `p` or `q`" comes last, because what follows would read as a part of it. -/
def sortRefs (rs : Array Ref) : Array Doc × Array Doc :=
  let isWords (r : Ref) : Bool := match (r.doc[0]? : Option (Kind × String)) with
    | some (.text, s) => s.startsWith "the fact that "
    | _ => false
  let facts := rs.filter (·.kind != .method)
  ((facts.filter (!isWords ·) ++ facts.filter isWords).map (·.doc), (rs.filter (·.kind == .method)).map (·.doc))

/-- "from `a`, step 1 and `x ∈ s`, by simplification" -/
def reason (rs : Array Ref) : Doc :=
  let (from_, by_) := sortRefs rs
  if from_.isEmpty && by_.isEmpty then text "from the definitions"
  else (if from_.isEmpty then #[] else text "from " ++ listOf from_) ++
    (if by_.isEmpty then #[] else text (if from_.isEmpty then "by " else ", by ") ++ listOf by_)

def follows (rs : Array Ref) : Doc := text "This follows " ++ reason rs ++ text "."

/-- "By `a`, step 1 and simplification, " -/
def byRefs (rs : Array Ref) : Doc :=
  if rs.isEmpty then #[] else
  let (a, b) := sortRefs rs
  text "By " ++ listOf (a ++ b) ++ text ", "

def sentences (ds : Array Doc) : Doc := joinWith (text " ") (text " ") (ds.filter (!·.isEmpty))

/-- Put a sentence in front, in the same paragraph if there is one. -/
def before (d : Doc) (bs : Array Block) : Array Block :=
  if d.isEmpty then bs else
  match bs[0]? with
  | some (Block.para e) => #[Block.para (d ++ text " " ++ e)] ++ bs.extract 1 bs.size
  | _ => #[Block.para d] ++ bs

/-- The variables and facts that are new in `b`, where `goal` is to be shown. -/
def newDecls (a b : LocalContext) (goal : Option Expr := none) : Array LocalDecl := Id.run do
  let mut out := #[]
  for d in b do
    if d.isImplementationDetail || a.contains d.fvarId then continue
    out := out.push d
  -- names that a proof cannot use, unless there is nothing else
  let named := out.filter fun d => !d.userName.hasMacroScopes
  if named.isEmpty then return out
  -- and the variables that the others or the goal are about
  let mut keep : Std.HashSet FVarId := {}
  if let some g := goal then for f in (collectFVars {} g).fvarIds do keep := keep.insert f
  for d in out.reverse do
    if !d.userName.hasMacroScopes || keep.contains d.fvarId then
      keep := keep.insert d.fvarId
      for f in (collectFVars {} d.type).fvarIds do keep := keep.insert f
  return out.filter (keep.contains ·.fvarId)

/-- The names in a text, and the parts of names with dots. -/
def namesIn (s : String) : Std.HashSet String :=
  (s.splitToList fun c => !(isIdentChar c)).foldl (init := {}) fun t w => if w == "" then t else t.insert w

/-- The names that a tactic gives to what is new. -/
def givenNames (it : Syntax) : P (Std.HashSet String) := do
  let t := Patterns.squeeze (← pat (Patterns.textOf it))
  let w := firstAtom it
  if w == "obtain" || w == "have" || w == "replace" then return namesIn ((t.splitOn ":=").headD "")
  if w == "choose" then return namesIn ((t.splitOn " using ").headD "")
  if ["rintro", "intro", "intros", "by_cases", "by_contra", "by_contra!", "ext", "funext"].contains w then return namesIn t
  return namesIn ((t.splitOn " with ").drop 1 |>.getLastD "")

/-- The new facts and variables at `b`. A substitution makes everything again. That is only said for the tactics that really change a fact, with
`changed`, and for the names in `newNames`. -/
def fresh (a b : Place) (changed : Bool := false) (newNames : Std.HashSet String := {}) : P (Array LocalDecl) := do
  let ds := newDecls a.lctx b.lctx b.goal
  let mut out := #[]
  for d in ds do
    if let some d' := a.lctx.findFromUserName? d.userName then
      if !changed && !b.lctx.contains d'.fvarId && !newNames.contains (cleanName d.userName) then continue
      let new ← at? b (do return (← any (← instantiateMVars d.type)).doc.render)
      let old ← at? a (do return (← any (← instantiateMVars d'.type)).doc.render)
      if new == old then continue
    out := out.push d
  return out

def goalDoc (g : Goal) : P Doc := do
  let o ← at? g.toPlace (do prop (← Core.betaReduce (← instantiateMVars g.type)))
  return (o.map (·.doc)).getD (lean "the goal")

def sameGoal (a b : Goal) : P Bool := do
  if a.type == b.type then return true
  return (← goalDoc a).render == (← goalDoc b).render

/-- What the variables of `g0` that are gone in `g` were replaced by: "`l = l₁ ++ l₂`". Lean keeps no record of that, so it is found by comparing
the goals and the facts with the same names. -/
def values (g0 g : Goal) : P (Array Doc) := do
  let gone := g0.lctx.foldl (init := #[]) fun ds d => if d.isImplementationDetail || g.lctx.contains d.fvarId then ds else ds.push d
  let names ← gone.filterMapM fun d => do
    let n? ← at? g0.toPlace (do if (← roleOf d.toExpr) == .obj then return some (← any d.toExpr).doc else return none)
    return n?.join.map (d.fvarId, ·)
  if names.isEmpty then return #[]
  let r ← at? g.toPlace do
    let mut olds : Array Expr := #[]
    let mut holes : Array Expr := #[]
    for d in gone do
      let m ← mkFreshExprMVar ((← instantiateMVars d.type).replaceFVars olds holes)
      olds := olds.push d.toExpr
      holes := holes.push m
    let same (a b : Expr) : MetaM Unit := do
      discard <| withReducible (isDefEq ((← instantiateMVars a).replaceFVars olds holes) (← instantiateMVars b))
    same g0.type g.type
    for d in gone do
      if let some d' := g.lctx.findFromUserName? d.userName then
        if ← isProof d'.toExpr then same d.type d'.type
    let mut out := #[]
    for (x, name) in names do
      let some i := olds.idxOf? (.fvar x) | continue
      let v ← instantiateMVars holes[i]!
      if v.hasExprMVar then continue
      let o ← any v
      -- the same variable, made again
      if v.isFVar && o.doc.render == name.render then continue
      -- a new variable can have the name of the old one
      let taken := g.lctx.any fun d => math (cleanName d.userName) == name
      out := out.push ((if taken then text "the old " else #[]) ++ name ++ (if o.doc.isMath && !taken then math " = " else text " is ") ++ o.doc)
    return out
  return r.getD #[]

def here (vs : Array Doc) : Doc := if vs.isEmpty then #[] else sentence (text "here " ++ listOf vs)

/-- "Let `x ∈ s`. Suppose that …" -/
def suppose (p : Place) (ds : Array LocalDecl) : P Doc := do
  let lets := ds.filter (·.isLet)
  let ds := ds.filter (!·.isLet)
  let a ← at? p (do intros (ds.map (·.toExpr)))
  let mut out := (a.getD #[])
  for d in lets do
    if let some v ← at? p (do any d.value) then
      out := out.push (sentence (text "write " ++ math (cleanName d.userName) ++ text " for " ++ v.doc))
  return sentences out

/-- "`x ∈ s` such that …", or only the facts. -/
def found (p : Place) (ds : Array LocalDecl) : P (Option (Bool × Doc)) := do
  at? p do
    let xs := ds.map (·.toExpr)
    let objs ← xs.filterM fun x => return (← roleOf x) == .obj
    if objs.isEmpty then
      let fs ← xs.filterMapM fun x => do (← condOrFact (← inferType x)).mapM (labelled x)
      return (false, factList fs)
    return (true, ← quantified "" "" xs)

def enough (d : Doc) (lead : Doc := #[]) : Doc := capital (lead ++ text "it is enough to show that " ++ d) ++ text "."

/-- The number of a new step. -/
def newStep : P String := do
  modify fun s => { s with count := s.count + 1 }
  let s ← get
  return s.outer ++ toString s.count

/-- What is done inside step `n`. -/
def inStep {α : Type} (n : String) (x : P α) : P α := do
  let s ← get
  set { s with outer := n ++ ".", count := 0 }
  let a ← kept x
  modify fun t => { t with outer := s.outer, count := s.count }
  return a

/-- The names that the reader knows at a place. -/
def withScope {α : Type} (p : Option Place) (x : P α) : P α := do
  let old := (← get).scope
  if let some p := p then
    modify fun s => { s with scope := some p.lctx }
  let a ← x
  modify fun s => { s with scope := old }
  return a

def isPattern (it : Syntax) : Bool := !(findNodes (fun s => [`Lean.Parser.Term.havePatDecl, `Lean.Parser.Term.letPatDecl].contains s.getKind) it).isEmpty

/-- Nodes of a kind, without looking inside them for more. -/
partial def topNodes (p : Syntax → Bool) (stx : Syntax) : Array Syntax := if p stx then #[stx] else stx.getArgs.flatMap (topNodes p)

mutual

/-- The proof `e`, after the reader has been told what it proves. -/
partial def proofTerm (e : Syntax) : P (Array Block) := kept do
  let e := noParens e
  let k := e.getKind
  if k == ``Lean.Parser.Term.byTactic then return ← tactics (items e)
  let p ← placeOf e
  let (rs, hs) ← withScope p (gather e)
  let isPair := k == ``Lean.Parser.Term.anonymousCtor
  let objs ← if isPair then e[1].getSepArgs.filterM fun a => return !(← pat (Patterns.isFact a)) else pure #[]
  if hs.isEmpty && objs.isEmpty then return #[.para (follows rs)]
  if hs == #[e] || !objs.isEmpty then
    if k == ``Lean.Parser.Term.syntheticHole then
      let some its := (← get).holes[0]? | return #[]
      modify fun s => { s with holes := s.holes.extract 1 s.holes.size }
      return ← tactics its
    if k == ``Lean.Parser.Term.fun then
      if e[1].getKind == ``Lean.Parser.Term.basicFun then
        let body := e[1][3]
        return before (← opening p (← placeOf body)) (← proofTerm body)
      return ← alternatives p (findNodes (·.getKind == ``Lean.Parser.Term.matchAlt) e[1])
    if isPair then
      let facts ← e[1].getSepArgs.filterM fun a => pat (Patterns.isFact a)
      let mut lead : Doc := #[]
      if !objs.isEmpty then
        let ds ← objs.filterMapM fun a => do
          if (noParens a).getKind == ``Lean.Parser.Term.hole then return none
          objDoc a
        if !ds.isEmpty then lead := text "We use " ++ listOf ds ++ text "."
      if hs.isEmpty then
        return #[.para (sentences #[lead, if rs.isEmpty then text "This has the required properties by definition." else text "This has the required properties, which follows " ++ reason rs ++ text "."])]
      return before lead (← parts facts)
    if k == ``Lean.Parser.Term.structInst then
      return ← parts ((findNodes (·.getKind == ``Lean.Parser.Term.structInstFieldDef) e).map (·.getArgs.back!))
    if k == ``Lean.calc then return ← chain e
    if k == ``Lean.Parser.Term.have || k == ``Lean.Parser.Term.let || k == ``Lean.Parser.Term.suffices then
      let body := e.getArgs.back!
      let some a := p | return ← proofTerm body
      let some b ← placeOf body | return ← proofTerm body
      let first ← haveStep e a b
      return first ++ (← proofTerm body)
    if k == ``termDepIfThenElse || k == ``termIfThenElse then
      let args := e.getArgs
      let case (a : Syntax) : P (Array Block) := do return before (← opening p (← placeOf a)) (← proofTerm a)
      return #[.para (text "There are two cases."), .list #[← case args[args.size - 3]!, ← case args[args.size - 1]!]]
    if k == ``Lean.Parser.Term.match then
      return ← alternatives p (topNodes (·.getKind == ``Lean.Parser.Term.matchAlt) e)
    if k == ``Lean.Parser.Term.show then
      let inner := e.getArgs.back!
      if let some b := (findNodes (fun s => s.getKind == ``Lean.Parser.Term.byTactic' || s.getKind == ``Lean.Parser.Term.byTactic) inner)[0]? then
        return ← tactics (items b)
    return ← inLean e
  -- lemmas with parts that need a proof
  if hs.size == 1 then
    let h := hs[0]!
    if let some b ← underFun h then
      return if rs.isEmpty then b else before (capital (byRefs rs ++ text "it is enough to show the following.")) b
    let c ← claimOf h
    let b ← proofTerm h
    return before (match c with | some c => enough c (byRefs rs) | none => byRefs rs) b
  let lead := (if rs.isEmpty then text "It" else byRefs rs ++ text "it") ++ text " is enough to show these facts:"
  return #[.para lead] ++ (← parts hs false)

/-- Each fact and its proof, as a list. -/
partial def parts (es : Array Syntax) (lead : Bool := true) : P (Array Block) := do
  if es.size == 1 then return ← item es[0]!
  return (if lead then #[Block.para (text "We show each part.")] else #[]) ++ #[.list (← es.mapM item)]

partial def item (e : Syntax) : P (Array Block) := do
  if let some b ← underFun e then return b
  let c ← claimOf e
  let b ← proofTerm e
  return before (match c with | some c => sentence c | none => #[]) b

/-- "Let `x ∈ s`. We show that …", for a function with a longer proof. -/
partial def underFun (e : Syntax) : P (Option (Array Block)) := do
  let e := noParens e
  if e.getKind != ``Lean.Parser.Term.fun || e[1].getKind != ``Lean.Parser.Term.basicFun then return none
  let p ← placeOf e
  let body := e[1][3]
  let (_, hs) ← withScope p (gather body)
  if hs.isEmpty then return none
  let some c ← claimOf body | return none
  let q ← if (noParens body).getKind == ``Lean.Parser.Term.syntheticHole then holePlace else placeOf body
  let o ← opening p q
  if o.isEmpty then return none
  return some (before (o ++ text " We show that " ++ c ++ text ".") (← proofTerm body))
where holePlace : P (Option Place) := do
  for it in ((← get).holes[0]?).getD [] do
    if let some (g, _) ← effect it then return some g.toPlace
  return none

/-- An object in the text of a proof. -/
partial def objDoc (a : Syntax) : P (Option Doc) := do
  let some r := rangeOf (noParens a) | return none
  let some (c, ti) := (((← read).pat.terms.get? r).getD #[])[0]? | return none
  return (← at? { c, lctx := ti.lctx } (do any (← instantiateMVars ti.expr))).map (·.doc)

/-- What is new at `b`. -/
partial def opening (a b : Option Place) : P Doc := do
  let (some a, some b) := (a, b) | return #[]
  suppose b (← fresh a b)

partial def alternatives (p : Option Place) (alts : Array Syntax) : P (Array Block) := do
  let is ← alts.mapM fun a => do
    let rhs := a.getArgs.back!
    let isSeq := rhs.getKind == ``Lean.Parser.Tactic.tacticSeq
    let body := if isSeq then (Patterns.itemsOf rhs).toList else []
    let q ← if isSeq then (do for it in body do if let some (g, _) ← effect it then return some g.toPlace
                              return none) else placeOf rhs
    let b ← if isSeq then tactics body else proofTerm rhs
    let head := text "The case " ++ lean (← pat (Patterns.textOf a[1])) ++ text "."
    return before (sentences #[head, ← opening p q]) b
  if is.size == 1 then
    let rhs := alts[0]!.getArgs.back!
    if rhs.getKind != ``Lean.Parser.Tactic.tacticSeq then return before (← opening p (← placeOf rhs)) (← proofTerm rhs)
  return #[.para (text "We look at each case."), .list is]

/-- `calc` -/
partial def chain (e : Syntax) : P (Array Block) := do
  let mut lines := #[]
  for (t, q) in calcParts e do
    let some (p, x) ← factOf q | continue
    let isFirst := lines.isEmpty
    let d ← at? p do
      let x := (← instantiateMVars x).consumeMData
      let o ← prop x
      if isFirst then return o.doc
      let (args, _) ← splitArgs x
      if args.size < 2 then return o.doc
      let op := match t.getArgs[1]? with
        | some a => if a.isAtom then a.getAtomVal.trimAscii.toString else "="
        | none => "="
      return math (op ++ " ") ++ (← any args.back!).doc
    let some d := d | continue
    let (rs, hs) ← withScope (← placeOf q) (gather q)
    let said := (← claimOf q).map fun c => rs.map (·.doc.render) == #[c.render]
    if said == some true then lines := lines.push #[Block.para (d ++ text ", as we know.")]
    else if hs.isEmpty then lines := lines.push #[Block.para (d ++ text ", which follows " ++ reason rs ++ text ".")]
    else lines := lines.push (before (d ++ text ".") (← proofTerm q))
  return #[.para (text "We go from one side to the other:"), .list lines]

/-- A `have`: from the place `a` to the place `b`. -/
partial def haveStep (it : Syntax) (a b : Place) : P (Array Block) := do
  let ds ← fresh a b
  let p? := afterAssign? it
  -- a condition that is there already in another form
  if let #[d] := ds then
    if ← (do
        let r ← at? b (do return (← isClass? d.type).isSome && !(← isProp d.type))
        return r.getD false) then return #[]
  let isObj ← match p? with
    | some q => return_ (!(← pat (Patterns.isFact q)))
    | none => pure false
  if ds.isEmpty then return #[]
  if isObj && ds.any (·.isLet) then return #[.para (← suppose b ds)]
  if isPattern it || ds.size > 1 then
    let some q := p? | return #[.para (← suppose b ds)]
    return ← obtained q b ds
  let d := ds.back!
  let some c ← at? b (do condOrFact d.type) | return #[]
  let some c := c | return #[]
  let n ← newStep
  let proof ← match p? with
    | some q => inStep n (proofTerm q)
    | none => pure #[]
  modify fun s => { s with steps := s.steps.push (cleanName d.userName, n) }
  return #[.step n (sentence c.doc) proof]
where return_ (b : Bool) : P Bool := pure b

/-- The parts of what `q` proves. -/
partial def obtained (q : Syntax) (b : Place) (ds : Array LocalDecl) : P (Array Block) := do
  let some (objs, f) ← found b ds | return #[]
  let say (lead : Doc) : Doc := capital (lead ++ text (if objs then "we get " else "") ++ f) ++ text "."
  let (rs, hs) ← withScope (← placeOf q) (gather q)
  -- taking apart a fact that says the same
  if let #[r] := rs then if hs.isEmpty && !objs && (r.doc.render == f.render || r.doc.render == "the fact that " ++ f.render) then return #[]
  if hs.isEmpty then return #[.para (say (byRefs rs))]
  let n ← newStep
  let c ← claimOf q
  let proof ← inStep n (proofTerm q)
  return #[.step n (sentence (c.getD (text "a fact"))) proof, .para (say (text s!"by step {n}, "))]

partial def inLean (it : Syntax) : P (Array Block) := do
  let t := Patterns.squeeze (← pat (Patterns.textOf it))
  modify fun s => { s with inLean := s.inLean.push (firstAtom it) }
  return #[.para (text "This is " ++ lean (if t.length > 120 then (t.take 110).toString ++ " …" else t) ++ text " in Lean.")]

/-- The goals `new`, each with the tactics that prove it. -/
partial def goals (g0 : Goal) (new : Array Goal) (rest : List Syntax) (lead : Doc) (word : String := "cases") (newNames : Std.HashSet String := {}) : P (Array Block) := do
  let arms := rest.takeWhile Patterns.isBullet
  let after := rest.drop arms.length
  let mut bodies := (arms.map fun it => match (findNodes (·.getKind == ``Lean.Parser.Tactic.tacticSeq) it)[0]? with
    | some sq => (Patterns.itemsOf sq).toList
    | none => []).toArray
  let mut tail := []
  if bodies.size < new.size && !after.isEmpty then bodies := bodies.push after else tail := after
  let mut out := #[]
  for h : i in [0:new.size] do
    let g := new[i]
    let same ← sameGoal g0 g
    let mut intro_ ← suppose g.toPlace (← fresh g0.toPlace g.toPlace (newNames := newNames))
    intro_ := sentences #[intro_, here (← values g0 g)]
    if !same then
      let d ← goalDoc g
      intro_ := sentences #[intro_, if intro_.isEmpty then sentence d else text "We show that " ++ d ++ text "."]
    let b ← kept (tactics (bodies[i]?.getD []))
    out := out.push (before intro_ b)
  let n := match new.size with | 2 => "two" | 3 => "three" | 4 => "four" | k => toString k
  let lead := if lead.isEmpty then text s!"There are {n} {word}." else capital (lead ++ text s!"there are {n} {word}.")
  return #[.para lead, .list out] ++ (← tactics tail)

/-- One new goal, or none. -/
partial def goOn (g0 : Goal) (new : Array Goal) (rest : List Syntax) (rs : Array Ref) (changed : Bool := false) (word : String := "goals") (newNames : Std.HashSet String := {}) : P (Array Block) := do
  match new.size with
  | 0 => return #[.para (follows rs)] ++ (← tactics rest)
  | 1 =>
    let some g := new[0]? | return #[]
    let ds ← fresh g0.toPlace g.toPlace changed newNames
    let same ← sameGoal g0 g
    let vs ← values g0 g
    let mut out : Doc := #[]
    if !ds.isEmpty then
      if same then
        let some (objs, f) ← found g.toPlace ds | return ← tactics rest
        out := sentences #[capital (byRefs rs ++ text (if objs then "we get " else "") ++ f) ++ text ".", here vs]
      else
        out := sentences #[← suppose g.toPlace ds, here vs, enough (← goalDoc g) (byRefs rs)]
    else if !vs.isEmpty then
      let c ← goalDoc g
      out := sentences #[capital (byRefs rs ++ listOf vs) ++ text ".", if same then #[] else enough c]
    else if !same then
      -- a tactic that comes next and only changes the goal again is said together with this one
      out := enough (← goalDoc g) (byRefs rs)
    return before out (← tactics rest)
  | _ =>
    let rs := rs.filter (·.doc.render != "looking at each case")
    goals g0 new rest (byRefs rs) (if ← new.allM (sameGoal g0 ·) then "cases" else word) newNames

partial def tactics (its : List Syntax) : P (Array Block) := do
  let it :: rest := its | return #[]
  let k := it.getKind
  let w := firstAtom it
  if k == ``Lean.Parser.Tactic.paren then return ← tactics ((Patterns.itemsOf it[1]).toList ++ rest)
  if Patterns.isBullet it || w == "all_goals" || w == "any_goals" || w == "on_goal" then
    let some sq := (findNodes (·.getKind == ``Lean.Parser.Tactic.tacticSeq) it)[0]? | return ← tactics rest
    let b ← kept (tactics (Patterns.itemsOf sq).toList)
    return (if w == "all_goals" || w == "any_goals" then before (text "For each goal that is left:") b else b) ++ (← tactics rest)
  let some (g0, new) ← effect it | return (← inLean it) ++ (← tactics rest)
  let g? := new[0]?
  if silent.contains w then
    -- `open … in tac`
    let inner := if w == "open" || w == "set_option" then (findNodes (·.getKind == ``Lean.Parser.Tactic.tacticSeq) it)[0]? else none
    return ← tactics ((inner.map fun sq => (Patterns.itemsOf sq).toList).getD [] ++ rest)
  if w == "show" && k != ``Lean.Parser.Tactic.exact then
    let some g := g? | return ← tactics rest
    let c ← goalDoc g
    return before (if (← get).count > 0 then text "It remains to show that " ++ c ++ text "." else text "We show that " ++ c ++ text ".") (← tactics rest)
  if w == "have" || w == "let" || w == "set" || w == "have'" then
    let some g := new.back? | return ← tactics rest
    if new.size > 1 then return ← goals g0 new rest #[] "goals"
    if w == "set" then return before (← suppose g.toPlace ((← fresh g0.toPlace g.toPlace).filter (·.isLet))) (← tactics rest)
    return (← haveStep it g0.toPlace g.toPlace) ++ (← tactics rest)
  if w == "suffices" then
    let some g := g? | return ← tactics rest
    let from_ := (findNodes (fun s => s.getKind == ``Lean.Parser.Term.fromTerm || s.getKind == ``Lean.Parser.Term.byTactic' || s.getKind == ``Lean.Parser.Term.byTactic) it)[0]?
    let b ← match from_ with
      | some f => kept (if firstAtom f == "by" then tactics (items f) else proofTerm f[1])
      | none => pure #[]
    return #[.para (enough (← goalDoc g) ++ text " Here is why this is enough.")] ++ b ++ before (text "Now we show it.") (← tactics rest)
  if w == "calc" then
    let c ← chain it
    let some g := g? | return c ++ (← tactics rest)
    return c ++ before (enough (← goalDoc g)) (← tactics rest)
  if w == "obtain" || w == "rcases" || w == "cases'" || w == "choose" then
    let e? := if w == "obtain" then afterAssign? it else if w == "choose" then usingTerm? it else some it[1]
    let e? := e?.map fun e => ((findNodes (fun s => s.getKind == ``Lean.Parser.Tactic.elimTarget || s.getKind == ``Lean.Parser.Tactic.rcasesPatLo) e)[0]?.map
      fun t => t.getArgs.back!).getD e
    let e? := e?.map fun e => if e.getKind == nullKind then e[0] else e
    let isFact ← match e? with | some e => pat (Patterns.isFact e) | none => pure false
    let newNames ← givenNames it
    if let #[g] := new then
      let ds ← fresh g0.toPlace g.toPlace (newNames := newNames)
      let same ← sameGoal g0 g
      if let (some e, true, true) := (e?, isFact, !ds.isEmpty) then
        let bs ← obtained e g.toPlace ds
        let c ← goalDoc g
        return bs ++ before (sentences #[here (← values g0 g), if same then #[] else enough c]) (← tactics rest)
    if let (some e, true) := (e?, isFact) then
      let (rs, hs) ← withScope (some g0.toPlace) (gather e)
      if hs.isEmpty then return ← goOn g0 new rest rs (word := "cases") (newNames := newNames)
      let n ← newStep
      let c ← claimOf e
      let b ← inStep n (proofTerm e)
      return #[.step n (sentence (c.getD (text "a fact"))) b] ++ (← goOn g0 new rest #[{ kind := .fact, doc := text s!"step {n}" }] (word := "cases") (newNames := newNames))
    return ← goOn g0 new rest #[] (word := "cases") (newNames := newNames)
  if w == "induction" || w == "cases" || w == "match" then
    let target ← match (findNodes (·.getKind == ``Lean.Parser.Tactic.elimTarget) it)[0]? with
      | some t => objDoc t.getArgs.back!
      | none => pure none
    let lead := if w == "induction" then (match target with | some t => text "We use induction on " ++ t ++ text "." | none => text "We use induction.") else text "We look at each case."
    if w == "match" then
      return before lead (← alternatives (some g0.toPlace) (topNodes (·.getKind == ``Lean.Parser.Term.matchAlt) it)) ++ (← tactics rest)
    let alts := topNodes (·.getKind == ``Lean.Parser.Tactic.inductionAlt) it
    if alts.isEmpty then
      if new.size == 1 then return ← goOn g0 new rest #[]
      return ← goals g0 new rest #[]
    let is ← alts.mapM fun a => do
      let body := match (findNodes (·.getKind == ``Lean.Parser.Tactic.tacticSeq) a)[0]? with
        | some sq => (Patterns.itemsOf sq).toList
        | none => []
      let name := ((Patterns.squeeze (← pat (Patterns.textOf a[0]))).splitOn " ").getD 1 "_"
      let mut head := text "The case " ++ lean (name.replace "@" "") ++ text "."
      for t in body do
        if let some (g, _) ← effect t then
          head := sentences #[head, ← suppose g.toPlace (← fresh g0.toPlace g.toPlace)]
          if !(← sameGoal g0 g) then head := sentences #[head, text "We show that " ++ (← goalDoc g) ++ text "."]
          break
      return before head (← kept (tactics body))
    return #[.para lead, .list is] ++ (← tactics rest)
  if w == "intro" || w == "intros" || (w == "rintro" && new.size == 1) then
    let some g := g? | return ← tactics rest
    let s ← suppose g.toPlace (← fresh g0.toPlace g.toPlace (newNames := ← givenNames it))
    if s.isEmpty then return before (enough (← goalDoc g)) (← tactics rest)
    return before s (← tactics rest)
  if (w == "ext" || w == "funext" || w == "ext1") && new.size == 1 then
    let some g := g? | return ← tactics rest
    let lead := text (if w == "funext" then "We compare the values." else "We compare the elements.")
    return before (sentences #[lead, ← suppose g.toPlace (← fresh g0.toPlace g.toPlace), text "We show that " ++ (← goalDoc g) ++ text "."]) (← tactics rest)
  if w == "by_contra" || w == "by_contra!" then
    let some g := g? | return ← tactics rest
    let ds ← fresh g0.toPlace g.toPlace
    let some (_, f) ← found g.toPlace ds | return ← tactics rest
    return before (text "Suppose, to get a contradiction, that " ++ f ++ text ".") (← tactics rest)
  if w == "contrapose" || w == "contrapose!" then
    let some g := g? | return ← tactics rest
    return before (sentences #[text "We show the contrapositive.", ← suppose g.toPlace (← fresh g0.toPlace g.toPlace), enough (← goalDoc g)]) (← tactics rest)
  if w == "exfalso" then return before (text "It is enough to get a contradiction.") (← tactics rest)
  if w == "exact" then return (← proofTerm it[1]) ++ (← tactics rest)
  if w == "left" || w == "right" then
    let some g := g? | return ← tactics rest
    return before (enough (← goalDoc g)) (← tactics rest)
  if w == "use" || w == "exists" || w == "existsi" then
    let ds ← (it[1].getSepArgs ++ it.getArgs.flatMap (·.getSepArgs)).filterMapM objDoc
    let lead := match ds[0]? with | some d => text "We use " ++ d ++ text "." | none => #[]
    if new.isEmpty then return #[.para (sentences #[lead, text "This has the required properties by definition."])] ++ (← tactics rest)
    return before lead (← goOn g0 new rest #[])
  if w == "refine" || w == "refine'" || w == "apply" || w == "convert" || w == "filter_upwards" || w == "convert_to" then
    let e := if w == "convert" then (it.getArgs.find? fun a => !a.isAtom && (rangeOf a).isSome && a.getKind != ``Lean.Parser.Tactic.optConfig).getD it[1] else it[1]
    if w == "refine" || w == "refine'" || w == "apply" then
      let k := (findNodes (·.getKind == ``Lean.Parser.Term.syntheticHole) e).size
      if k == new.size && k > 0 then
        let arms := rest.takeWhile Patterns.isBullet
        let after := rest.drop arms.length
        let bodies := arms.map (fun it => match (findNodes (·.getKind == ``Lean.Parser.Tactic.tacticSeq) it)[0]? with
          | some sq => (Patterns.itemsOf sq).toList
          | none => []) ++ (if after.isEmpty then [] else [after])
        if bodies.length == k then
          let old := (← get).holes
          modify fun s => { s with holes := bodies.toArray }
          let b ← proofTerm e
          modify fun s => { s with holes := old }
          return b
      if new.isEmpty && k == 0 then return (← proofTerm e) ++ (← tactics rest)
    let (rs, hs) ← withScope (some g0.toPlace) (if w == "filter_upwards" then usesOf it else gather e)
    let bs ← goOn g0 new rest rs
    let hs := hs.filter fun h => (noParens h).getKind != ``Lean.Parser.Term.syntheticHole
    if hs.isEmpty then return bs
    return #[.para (text "We use these facts.")] ++ (← parts hs false) ++ bs
  if w == "constructor" then
    return ← goals g0 new rest #[] "parts"
  if w == "simpa" || w == "simp" then
    if let some u := usingTerm? it then
      let (_, hs) ← withScope (some g0.toPlace) (gather u)
      if !hs.isEmpty then
        let rs := addRefs (← withScope (some g0.toPlace) (usesOf it)).1 #[method "simplification"]
        let c ← claimOf u
        return before (match c with | some c => enough c (byRefs rs) | none => byRefs rs) (← proofTerm u) ++ (← tactics rest)
  -- `rw [a]; rw [b]` is one rewriting
  if let some rs ← withScope (some g0.toPlace) (flatTac it) then
    return ← goOn g0 new rest rs (changed := !(findNodes (·.getKind == ``Lean.Parser.Tactic.location) it).isEmpty)
  if k == ``Lean.Parser.Tactic.«tactic_<;>_» then
    let a ← tactics [it[0]]
    let b ← tactics [it[2]]
    return a ++ before (text "In each case:") b ++ (← tactics rest)
  if ["specialize", "replace", "injection", "injections", "symm", "symm_saturate", "trans", "transitivity", "by_cases", "ext", "funext", "ext1", "split_ifs", "split", "rintro", "swap", "generalize", "apply_fun", "nontriviality", "wlog", "peel", "fin_cases", "interval_cases", "lift", "refine_lift", "induction'", "induction_on"].contains w then
    if w == "specialize" then return ← goOn g0 new rest (← withScope (some g0.toPlace) (gather it[1])).1 (changed := true)
    if w == "replace" then if let some g := g? then return (← haveStep it g0.toPlace g.toPlace) ++ (← tactics rest)
    return ← goOn g0 new rest (← withScope (some g0.toPlace) (usesOf it)).1
  -- its lemmas have parts that need a proof
  if let some (_, m) := methods.find? (·.1 == w) then
    let (rs, hs) ← withScope (some g0.toPlace) (usesOf it)
    if !hs.isEmpty && (usingTerm? it).isNone then
      return #[.para (text "We use this.")] ++ (← parts hs false) ++ (← goOn g0 new rest (addRefs rs #[method m]))
  -- a tactic without a word for it
  let t := Patterns.squeeze (← pat (Patterns.textOf it))
  modify fun s => { s with inLean := s.inLean.push w }
  goOn g0 new rest #[{ kind := .method, doc := text "the tactic " ++ lean (if t.length > 120 then (t.take 110).toString ++ " …" else t) }]

end

/-- The proof of a theorem. `val` is what follows its statement. -/
def proof (val : Syntax) : P (Array Block) := do
  if val.getKind == ``Lean.Parser.Command.declValEqns then
    return ← alternatives none (topNodes (·.getKind == ``Lean.Parser.Term.matchAlt) val)
  if val.getKind == ``Lean.Parser.Command.whereStructInst then
    return ← parts ((findNodes (·.getKind == ``Lean.Parser.Term.structInstFieldDef) val).map (·.getArgs.back!))
  proofTerm val[1]

end Paclib.English
