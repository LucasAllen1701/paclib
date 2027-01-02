import Paclib.Tactic.StepNames

/-!
# `paclib patterns`: the shape of every proof in H-form, ready to be compared (docs/patterns.md)

A *pattern* is how a goal is proved from facts, whatever the facts are (SPEC §3). This command checks one file again and
writes the proofs in it as trees. `scripts/patterns/run.py` then counts the shapes that recur. Nothing here writes a tactic or a lemma.

**Which proofs.** For every theorem, the proof of the goal: what comes after `show`, or the whole proof if it has no steps. And the
proof of every step at the top of the proof, which in H-form is all of them.

**The trees.** A node has a *label*, which is text with slots for its children.

* A fact with a name (a hypothesis, a step, a part `h.1` of one, or one applied to things with names) is the leaf `_`.
* A lemma keeps its name, and its children are the proofs that it is given. The objects that it is given are left out, so
  `pow_pos h n` is `pow_pos _`. `h.trans h'` is `Eq.trans _ _`, and an alias is the lemma it stands for.
* A tactic keeps its name. What follows it is its last child, or its last children if there is a bullet for each goal.
* The same step in tactics and in terms has the same tree: `intro h` and `fun h ↦`, `constructor` and `⟨_, _⟩`, `refine f ?_` followed
  by a tactic and `f (by …)`, `by_cases` and `if h : p then … else …`, `exact e` and `e`.

Slots: `%a` is a term that needs parentheses, `%e` a term that does not, `%s` a sequence of tactics, `%t` one tactic, `%l` a list (`cons`, `nil`). What follows
`‖` in a label is not printed: which constructor a `⟨_, _⟩` is, or `t` for a tactic.
-/

namespace Paclib.Patterns

open Lean Meta Elab Paclib.Census

structure Tree where
  label : String
  children : Array Tree := #[]
deriving Inhabited, BEq

partial def Tree.toJson (t : Tree) : Json :=
  if t.children.isEmpty then Json.str t.label else Json.arr (#[Json.str t.label] ++ t.children.map Tree.toJson)

/-- A fact with a name. -/
def fact : Tree := ⟨"_", #[]⟩
/-- An object: anything that is not a proof. -/
def obj : Tree := ⟨"○", #[]⟩

def list (ts : Array Tree) : Tree := ts.foldr (fun t acc => ⟨"cons", #[t, acc]⟩) ⟨"nil", #[]⟩

/-- `lab %a %a …`, one slot for each child. -/
def call (lab : String) (ts : Array Tree) : Tree := ⟨lab ++ String.join (ts.toList.map fun _ => " %a"), ts⟩

structure Ctx where
  src : String
  env : Environment
  /-- what Lean recorded for the terms at a place, from the outside in -/
  terms : Std.HashMap (Nat × Nat) (Array (ContextInfo × TermInfo))
  tacs : Std.HashMap (Nat × Nat) (ContextInfo × TacticInfo)

structure St where
  /-- the proofs of the goals that the `?_` of a `refine` leave -/
  goals : Array Tree := #[]
  /-- whether each place holds a proof -/
  proofs : Std.HashMap (Nat × Nat) Bool := {}

abbrev M := ReaderT Ctx (StateRefT St IO)

/-! ### What Lean knows about a term -/

def isFactInfo (c : ContextInfo) (ti : TermInfo) : IO Bool :=
  try c.runMetaM ti.lctx (do Meta.isProof (← instantiateMVars ti.expr)) catch _ => pure false

/-- Whether the term `e` is a proof. -/
def isFact (e : Syntax) : M Bool := do
  let e := noParens e
  if e.getKind == ``Lean.Parser.Term.byTactic then return true
  let some r := rangeOf e | return false
  if let some b := (← get).proofs.get? r then return b
  let mut out := false
  for (c, ti) in ((← read).terms.get? r).getD #[] do
    if ← isFactInfo c ti then out := true; break
  modify fun s => { s with proofs := s.proofs.insert r out }
  return out

/-- The lemma that `n` is another name of. -/
def unalias (env : Environment) (n : Name) : IO Name := do
  let some d ← findDocString? env n | return n
  let pre := "**Alias** of `"
  if !d.startsWith pre then return n
  let m := (((d.drop pre.length).toString.splitOn "`").headD "").toName
  return if env.contains m then m else n

inductive Head where
  /-- a hypothesis, a step or a part of one -/
  | loc
  | obj
  | const (n : Name)

/-- What the name, or the field of a name, at the place `r` is. -/
def headAt (r : Nat × Nat) : M (Option Head) := do
  for (c, ti) in ((← read).terms.get? r).getD #[] do
    let h ← try c.runMetaM ti.lctx (do
        let e := (← instantiateMVars ti.expr).consumeMData
        match e.getAppFn with
        | .const n _ => return some (Head.const n)
        | .fvar _ => return some (if ← Meta.isProof e then .loc else .obj)
        | .lam .. => return e.eta.getAppFn.constName?.map .const
        | _ => return none)
      catch _ => pure none
    if h.isSome then return h
  return none

/-- Whether `n` gives proofs: a lemma, or a field that is one. -/
def provesSomething (n : Name) : M Bool := do
  let env := (← read).env
  let some ci := env.find? n | return false
  if ci matches .thmInfo _ then return true
  try
    let ctx : Core.Context := { fileName := "", fileMap := default }
    let (b, _) ← (Meta.forallTelescope ci.type fun _ t => Meta.isProp t).run'.toIO ctx { env }
    return b
  catch _ => return false

def shortName (n : Name) : String :=
  let s := (privateToUserName n).eraseMacroScopes.toString
  if s.startsWith "Paclib." then (s.drop 7).toString else s

/-! ### Labels -/

/-- How `⟨a, b⟩` is written for the constructor `c`. The mark after `‖` says which one it is. -/
def ctorLabel (c : Name) (k : Nat) : String :=
  let m := match c with
    | ``And.intro => "∧" | ``Iff.intro => "↔" | ``Exists.intro => "∃"
    | _ => toString c.getPrefix
  "⟨" ++ ", ".intercalate (List.replicate k "%e") ++ "⟩‖" ++ m

def isStructCtor (env : Environment) (n : Name) : Bool :=
  match env.find? n with
  | some (.ctorInfo c) => c.numFields ≥ 1 && isStructure env c.induct && !isClass env c.induct
  | _ => false

/-- The lemma `n` given the proofs `ts`. -/
def lemmaTree (n : Name) (ts : Array Tree) : M Tree := do
  let env := (← read).env
  let n ← unalias env n
  if n == ``Exists.intro && ts.size == 1 then return ⟨ctorLabel n 2, #[obj, ts[0]!]⟩
  if (n == ``And.intro || n == ``Iff.intro) && ts.size == 2 then return ⟨ctorLabel n 2, ts⟩
  return call (shortName n) ts

/-! ### Syntax -/

def textOf (s : Syntax) : M String := do
  let src := (← read).src
  return ((rangeOf s).map fun (a, b) => slice src a b).getD ""

/-- The parts of a name `a.b.c` with their places. -/
def pieces (s : Syntax) : M (Array (Nat × Nat)) := do
  let some (a, b) := rangeOf s | return #[]
  let t := slice (← read).src a b
  let mut out := #[]
  let mut start := a
  let mut pos := a
  let mut quoted := false
  for c in t.toList do
    if c == '«' then quoted := true
    if c == '»' then quoted := false
    if c == '.' && !quoted then
      out := out.push (start, pos)
      start := pos + 1
    pos := pos + c.utf8Size
  return out.push (start, b)

def holesIn (e : Syntax) : Array Syntax := findNodes (·.getKind == ``Lean.Parser.Term.syntheticHole) e

def isBullet (it : Syntax) : Bool := ["·", "."].contains (firstAtom it) || it.getKind == ``Lean.Parser.Tactic.case

/-- The tactics of a block. -/
def itemsOf (sq : Syntax) : Array Syntax :=
  if sq.getKind == ``Lean.Parser.Tactic.tacticSeq1Indented then sq[0].getSepArgs
  else if sq.getKind == ``Lean.Parser.Tactic.tacticSeqBracketed then sq[1].getSepArgs
  else if sq.getKind == ``Lean.Parser.Tactic.tacticSeq then itemsOf' sq[0] else mainSeq sq
where itemsOf' (s : Syntax) : Array Syntax :=
  if s.getKind == ``Lean.Parser.Tactic.tacticSeqBracketed then s[1].getSepArgs else s[0].getSepArgs

/-- What an `rcases` pattern does: takes a pair apart, splits into cases, substitutes, or only names. -/
def patLabel (t : String) : String :=
  if (t.splitOn "|").length > 1 then "|" else if (t.splitOn "rfl").length > 1 then (if (t.splitOn "⟨").length > 1 then "⟨rfl, _⟩" else "rfl")
  else if (t.splitOn "⟨").length > 1 then "⟨_, _⟩" else "h"

/-- One line, with single spaces. -/
def squeeze (s : String) : String := " ".intercalate (((s.replace "\n" " ").splitOn " ").filter (· != ""))

mutual

/-- The tree of a proof term. -/
partial def term (e : Syntax) : M Tree := do
  let e := noParens e
  let k := e.getKind
  if k == ``Lean.Parser.Term.byTactic then tactics (mainSeq e).toList
  else if k == ``Lean.Parser.Term.syntheticHole then
    let s ← get
    let some t := s.goals[0]? | return fact
    set { s with goals := s.goals.extract 1 s.goals.size }
    return t
  else if k == ``Lean.Parser.Term.hole || k == `«term‹_›» then return fact
  else if k == ``Lean.Parser.Term.fun then
    if e[1].getKind == ``Lean.Parser.Term.basicFun then
      let labels ← binders e[1][0].getArgs
      return under labels (← term e[1][3])
    let alts := findNodes (·.getKind == ``Lean.Parser.Term.matchAlt) e[1]
    return ⟨"fun" ++ String.join (alts.toList.map fun _ => " | ○ => %e"), ← alts.mapM fun a => term a[3]⟩
  else if k == ``Lean.Parser.Term.anonymousCtor then
    let args := e[1].getSepArgs
    let some r := rangeOf e | return fact
    let mut ctors : Array Name := #[]
    for (c, ti) in ((← read).terms.get? r).getD #[] do
      if ti.stx.getKind != ``Lean.Parser.Term.anonymousCtor then continue
      -- the constructor, and those that its last field is built with
      ctors ← try c.runMetaM ti.lctx (do
          let mut x := (← instantiateMVars ti.expr).consumeMData
          let mut out := #[]
          for _ in args do
            let some n := x.getAppFn.constName? | break
            out := out.push n
            if !x.isApp then break
            x := (← instantiateMVars x.appArg!).consumeMData
          return out)
        catch _ => pure #[]
      if !ctors.isEmpty then break
    ctorTree ctors.toList args.toList
  else if k == ``Lean.Parser.Term.structInst then fields e
  else if k == ``Lean.Parser.Term.subst then
    let es := (e.getArgs.flatMap fun a => if a.getKind == nullKind then a.getArgs else #[a]).filter (!·.isAtom)
    let ts ← es.mapM fun a => do if ← isFact a then term a else return obj
    return ⟨" ▸ ".intercalate (ts.toList.map fun _ => "%a"), ts⟩
  else if k == ``termDepIfThenElse || k == ``termIfThenElse then
    let args := e.getArgs
    return ⟨"by_cases; · %s; · %s‖t", #[← term args[args.size - 3]!, ← term args[args.size - 1]!]⟩
  else if k == ``Lean.Parser.Term.match then
    let alts := findNodes (·.getKind == ``Lean.Parser.Term.matchAlt) e
    return ⟨"match" ++ String.join (alts.toList.map fun _ => " | ○ => %e"), ← alts.mapM fun a => term a[3]⟩
  else if k == ``Lean.calc then calcTree e
  else if k == ``Lean.Parser.Term.show then
    let inner := e.getArgs.back!
    -- `show T from e`, `show T by …`
    if let some b := (findNodes (fun s => s.getKind == ``Lean.Parser.Term.byTactic' || s.getKind == ``Lean.Parser.Term.byTactic) inner)[0]? then
      if firstAtom inner == "by" then return (← tactics (mainSeq b).toList)
    term inner[1]
  else if k == ``Lean.Parser.Term.have || k == ``Lean.Parser.Term.let || k == ``Lean.Parser.Term.suffices then
    let p ← match afterAssign? e with
      | some p => if ← isFact p then term p else pure obj
      | none => pure obj
    return ⟨firstAtom e ++ " := %e; %e", #[p, ← term e.getArgs.back!]⟩
  else if k == ``Lean.Parser.Term.app || k == `«term_<|_» || k == `«term_$__» || k == ``Lean.Parser.Term.proj ||
      k == ``Lean.Parser.Term.pipeProj || k == ``Lean.Parser.Term.dotIdent || k == ``Lean.Parser.Term.explicit ||
      k == ``Lean.Parser.Term.explicitUniv || k == `«term_|>_» || e.isIdent then
    let (h, ts) ← spine e
    close h ts
  else generic e

/-- `⟨a, b, c⟩` for `⟨a, ⟨b, c⟩⟩`. -/
partial def ctorTree (ctors : List Name) (args : List Syntax) : M Tree := do
  let kid (a : Syntax) : M Tree := do if ← isFact a then term a else return obj
  let c := ctors.headD `unknown.mk
  let n := match (← read).env.find? c with
    | some (.ctorInfo ci) => Id.run do
      -- the explicit fields
      let mut ty := ci.type
      let mut i := 0
      let mut n := 0
      while true do
        match ty with
        | .forallE _ _ b bi => if i ≥ ci.numParams && bi.isExplicit then n := n + 1
                               ty := b; i := i + 1
        | _ => break
      return n
    | _ => args.length
  if n ≥ 1 && args.length > n && ctors.length > 1 then
    let front ← (args.take (n - 1)).mapM kid
    return ⟨ctorLabel c n, front.toArray.push (← ctorTree ctors.tail! (args.drop (n - 1)))⟩
  return ⟨ctorLabel c args.length, (← args.mapM kid).toArray⟩

/-- `{ a := p, b := q }`, or the fields after `where`, as `⟨p, q⟩`. -/
partial def fields (e : Syntax) : M Tree := do
  let fs := findNodes (·.getKind == ``Lean.Parser.Term.structInstField) e
  let ts ← fs.mapM fun f => do
    let some d := (findNodes (·.getKind == ``Lean.Parser.Term.structInstFieldDef) f)[0]? | return fact
    let v := d.getArgs.back!
    let t ← if ← isFact v then term v else pure obj
    -- the arguments in `a x h := p`
    let args := f[1][0].getArgs.map fun b => if b.getKind == ``Lean.Parser.Term.structInstFieldBinder then b[0] else b
    return under (← binders args) t
  return ⟨ctorLabel `structure.mk ts.size, ts⟩

/-- The lemma or fact at the head of an application, and the proofs that it gets. -/
partial def spine (e : Syntax) : M (Head × Array Tree) := do
  let e := noParens e
  let k := e.getKind
  if k == ``Lean.Parser.Term.app then
    let (h, ts) ← spine e[0]
    return (h, ts ++ (← e[1].getArgs.filterMapM arg))
  if k == `«term_<|_» || k == `«term_$__» then
    let (h, ts) ← spine e[0]
    return (h, ts ++ (← arg e[2]).toArray)
  if k == `«term_|>_» then
    let a ← arg e[0]
    let (h, ts) ← spine e[2]
    return (h, ts ++ a.toArray)
  if k == ``Lean.Parser.Term.proj || k == ``Lean.Parser.Term.pipeProj then
    let base ← receiver e[0]
    -- `(e).f.g` has the one field `f.g`
    let mut cur := base
    for r in ← pieces e[2] do cur ← field cur (← headAt r) (slice (← read).src r.1 r.2)
    let (h, ts) := cur
    if k != ``Lean.Parser.Term.pipeProj then return (h, ts)
    return (h, ts ++ (← e[3].getArgs.filterMapM arg))
  if k == ``Lean.Parser.Term.explicit then return ← spine e[1]
  if k == ``Lean.Parser.Term.explicitUniv then return ← spine e[0]
  if k == ``Lean.Parser.Term.dotIdent then
    let some r := rangeOf e | return (.loc, #[])
    return ((← headAt r).getD (.const (.mkSimple (← textOf e))), #[])
  if e.isIdent then
    let ps ← pieces e
    -- the shortest start of the name that Lean knows; the rest are fields
    for i in [0:ps.size] do
      let r := (ps[0]!.1, ps[i]!.2)
      let some h ← headAt r | continue
      let mut cur : Head × Array Tree := (h, #[])
      -- a name with fields is recorded for the whole of it first
      if i + 1 == ps.size then return cur
      for j in [i + 1:ps.size] do
        cur ← field cur (← headAt ps[j]!) (slice (← read).src ps[j]!.1 ps[j]!.2)
      return cur
    return (.const (.mkSimple (← textOf e)), #[])
  -- the head is a term of another kind, such as `(fun h ↦ …) h'`
  let t ← term e
  if t == fact then return (.loc, #[])
  return (.const `apply, #[t])

/-- The head and proofs of `e` in `e.f`. Lean does not record what `h.1` is in `h.1.2`, so there its last field decides. -/
partial def receiver (e : Syntax) : M (Head × Array Tree) := do
  let e := noParens e
  if ← isFact e then return ← spine e
  if e.getKind != ``Lean.Parser.Term.proj || !((← read).terms.get? ((rangeOf e).getD (0, 0))).isNone then return (.obj, #[])
  let (h, ts) ← spine e
  match h with
  | .const n => return if ← provesSomething n then (h, ts) else (.obj, #[])
  | _ => return (h, ts)

/-- `e.f`, for the head and proofs of `e`. -/
partial def field (e : Head × Array Tree) (f : Option Head) (text : String) : M (Head × Array Tree) := do
  let n := match f with
    | some (.const n) => n
    | _ => .mkSimple ("." ++ text)
  let recv ← match e.1 with
    | .obj => pure #[]
    | h => pure #[← close h e.2]
  -- a part of a hypothesis is a fact with a name
  if recv == #[fact] && (← read).env.isProjectionFn n && n != ``Iff.mp && n != ``Iff.mpr then return (.loc, #[])
  return (.const n, recv)

partial def close (h : Head) (ts : Array Tree) : M Tree := do
  match h with
  | .const n => lemmaTree n ts
  | _ => return if ts.all (· == fact) then fact else call "_" ts

/-- The tree of an argument, if it is a proof. -/
partial def arg (a : Syntax) : M (Option Tree) := do
  let a := if a.getKind == ``Lean.Parser.Term.namedArgument then a[3] else a
  if ← isFact a then some <$> term a else return none

/-- What each binder of a `fun` or an `intro` names. -/
partial def binders (bs : Array Syntax) : M (Array String) := do
  let mut out := #[]
  for b in bs do
    if b.isIdent || b.getKind == ``Lean.Parser.Term.hole then
      let f ← isFact b
      out := out.push (if f then "fun h ↦ %e" else "fun x ↦ %e")
    else if b.getKind == ``Lean.Parser.Term.app then out := out ++ (← binders (#[b[0]] ++ b[1].getArgs))
    else
      let t ← textOf b
      let l := patLabel t
      if l != "h" then out := out.push s!"fun {l} ↦ %e"
      else
        -- `(x y : α)`, or a pattern that only names
        let ids := (StepNames.idents (if b.getKind == ``Lean.Parser.Term.explicitBinder then b[1] else
          if b.getKind == ``Lean.Parser.Term.typeAscription || b.getKind == ``Lean.Parser.Term.paren then b[1] else b))
        for i in ids do out := out.push (if ← isFact i then "fun h ↦ %e" else "fun x ↦ %e")
  return out

partial def under (labels : Array String) (t : Tree) : Tree := labels.foldr (fun l t => ⟨l, #[t]⟩) t

/-- Any other syntax: its own words, with a slot for each proof in it. -/
partial def generic (e : Syntax) : M Tree := do
  if e.isAtom then return ⟨e.getAtomVal.trimAscii.toString, #[]⟩
  let ws ← e.getArgs.mapM words
  return ⟨squeeze (String.join (ws.map (·.1)).toList), (ws.map (·.2)).flatten⟩

/-- An entry of a list of lemmas: `foo`, `← foo`, `-foo`, `h`, … -/
partial def entry (e : Syntax) : M Tree := do
  let pre := (e.getArgs.filterMap fun a => if ["←", "<-", "-", "*", "="].contains (firstAtom a) then some (firstAtom a) else none)[0]?
  let t := if e.isIdent || e.getNumArgs == 0 then e else
    (e.getArgs.reverse.find? fun a => !a.isAtom && !a.isNone && (rangeOf a).isSome && !["←", "<-"].contains (firstAtom a)).getD e
  if pre == some "*" then return ⟨"*", #[]⟩
  let isApp := [``Lean.Parser.Term.app, ``Lean.Parser.Term.proj, ``Lean.Parser.Term.explicit, ``Lean.Parser.Term.paren].contains e.getKind
  let t := if isApp then e else t
  let b ← if ← isFact t then term t else
    match (← spine' t) with
    | some n => pure ⟨shortName n, #[]⟩
    | none => pure obj
  match pre with
  | some "-" => return ⟨"-%e", #[b]⟩
  | some "=" | none => return b
  | some _ => return ⟨"← %e", #[b]⟩

/-- The definition that a term names. -/
partial def spine' (e : Syntax) : M (Option Name) := do
  let some r := rangeOf (noParens e) | return none
  match ← headAt r with
  | some (.const n) => return some n
  | _ => return none

partial def words (e : Syntax) : M (String × Array Tree) := do
  let k := e.getKind
  if e.isAtom then return (" " ++ e.getAtomVal.trimAscii.toString, #[])
  if e.isNone || (rangeOf e).isNone then return ("", #[])
  if k == ``Lean.Parser.Tactic.tacticSeq then return (" (%s)", #[← tactics (itemsOf e).toList])
  if k == ``Lean.Parser.Tactic.location then return (" at " ++ (if (← textOf e).endsWith "⊢" then "⊢" else "h"), #[])
  if k == ``Lean.Parser.Tactic.optConfig then return ("", #[])
  if ← isFact e then return (" %a", #[← term e])
  let args := e.getArgs
  -- `[a, b, c]`
  if args.size ≥ 3 && args[0]!.isAtom && args[0]!.getAtomVal.trimAscii.toString == "[" && (firstAtom args.back!) == "]" && k != `«term[_]» then
    let ts ← args[1]!.getSepArgs.mapM entry
    let rw := k == ``Lean.Parser.Tactic.rwRuleSeq
    let ts := if rw then ts else ts.qsort fun a b => a.toJson.compress < b.toJson.compress
    return (" [%l]", #[list ts])
  if e.isIdent then return (" ○", #[])
  if !(k == nullKind || (`Lean.Parser.Tactic).isPrefixOf k || (`Mathlib.Tactic).isPrefixOf k || (`Mathlib).isPrefixOf k ||
      !(toString k).contains '.' || (`Lean.cdot) == k || (`Lean.Parser.Attr).isPrefixOf k || (toString k).startsWith "Lean.Grind") ||
      (toString k).startsWith "term" || (toString k).startsWith "«term" then
    -- an object
    return (" ○", #[])
  let mut l := ""
  let mut ts := #[]
  for a in args do
    let (l', ts') ← words a
    l := l ++ l'
    ts := ts ++ ts'
  return (l, ts)

partial def calcTree (e : Syntax) : M Tree := do
  let sq := (findNodes (fun s => s.getKind == ``Lean.calcSteps) e)[0]?.getD .missing
  let steps := #[sq[0]] ++ sq[1].getArgs
  let mut ops := #[]
  let mut ts := #[]
  for s in steps do
    let (rel, p) := if s.getKind == ``Lean.calcFirstStep then (s[0], if s[1].getNumArgs ≥ 2 then s[1][1] else .missing) else (s[0], s[2])
    if p.isMissing then continue
    let r := rel.getArgs[1]?.getD .missing
    ops := ops.push (if r.isAtom then r.getAtomVal.trimAscii.toString else "~")
    ts := ts.push (← term p)
  return ⟨"calc" ++ String.join (ops.toList.map fun o => s!" _ {o} _ := %a"), ts⟩

/-- `lab` with the goals that are left: one slot for each bullet, and one for what follows them. -/
partial def next (lab : String) (kids : Array Tree) (rest : List Syntax) : M Tree := do
  let arms := rest.takeWhile isBullet
  let after := rest.drop arms.length
  let ts ← arms.mapM bullet
  let l := lab ++ String.join (ts.map fun _ => "; · %s")
  if after.isEmpty then return ⟨l ++ "‖t", kids ++ ts⟩
  return ⟨l ++ "; %s‖t", kids ++ ts ++ #[← tactics after]⟩

partial def bullet (it : Syntax) : M Tree := do
  let sq := (findNodes (·.getKind == ``Lean.Parser.Tactic.tacticSeq) it)[0]?
  match sq with
  | some sq => tactics (itemsOf sq).toList
  | none => generic it

/-- The arms of a split, or what follows it. -/
partial def armsOr (rest : List Syntax) : M (Array Tree) := do
  let arms := rest.takeWhile isBullet
  let after := rest.drop arms.length
  let ts ← arms.mapM bullet
  if after.isEmpty then return ts.toArray
  return ts.toArray.push (← tactics after)

/-- The tree of a sequence of tactics. -/
partial def tactics (items : List Syntax) : M Tree := do
  let it :: rest := items | return ⟨"done", #[]⟩
  let k := it.getKind
  let w := firstAtom it
  if w == "classical" || w == "show" || w == "skip" || w == "open" || w == "set_option" then
    let inner := (findNodes (·.getKind == ``Lean.Parser.Tactic.tacticSeq) it)[0]?
    let more := match inner with
      | some sq => if w == "show" then [] else (itemsOf sq).toList
      | none => []
    if !(more ++ rest).isEmpty then return ← tactics (more ++ rest)
  if k == ``Lean.Parser.Tactic.paren then
    return ← tactics ((itemsOf it[1]).toList ++ rest)
  if isBullet it && rest.isEmpty then return ← bullet it
  if k == ``Lean.Parser.Tactic.«tactic_<;>_» then
    let a ← tactics [it[0]]
    let b ← tactics [it[2]]
    return ← next "%t <;> %t" #[a, b] rest
  if w == "suffices" then
    let from_ := (findNodes (fun s => s.getKind == ``Lean.Parser.Term.fromTerm || s.getKind == ``Lean.Parser.Term.byTactic') it)[0]?
    if let some f := from_ then
      let t ← if firstAtom f == "by" then tactics (mainSeq f).toList else term f[1]
      return ← next "suffices from %e" #[t] rest
  if k == ``Lean.Parser.Tactic.exact then return ← term it[1]
  if w == "refine" || w == "refine'" || w == "apply" then
    let e := it[1]
    let holes ← (holesIn e).filterM isFact
    let left ← armsOr rest
    let saved := (← get).goals
    if holes.size == left.size then
      modify fun s => { s with goals := left }
      let t ← term e
      modify fun s => { s with goals := saved }
      return t
    if holes.size == 0 && w == "apply" && k == ``Lean.Parser.Tactic.apply then
      let (h, ts) ← spine e
      return ← close h (ts ++ left)
    modify fun s => { s with goals := #[] }
    let t ← term e
    modify fun s => { s with goals := saved }
    return ← next s!"{w} %e" #[t] rest
  if w == "intro" || w == "intros" then
    let ls ← binders (it[1].getArgs)
    if !rest.isEmpty then return under (if ls.isEmpty then #["fun h ↦ %e"] else ls) (← tactics rest)
  if w == "rintro" then
    let pats := it[1].getArgs
    let ls := (← pats.mapM fun p => do
      let l := patLabel (← textOf p)
      if l == "h" then
        let ids := StepNames.idents p
        ids.mapM fun i => do return if ← isFact i then "fun h ↦ %e" else "fun x ↦ %e"
      else return #[s!"fun {l} ↦ %e"]).flatten
    let left ← armsOr rest
    if left.size == 1 then return under ls left[0]!
    if left.size > 1 then
      let last : Tree := ⟨"cases" ++ String.join (left.toList.map fun _ => "; · %s") ++ "‖t", left⟩
      return under (ls.map (·.replace "fun | ↦" "fun h ↦")) last
  if w == "constructor" && !rest.isEmpty then
    let left ← armsOr rest
    let some r := rangeOf it | return ← next w #[] rest
    let head? ← match (← read).tacs.get? r with
      | some (c, ti) => do
        let some g := ti.goalsBefore.head? | pure none
        try ({ c with mctx := ti.mctxBefore } : ContextInfo).runMetaM {} (g.withContext do
          return (← whnfR (← g.getType)).getAppFn.constName?) catch _ => pure none
      | none => pure none
    let n := match head? with
      | some ``And => ``And.intro | some ``Iff => ``Iff.intro
      | some s => s ++ `mk | none => `unknown.mk
    return ⟨ctorLabel n left.size, left⟩
  if w == "left" || w == "right" then
    if !rest.isEmpty then return ⟨(if w == "left" then "Or.inl" else "Or.inr") ++ " %a", #[← tactics rest]⟩
  if w == "use" && !rest.isEmpty then
    let left ← armsOr rest
    if left.size == 1 then return ⟨ctorLabel ``Exists.intro 2, #[obj, left[0]!]⟩
  if (w == "funext" || w == "symm") && !rest.isEmpty then
    let t ← tactics rest
    if w == "funext" then return ⟨"funext %a", #[under ((it[1].getArgs).map fun _ => "fun x ↦ %e") t]⟩
    return ⟨"symm; %s‖t", #[t]⟩
  if w == "rfl" then return ⟨"rfl", #[]⟩
  if w == "calc" then
    let t ← calcTree it
    if rest.isEmpty then return t
    return ← next t.label t.children rest
  if w == "obtain" || w == "rcases" || w == "cases'" then
    -- `obtain pat := e`, `rcases e with pat`
    let isObtain := w == "obtain"
    let pat := if isObtain then it[1] else (it.getArgs.back!)
    let l := patLabel (← textOf pat)
    let e := if isObtain then (afterAssign? it) else some (it[1])
    let e := e.map fun e => ((findNodes (fun s => s.getKind == ``Lean.Parser.Tactic.elimTarget || s.getKind == ``Lean.Parser.Tactic.rcasesPatLo) e)[0]?.map
      fun t => if t.getKind == ``Lean.Parser.Tactic.elimTarget then t[1] else t).getD e
    let e := e.map fun e => if e.getKind == nullKind then e[0] else e
    let t ← match e with
      | some e => if ← isFact e then term e else pure obj
      | none => pure obj
    if l == "|" then return ← next "cases %a" #[t] rest
    return ← next s!"obtain {l} := %e" #[t] rest
  if w == "by_cases" then return ← next "by_cases" #[] rest
  if w == "induction" || w == "cases" || w == "match" then
    let alts := findNodes (fun s => s.getKind == ``Lean.Parser.Tactic.inductionAlt || s.getKind == ``Lean.Parser.Tactic.matchRhs) it
    if w == "match" then
      let rs := findNodes (fun s => s.getKind == ``Lean.Parser.Term.matchAlt) it
      let ts ← rs.mapM fun a => do
        let r := a[3]
        if r.getKind == ``Lean.Parser.Tactic.tacticSeq then tactics (itemsOf r).toList else term r
      return ← next ("match" ++ String.join (ts.toList.map fun _ => " | ○ => %s")) ts rest
    let mut arms : Array (String × Tree) := #[]
    for a in alts do
      let names ← (a[0].getArgs).mapM fun l => return ((squeeze (← textOf l)).splitOn " ").getD 1 "_"
      let sq := (findNodes (·.getKind == ``Lean.Parser.Tactic.tacticSeq) a)[0]?
      let t ← match sq with
        | some sq => tactics (itemsOf sq).toList
        | none => pure fact
      arms := arms.push (("/".intercalate names.toList).replace "@" "", t)
    arms := arms.qsort fun a b => a.1 < b.1
    let using_ := match (← textOf it).splitOn " using " with
      | _ :: u :: _ => " using " ++ ((squeeze u).splitOn " ").headD ""
      | _ => ""
    let lab := w ++ using_ ++ String.join (arms.toList.map fun a => s!" | {a.1} => %s")
    return ← next lab (arms.map (·.2)) rest
  if w == "ext" then return ← next "ext" #[] rest
  if w == "by_contra" || w == "by_contra!" || w == "split_ifs" || w == "contrapose" || w == "contrapose!" || w == "push_neg" then
    return ← next w #[] rest
  if w == "have" || w == "let" || w == "set" || w == "haveI" || w == "letI" then
    let p ← match afterAssign? it with
      | some p => if ← isFact p then term p else pure obj
      | none => pure obj
    return ← next s!"{w} := %e" #[p] rest
  let (l, ts) ← words it
  let l := squeeze l
  -- `rw [a] at h` changes a hypothesis; `rw […]` is the usual case
  next l ts rest

end

/-! ### One theorem -/

structure Row where
  decl : Name
  /-- `goal` (what comes after the steps), `whole` (a proof without steps) or `step` -/
  kind : String
  step : String := ""
  line : Nat
  text : String
  tree : Tree

/-- The name of the step `have name … := …`. -/
def stepName (t : String) : String :=
  let r := (t.toList.drop 4).dropWhile (·.isWhitespace)
  String.ofList (r.takeWhile fun c => !(c.isWhitespace || "(){}[]:⦃⦄".toList.contains c))

/-- The proofs of one theorem. -/
def rowsOf (fm : FileMap) (thm : Name) (val : Syntax) : M (Array Row) := do
  let row (kind step : String) (place : Syntax) (t : Tree) (text : String) : Row :=
    { decl := privateToUserName thm, kind, step, line := lineOf fm ((rangeOf place).map (·.1) |>.getD 0), text, tree := t }
  if val.getKind == ``Lean.Parser.Command.declValEqns then
    let alts := findNodes (·.getKind == ``Lean.Parser.Term.matchAlt) val
    return #[row "whole" "" val ⟨"match" ++ String.join (alts.toList.map fun _ => " | ○ => %e"), ← alts.mapM fun a => term a[3]⟩ (← textOf val)]
  if val.getKind == ``Lean.Parser.Command.whereStructInst then return #[row "whole" "" val (← fields val) (← textOf val)]
  let p := noParens val[1]
  if p.getKind != ``Lean.Parser.Term.byTactic then return #[row "whole" "" p (← term p) (← textOf p)]
  let src := (← read).src
  let items := mainSeq p
  let mut out := #[]
  let showAt := (items.findIdx? fun it => firstAtom it == "show" && it.getKind != ``Lean.Parser.Tactic.exact).getD items.size
  let isStep (it : Syntax) := isTopStep src it && firstAtom it != "classical"
  -- without a `show`, the proof of the goal starts at the first tactic that is not a step
  let stepsEnd := (items.findIdx? fun it => !isStep it && firstAtom it != "classical").getD items.size
  let cut := if showAt < items.size then showAt else stepsEnd
  let front := items.extract 0 cut
  let hasSteps := front.any fun it => isStep it && !["intro", "intros", "rintro"].contains (firstAtom it)
  for it in front do
    if firstAtom it != "have" then continue
    let some q := afterAssign? it | continue
    out := out.push (row "step" (stepName (← textOf it)) it (← term q) (← textOf q))
  let ending := if hasSteps || showAt < items.size then items.extract (if showAt < items.size then cut + 1 else cut) items.size else items
  if let (some a, some b) := (ending[0]?, ending.back?) then
    let text := match rangeOf a, rangeOf b with
      | some r, some s => slice src r.1 s.2
      | _, _ => ""
    out := out.push (row (if hasSteps then "goal" else "whole") "" a (← tactics ending.toList) text)
  return out

/-! ### Driver -/

/-- Check a file again, and do `k` with every theorem in it that has a proof: with its name and its proof. The answer is how many theorems and
how many errors there are. -/
def forTheorems (path : System.FilePath) (module : Name) (opts : Options) (k : Ctx → FileMap → Name → Syntax → IO Unit) : IO (Nat × Nat) := do
  let src ← IO.FS.readFile path
  let fm := FileMap.ofString src
  let opts := opts.set `Elab.async false
  let inputCtx := Parser.mkInputContext src path.toString
  let (header, parserState, messages) ← Parser.parseHeader inputCtx
  let (env, messages) ← processHeader header opts messages inputCtx (trustLevel := 1024) (mainModule := module)
  if messages.hasErrors then
    for m in messages.toList do IO.eprintln (← m.toString)
    throw (IO.userError s!"failed to import the header of {path}")
  let cmdState := { Command.mkState env messages opts with infoState := { enabled := true } }
  let mut st : Frontend.State := { commandState := cmdState, parserState, cmdPos := parserState.pos }
  let mut errs := 0
  let mut thms := 0
  repeat
    let before := st.commandState.env
    let (done, st') ← (Frontend.processCommand { inputCtx }).run st
    st := st'
    let after := st.commandState.env
    errs := errs + (st.commandState.messages.reportedPlusUnreported.toList.filter (·.severity == .error)).length
    let cmd := st.commands.back?.getD .missing
    let decls := findNodes (fun s => s.getKind == ``Lean.Parser.Command.theorem || s.getKind == `lemma) cmd
    if let some d := decls[0]? then
      let new := after.constants.map₂.foldl (init := #[]) fun acc n ci =>
        if ci matches .thmInfo _ && !before.constants.map₂.contains n then acc.push n else acc
      let written := ((findNodes (·.getKind == ``Lean.Parser.Command.declId) d)[0]?.map (·[0].getId)).getD .anonymous
      let val? := (findNodes (fun s => s.getKind == ``Lean.Parser.Command.declValSimple || s.getKind == ``Lean.Parser.Command.declValEqns ||
        s.getKind == ``Lean.Parser.Command.whereStructInst) d)[0]?
      let thm? := new.find? fun n => written.componentsRev.isPrefixOf (privateToUserName n).componentsRev
      if let (some thm, some val) := (thm?, val?) then
        thms := thms + 1
        let nodes ← collectNodes st.commandState.infoState.trees
        let mut terms : Std.HashMap (Nat × Nat) (Array (ContextInfo × TermInfo)) := {}
        let mut tacs : Std.HashMap (Nat × Nat) (ContextInfo × TacticInfo) := {}
        for (c, i) in nodes do
          match i with
          | .ofTermInfo ti =>
            if ti.stx.isAtom then continue
            if let some r := rangeOf ti.stx then terms := terms.insert r ((terms.getD r #[]).push (c, ti))
          | .ofTacticInfo ti =>
            if let some r := rangeOf ti.stx then unless tacs.contains r do tacs := tacs.insert r (c, ti)
          | _ => pure ()
        k { src, env := after, terms, tacs } fm thm val
    st := { st with commands := #[], commandState := { st.commandState with infoState := { enabled := true }, messages := {} } }
    if done then break
  return (thms, errs)

/-- The trees of the proofs of one file, one JSON object for each. -/
def run (path : System.FilePath) (module : Name) (opts : Options) (out : System.FilePath) : IO Unit := do
  let h ← IO.FS.Handle.mk out .write
  let (thms, errs) ← forTheorems path module opts fun ctx fm thm val => do
    let (rows, _) ← ((rowsOf fm thm val).run ctx).run {}
    for r in rows do
      h.putStrLn (Json.mkObj [("decl", toJson (toString r.decl)), ("module", toJson (toString module)), ("kind", toJson r.kind),
        ("step", toJson r.step), ("line", toJson r.line), ("text", toJson r.text), ("tree", r.tree.toJson)]).compress
  h.putStrLn (Json.mkObj [("module", toJson (toString module)), ("theorems", toJson thms), ("errors", toJson errs)]).compress

end Paclib.Patterns
