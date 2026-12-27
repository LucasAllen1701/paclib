import Paclib.Tactic.Naming.Forms
import Paclib.Tactic.Naming.Table

/-!
# Naming, step 3: which name first

`Table.lean` counts, for each shape of statement and each form of name, how often Mathlib's own name
has that form. It is written by `scripts/naming/rank.py learn`. A shape that is rare in Mathlib
borrows from coarser ones.
-/

namespace Paclib.Naming

open Lean Meta

/-- The shape as a key of the table, from exact to coarse. The same as `levels` in
`scripts/naming/rank.py`. -/
def Shape.levels (s : Shape) : Array String :=
  let law := if s.law == "-" then "-" else "law"
  #[s!"A {s.rel} {s.l} {s.r} {s.hyps} {s.dot} {s.law}",
    s!"B {s.rel} {min s.hyps 1} {s.law}",
    s!"C {s.rel} {min s.hyps 1} {s.dot} {law}", s!"D {min s.hyps 1} {s.dot} {law}", "E"]

/-- The counts for the given keys: form ↦ (Mathlib uses it, it was possible). -/
def lookup (keys : Array String) : Array (Std.HashMap String (Nat × Nat)) := Id.run do
  let mut out : Array (Std.HashMap String (Nat × Nat)) := keys.map fun _ => {}
  for line in tableText.splitOn "\n" do
    let [k, es] := line.splitOn "\t" | continue
    let some i := keys.idxOf? k | continue
    let mut m : Std.HashMap String (Nat × Nat) := {}
    for e in es.splitOn " " do
      let [f, a, n] := e.splitOn ":" | continue
      m := m.insert f (a.toNat!, n.toNat!)
    out := out.set! i m
  return out

/-- How likely Mathlib is to use this form here: the count at each level, smoothed by the coarser one. -/
def score (counts : Array (Std.HashMap String (Nat × Nat))) (form : String) : Float :=
  counts.reverse.foldl (init := 0.01) fun p m =>
    match m[form]? with
    | some (a, n) => (a.toFloat + 20 * p) / (n.toFloat + 20)
    | none => p

/-- The names a statement could have, best first, each once. -/
def rank (shape : Shape) (cands : Array Cand)
    (counts : Array (Std.HashMap String (Nat × Nat)) := lookup shape.levels) : Array (Cand × Float) :=
  let scored := cands.map fun c => (c, score counts c.form)
  let sorted := scored.zipIdx.qsort fun ((_, a), i) ((_, b), j) => a > b || (a == b && i < j)
  sorted.foldl (init := #[]) fun acc ((c, s), _) =>
    if acc.any fun (d, _) => d.ns == c.ns && d.base == c.base then acc else acc.push (c, s)

/-- Suggest names for a closed statement, best first. -/
def suggest (type : Expr) : MetaM (Array (Cand × Float)) := do
  let (shape, cands) ← formsOf (mkCtx (← getEnv)) type
  return rank shape cands

/-! ## The name that paclib uses (SPEC §9.1) -/

/-- The most characters in the last part of a lemma's name. 96% of the names in Mathlib are within it. -/
def maxLemmaName : Nat := 40

/-- The most characters after `h_` in the name of a step. A step's name is repeated within a few lines. -/
def maxStepName : Nat := 30

/-- What the naming tool calls the lemma `n`: the first suggestion that is not too long and not taken, read in the namespace of `n`
if it says none. Taken means that another constant has the name, in paclib or, without the `Paclib` in front, in Mathlib or Lean: inside
`namespace Paclib` the new lemma would hide that one. `none` if no suggestion is left. -/
def lemmaName? (n : Name) (type : Expr) : MetaM (Option Name) := do
  let env ← getEnv
  let top := n.getRoot
  for (c, _) in ← suggest type do
    if c.base.length > maxLemmaName then continue
    let base := Name.str .anonymous c.base
    let m := match c.ns with
      | some p => if top.isPrefixOf p then p ++ base else top ++ p ++ base
      | none => n.getPrefix ++ base
    if m == n || !(env.contains m || env.contains (m.replacePrefix top .anonymous)) then return some m
  return none

/-- What the naming tool calls a step that states `type`: `h_` and the first suggestion. Names that hang from a predicate
(`Continuous.mul`) are left out, because a step has no namespace. If `taken` has the name, the next suggestion is used. `none` if the first
suggestion is too long, or if the step is about a predicate that is itself a variable, for which the tool only knows `induction_on`: the step
then keeps the name it has. So does a step that states `x = y` for two variables, which the tool calls `ext`, and `…_def` is passed over: in Mathlib
those names say what kind of lemma it is, and a step is neither kind. -/
def stepName? (type : Expr) (taken : String → Bool) : MetaM (Option String) := do
  if ← forallTelescope type fun _ concl => return concl.consumeMData.getAppFn.isFVar then return none
  let cs := (← suggest type).filterMap fun (c, _) => if c.ns.isSome || c.base == "def" || c.base.endsWith "_def" then none else some c.base
  if cs[0]? == some "ext" then return none
  if (cs[0]?.map (·.length)).getD 0 > maxStepName then return none
  return cs.findSome? fun b => if b.length > maxStepName || taken ("h_" ++ b) then none else some ("h_" ++ b)

/-- The name of a step that proves the `goal` of the theorem under one or two hypotheses, as the cases of a proof do: only the hypotheses say
which case it is, so `(hu : ¬G.Reachable w u) : …` is `h_of_not_reachable`. -/
def caseName? (type goal : Expr) (taken : String → Bool) : MetaM (Option String) := do
  let ctx := mkCtx (← getEnv)
  forallTelescope type fun xs concl => do
    if (← instantiateMVars concl).consumeMData != (← instantiateMVars goal).consumeMData then return none
    let mut ws : Array String := #[]
    for x in xs do
      let t ← instantiateMVars (← inferType x)
      if (← isProp t) || (← isClass? t).isSome then ws := ws.push (join (hypWords ctx t))
    if ws.isEmpty || ws.size > 2 || ws.contains "" then return none
    let n := "of_" ++ "_of_".intercalate ws.toList
    return if n.length > maxStepName || taken ("h_" ++ n) then none else some ("h_" ++ n)

end Paclib.Naming
