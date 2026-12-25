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

end Paclib.Naming
