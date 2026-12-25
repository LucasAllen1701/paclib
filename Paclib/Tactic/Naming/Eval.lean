import Paclib.Tactic.Naming.Rank

/-!
# Naming: the real names, for ranking and testing

Writes, for the theorems of a library that is already well named (Mathlib), the real name next to
all the names the tool considers, in its
order. `scripts/naming/rank.py` learns from this which form to prefer, and
measures how often the tool agrees with Mathlib.
-/

namespace Paclib.Naming

open Lean Meta

/-- Was this theorem named by a person? Leaves out internal and private names, fields of structures
and unnamed instances. -/
def namedByHand (c : Name) : MetaM Bool := do
  let env ← getEnv
  if c.isInternalDetail || isPrivateName c || env.isProjectionFn c then return false
  let .str _ s := c | return false
  if s.startsWith "inst" && (← isInstance c) then return false
  return (← findDeclarationRanges? c).isSome

/-- Write every `m`-th theorem of the library `root`, starting with the `k`-th, to `out`. -/
def dump (root : Name) (k m : Nat) (out : System.FilePath) : MetaM Nat := do
  let env ← getEnv
  let ctx := mkCtx env
  let h ← IO.FS.Handle.mk out .write
  -- one shape is shared by many theorems: read its counts once
  let mut counts : Std.HashMap String (Array (Std.HashMap String (Nat × Nat))) := {}
  let mut i := 0
  let mut written := 0
  let thms := env.constants.map₁.fold (init := #[]) fun acc c ci =>
    if ci matches .thmInfo _ then acc.push (c, ci.type) else acc
  for (c, type) in thms.qsort (fun a b => a.1.quickLt b.1) do
    let some mi := env.getModuleIdxFor? c | continue
    let mod := env.header.moduleNames[mi.toNat]!
    if mod.getRoot != root then continue
    unless ← namedByHand c do continue
    i := i + 1
    if i % m != k then continue
    let (s, cs) ← withCurrHeartbeats <| formsOf ctx type
    let key := s.levels[0]!
    let cnt := counts.getD key (lookup s.levels)
    counts := counts.insert key cnt
    let scored := cs.zipIdx.map fun (c, j) => (c, score cnt c.form, j)
    let cs := (scored.qsort fun (_, a, i) (_, b, j) => a > b || (a == b && i < j)).map (·.1)
    h.putStrLn <| Json.compress <| Json.mkObj [("name", toJson c.toString), ("mod", toJson mod.toString),
      ("shape", Json.arr #[toJson s.rel, toJson s.l, toJson s.r, toJson s.hyps, toJson s.dot, toJson s.law]),
      ("cands", toJson (cs.map fun x => #[x.form, (x.ns.map (·.toString)).getD "", x.base]))]
    written := written + 1
  return written

end Paclib.Naming
