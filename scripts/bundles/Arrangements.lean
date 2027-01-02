import Mathlib

/-!
How the rings are arranged in Mathlib's theorems about several rings (docs/ring-systems.md §7):

  lake env lean scripts/bundles/Arrangements.lean

Reads every theorem with a hypothesis `RingHomCompTriple`, takes `i ≤ j` when its hypotheses give a homomorphism from ring `i` to ring `j`, and
counts the preorders up to renaming the rings. `1<2,3` means that ring 1 has homomorphisms to rings 2 and 3. Takes about 15 seconds.
-/

open Lean Meta

/-- The rings of a theorem, the pairs with a homomorphism, and whether some of the rings are commutative and others are any semiring. -/
def arrangement (type : Expr) : MetaM (Option (Nat × List (Nat × Nat) × Bool)) :=
  forallTelescope type fun xs _ ↦ do
    let mut rings : Array Expr := #[]
    let mut maps : List (Nat × Nat) := []
    let mut triple := false
    for x in xs do
      let ty ← inferType x
      let isTriple := ty.isAppOf ``RingHomCompTriple
      unless isTriple || ty.isAppOf ``RingHomInvPair do continue
      triple := triple || isTriple
      let args := ty.getAppArgs[0:if isTriple then 3 else 2].toArray
      for a in args do unless rings.contains a do rings := rings.push a
      let ix := args.map rings.idxOf
      maps := maps ++ if isTriple then [(ix[0]!, ix[1]!), (ix[1]!, ix[2]!)] else [(ix[0]!, ix[1]!), (ix[1]!, ix[0]!)]
    unless triple do return none
    let mut kinds : List Name := []
    for x in xs do
      let ty ← inferType x
      if ty.isApp && rings.contains ty.appArg! && (← isClass? ty).isSome then kinds := ty.getAppFn.constName :: kinds
    return some (rings.size, maps, kinds.contains ``CommSemiring && kinds.contains ``Semiring)

/-- The preorder that the maps generate, written in the way that comes first among all ways to number the rings. -/
def normalForm (n : Nat) (maps : List (Nat × Nat)) : String := Id.run do
  let mut le := maps
  for _ in List.range n do
    le := (le ++ le.flatMap fun (i, j) ↦ le.filterMap fun (j', k) ↦ if j == j' then some (i, k) else none).eraseDups
  let forms := (List.range n).permutations.map fun p ↦
    "  ".intercalate <| (List.range n).map fun i ↦
      let above := (List.range n).filter fun j ↦ i != j && le.contains (p[i]!, p[j]!)
      s!"{i + 1}<" ++ ",".intercalate (above.map fun j ↦ toString (j + 1))
  return forms.foldl (fun a b ↦ if b < a then b else a) forms.head!

run_meta do
  let env ← getEnv
  let mut count : Std.HashMap String (Nat × Name) := {}
  let mut mixed := 0
  for (c, ci) in env.constants.map₁.toList do
    let some mi := env.getModuleIdxFor? c | continue
    unless env.header.moduleNames[mi.toNat]!.getRoot == `Mathlib && !c.isInternalDetail && ci matches .thmInfo _ do continue
    unless ci.type.getUsedConstants.contains ``RingHomCompTriple do continue
    let some (n, maps, mix) ← arrangement ci.type | continue
    if mix then mixed := mixed + 1
    let form := normalForm n maps
    count := count.insert form ((count.getD form (0, c)).1 + 1, c)
  let rows := count.toArray.qsort fun a b ↦ a.2.1 > b.2.1
  logInfo m!"{(rows.map (·.2.1)).sum} theorems, {rows.size} arrangements, {mixed} theorems with CommSemiring and Semiring"
  for (form, k, c) in rows do logInfo m!"{k}: {form}   such as {c}"
