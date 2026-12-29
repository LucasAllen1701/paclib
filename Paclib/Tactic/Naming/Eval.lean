import Paclib.Tactic.Naming.Rank

/-!
# Naming: the real names, for ranking and testing

Writes, for the theorems of a library that is already well named (Mathlib), the real name next to
all the names the tool considers, in its
order. `scripts/naming/rank.py` learns from this which names to prefer, and
measures how often the tool agrees with Mathlib. paclib's own names can be written out in the same way.
-/

namespace Paclib.Naming

open Lean Meta

/-- Was this theorem named by a person? Leaves out internal and private names, fields of structures
unnamed instances, and names that are only kept for a while. -/
def namedByHand (c : Name) : MetaM Bool := do
  let env ← getEnv
  if c.isInternalDetail || isPrivateName c || env.isProjectionFn c || Linter.isDeprecated env c then return false
  let .str _ s := c | return false
  if s.startsWith "inst" && (← isInstance c) then return false
  return (← findDeclarationRanges? c).isSome

/-- Write every `m`-th theorem of the library `root`, starting with the `k`-th, to `out`. With `space`, the tool is told the namespace. For a
library other than Mathlib, it is told the namespace without the library's own name in front, and paclib's weights are used. -/
def dump (root : Name) (k m : Nat) (space : Bool) (out : System.FilePath) : MetaM Nat := do
  let env ← getEnv
  let ctx := mkCtx env
  let house := root != `Mathlib
  let h ← IO.FS.Handle.mk out .write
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
    let here := if house then some (c.getPrefix.replacePrefix root .anonymous) else if space then some c.getPrefix else none
    let (s, cs) ← withCurrHeartbeats <| formsOf ctx type here
    -- best first, and each name with all its forms
    let place : Std.HashMap (Option Name × String) Nat :=
      .ofList ((rank s cs here house).zipIdx.map fun ((c, _), j) => ((c.ns, c.base), j)).toList
    let cs := (cs.zipIdx.qsort fun (a, i) (b, j) =>
      let (a, b) := (place.getD (a.ns, a.base) 0, place.getD (b.ns, b.base) 0)
      a < b || (a == b && i < j)).map (·.1)
    let lemma_ ← if house then withCurrHeartbeats <| lemmaNames c type 1000 else pure #[]
    h.putStrLn <| Json.compress <| Json.mkObj [("name", toJson c.toString), ("mod", toJson mod.toString),
      ("space", toJson here.isSome), ("house", toJson house), ("lemma", toJson (lemma_.map (·.toString))),
      ("shape", Json.arr #[toJson s.rel, toJson s.l, toJson s.r, toJson s.hyps, toJson s.dot, toJson s.law]),
      ("cls", toJson s.cls), ("sides", toJson #[s.lw, s.rw]), ("hyps", Json.arr (s.hw.map fun (k, ws) => Json.arr #[toJson k, toJson ws])),
      ("cands", toJson (cs.map fun x => #[x.form, (x.ns.map (·.toString)).getD "", x.base]))]
    written := written + 1
  return written

end Paclib.Naming
