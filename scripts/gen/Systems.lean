import Mathlib
import Paclib.Algebra.Ring.CompTypeclasses
import Paclib.Tactic.Gen.System

/-!
Every theorem of Mathlib about several rings, for a system of rings (docs/ring-systems.md):

  PART=0/4 lake env lean scripts/gen/Systems.lean > part0.jsonl

Reads the theorems with a hypothesis `RingHomCompTriple`, or with `PAIRS=1` also those with `RingHomInvPair`, states each for a `RingSystem`, has the kernel check that and the original
from it, and writes both as text. One line of JSON for each. `scripts/gen/systems.py` runs the parts and counts.
-/

open Lean Meta Elab Command Paclib.Gen

run_cmd do
  let env ← getEnv
  let (part, parts) := match ((← IO.getEnv "PART").getD "0/1").splitOn "/" with
    | [a, b] => (a.toNat!, b.toNat!)
    | _ => (0, 1)
  let pairs := (← IO.getEnv "PAIRS").any (!·.isEmpty)
  let mut names : Array Name := #[]
  for (c, ci) in env.constants.map₁.toList do
    let some mi := env.getModuleIdxFor? c | continue
    unless env.header.moduleNames[mi.toNat]!.getRoot == `Mathlib && !c.isInternalDetail && ci matches .thmInfo _ do continue
    let laws ← liftTermElabM <| forallTelescope ci.type fun xs _ => xs.filterM fun x => do
      let t ← inferType x
      return t.isAppOf `RingHomCompTriple || (pairs && t.isAppOf `RingHomInvPair)
    -- written by Lean for every definition and structure
    let auto := ["congr_simp", "sizeOf_spec", "injEq", "inj"].contains c.getString!
    unless laws.isEmpty || auto do names := names.push c
  let chosen := (names.qsort Name.lt).zipIdx.filter fun (_, i) => i % parts == part
  for (n, _) in chosen do
    let t₀ ← IO.monoMsNow
    let env ← getEnv
    let name := n.appendAfter "_gen"
    let fields ← try
        let r ← liftTermElabM (System.generalize n name)
        let same := r.original.isSome
        liftTermElabM r.add
        let fields := [("rings", toJson r.rings), ("back", toJson same)]
        -- names as in paclib, and nothing open
        let written ← withNamespace `Paclib <| withScope (fun s => { s with openDecls := [] }) (System.write n name n.getString!)
        match written with
        | .ok t => pure (fields ++ [("text", toJson t.text), ("own", toJson t.ownProof)])
        | .error why => pure (fields ++ [("refused", toJson why)])
      catch e => pure [("error", toJson (← e.toMessageData.toString))]
    setEnv env
    IO.println (Json.mkObj ([("theorem", toJson (toString n)), ("ms", toJson ((← IO.monoMsNow) - t₀))] ++ fields)).compress
