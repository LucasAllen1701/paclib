import Paclib.Tactic.Gen.Classes
import Paclib.Tactic.AU.Stmts

/-!
Weaker classes for the type variables of theorems, found from their proofs (docs/existing-tools.md §7). `scripts/gen/classes.py find` puts the imports in and runs it:

  PART=0/6 lake env lean FILE

One line of JSON for each type variable: its classes before and after, and the new statement if a class is weaker and nothing else is asked for.
-/

open Lean Meta Paclib.Gen

set_option maxHeartbeats 0 in
run_meta do
  let env ← getEnv
  let (part, parts) := match ((← IO.getEnv "PART").getD "0/1").splitOn "/" with
    | [a, b] => (a.toNat!, b.toNat!)
    | _ => (0, 1)
  let mut names : Array Name := #[]
  for (n, ci) in env.constants.map₁.toList do
    let some m := env.getModuleIdxFor? n | continue
    let m := env.header.moduleNames[m.toNat]!
    unless m.getRoot == `Paclib && !(`Paclib.Tactic).isPrefixOf m && ci matches .thmInfo _ do continue
    if Paclib.AU.auxTheorem env n || isPrivateName n then continue
    names := names.push n
  let chosen := (names.qsort Name.lt).zipIdx.filter fun (_, i) => i % parts == part
  for (n, _) in chosen do
    for i in ← Classes.variables n do
      let t₀ ← IO.monoMsNow
      let act : MetaM (List (String × Json)) := withCurrHeartbeats <| withTheReader Core.Context (fun c => { c with maxHeartbeats := 100000 * 1000 }) do
        let some f ← Classes.search n i (n.appendAfter "_gen") | return []
        return [("before", toJson f.before), ("after", toJson f.after), ("free", toJson f.free), ("empty", toJson (← f.saysNothingNew)),
          ("text", toJson (toString (← ppExpr f.result.type)))]
      let fields ← tryCatchRuntimeEx act fun e => return [("error", toJson ((← e.toMessageData.toString).take 200).toString)]
      IO.println (Json.mkObj ([("theorem", toJson (toString n)), ("pos", toJson i), ("ms", toJson ((← IO.monoMsNow) - t₀))] ++ fields)).compress
