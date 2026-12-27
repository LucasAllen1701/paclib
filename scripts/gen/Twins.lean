import Mathlib

/-!
Pairs of names that `@[to_additive]` made from each other, one pair per line, for `paclib common --twins`.
Usage: `lake env lean --run scripts/gen/Twins.lean OUT`
-/

open Lean

unsafe def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let env ← importModules #[{ module := `Mathlib }] {} (loadExts := true)
  let h ← IO.FS.Handle.mk args.head! .write
  for (n, _) in env.constants.map₁.toList do
    if let some m := Mathlib.Tactic.Translate.findTranslationName? env Mathlib.Tactic.ToAdditive.data n then
      h.putStrLn s!"{n} {m}"
