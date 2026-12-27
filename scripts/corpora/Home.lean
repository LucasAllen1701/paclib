import Lean.Elab.Frontend
import Mathlib

/-!
# Where does a lemma go?

usage: lake env lean --run scripts/corpora/Home.lean FILE.lean

The rule of SPEC §9.1: a lemma goes to the earliest place that fits, which is next to the last definition its statement
mentions. For each theorem of a Lean file this prints the Mathlib module of that definition, `home` (among the modules that
the statement's constants come from, the one that imports the most of the others), the modules that `home` does not import
but the statement needs (`also`), and the ones that only the proof needs (`proof`).
-/

open Lean Elab

unsafe def main (args : List String) : IO UInt32 := do
  let [file] := args | IO.eprintln "usage: Home.lean FILE.lean"; return 1
  enableInitializersExecution
  initSearchPath (← findSysroot)
  let input ← IO.FS.readFile file
  let ictx := Parser.mkInputContext input file
  let (header, pstate, msgs) ← Parser.parseHeader ictx
  let (env, msgs) ← processHeader header {} msgs ictx (trustLevel := 1024)
  let s ← IO.processCommands ictx pstate (Command.mkState env msgs {})
  for m in s.commandState.messages.toList do
    if m.severity == .error then IO.eprintln (← m.toString)
  let env := s.commandState.env
  let mods := env.header.moduleNames
  let mut direct : Array (Array Nat) := #[]
  let mut idx : Std.HashMap Name Nat := {}
  for i in [0:mods.size] do idx := idx.insert mods[i]! i
  for d in env.header.moduleData do direct := direct.push (d.imports.filterMap (idx[·.module]?))
  -- what a module imports, directly or not; modules come after their imports
  let closure (i : Nat) : Std.HashSet Nat := Id.run do
    let mut seen : Std.HashSet Nat := {}
    let mut todo := [i]
    repeat
      match todo with
      | [] => break
      | j :: rest =>
        if seen.contains j then todo := rest
        else
          seen := seen.insert j
          todo := direct[j]!.toList ++ rest
    return seen
  let modsOf (e : Expr) : Std.HashSet Nat := e.getUsedConstants.foldl (init := {}) fun s c =>
    match env.getModuleIdxFor? c with | some i => s.insert i.toNat | none => s
  for (n, ci) in env.constants.map₂.toList do
    let .thmInfo v := ci | continue
    if n.isInternalDetail then continue
    let st := modsOf v.type
    let mut best : Option (Nat × Nat × Std.HashSet Nat) := none
    for i in st.toList do
      let c := closure i
      let k := (st.toList.filter c.contains).length
      let better := match best with | none => true | some (j, l, _) => k > l || (k == l && i > j)
      if better then best := some (i, k, c)
    let some (i, _, c) := best | continue
    let also := st.toList.filter (!c.contains ·)
    let proof := (modsOf v.value).toList.filter fun j => !c.contains j && !also.contains j
    -- of these, only the ones that no other imports
    let top (l : List Nat) := l.filter fun j => !l.any fun k => k != j && (closure k).contains j
    IO.println <| Json.compress <| Json.mkObj [("name", toJson (toString n)), ("home", toJson (toString mods[i]!)),
      ("also", toJson ((top also).map (toString mods[·]!))), ("proof", toJson ((top proof).map (toString mods[·]!)))]
  return 0
