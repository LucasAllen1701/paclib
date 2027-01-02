import Paclib.Tactic.Gen.Repeats
import Paclib.Tactic.Source

/-!
# `#repeats` and `paclib repeats`

`#repeats thm` shows what the proof of `thm` repeats (`Paclib.Tactic.Gen.Repeats`). `paclib repeats` does it for every theorem of some modules and
writes one JSON line for each proof with a repeat.
-/

namespace Paclib.Repeats

open Lean Meta Elab Command

/-- What a report says, as text. -/
structure Shown where
  facts : Array (Array String × String × Array String × Int)
  calls : Array (Array String)
  constructions : Array (Array String × String × Array String)
  turn : Array String
  pairs : Array String
  alone : Array String

def Report.shown (r : Report) (p : Proof) : MetaM Shown := do
  let name (i : Nat) : String := toString p.entries[i]!.name
  let names (f : RepeatedFact) : Array String := f.places.map (name ·.entry)
  let show' (e : Expr) : MetaM String := withLCtx {} {} do return toString (← ppExpr e)
  let facts ← r.facts.mapM fun f => return (names f, ← show' f.lem.type, f.gone.map name, f.saves)
  let constructions ← r.constructions.mapM fun c => return (c.entries.map name, ← show' c.common.value, c.near.map toString)
  return { facts, calls := r.calls.map names, constructions
           turn := ← withLCtx p.lctx {} do
             let mut out := #[]
             let mut seen : Array Expr := #[]
             for (x, y) in r.turn do
               if x == y then continue
               if r.swap then
                 unless seen.contains x do
                   seen := seen.push y
                   out := out.push s!"{← ppExpr x} ↔ {← ppExpr y}"
               else out := out.push s!"{← ppExpr x} ↦ {← ppExpr y}"
             return out
           pairs := r.pairs.map fun (i, j) => s!"{name i} / {name j}"
           alone := ← withLCtx p.lctx {} do r.alone.mapM fun x => return s!"{← ppExpr x} : {← ppExpr (← inferType x)}" }

/-- Is there anything to tell? -/
def Report.any (r : Report) : Bool := !r.facts.isEmpty || !r.calls.isEmpty || !r.constructions.isEmpty

def Shown.text (s : Shown) (r : Report) : String := Id.run do
  let list (xs : Array String) := ", ".intercalate xs.toList
  let mut out := s!"{(privateToUserName? r.thm).getD r.thm}: {r.steps} steps"
  if !r.any then return out ++ "\nNothing in it repeats."
  for (ns, t, gone, _) in s.facts do
    out := out ++ s!"\n\nOne lemma for {list ns}:\n  {t.replace "\n" "\n  "}"
    unless gone.isEmpty do out := out ++ s!"\nWith it, nothing needs {list gone}."
  unless s.calls.isEmpty do
    out := out ++ "\n\nThe same fact each time, but a lemma would save little: " ++ "; ".intercalate (s.calls.map list).toList
  for (ns, v, near) in s.constructions do
    out := out ++ s!"\n\nOne construction for {list ns}:\n  {v.replace "\n" "\n  "}"
    unless near.isEmpty do out := out ++ s!"\nThe library builds these in the same way: {list near}"
  unless s.pairs.isEmpty || !r.swap do
    out := out ++ s!"\n\nTwo halves, with {list s.turn}:\n  {list s.pairs}"
    unless s.alone.isEmpty do out := out ++ s!"\nHypotheses without a partner: {list s.alone}"
  return out

/-- What the source gives a name in the lines of `n`; `lines` is the file. -/
def writtenIn (env : Environment) (lines : Array String) (n : Name) : Option (Std.HashMap String (Array Nat)) := do
  let r ← declRangeExt.find? env n
  return writtenNames (lines.extract (r.range.pos.line - 1) r.range.endPos.line)

/-- Show what the proof of a theorem repeats. -/
elab "#repeats " d:ident : command => liftTermElabM do
  let n ← realizeGlobalConstNoOverloadWithInfo d
  let env ← getEnv
  let lines : Option (Array String) ← match env.getModuleIdxFor? n with
    | none => pure (some ((← getFileMap).source.splitOn "\n").toArray)
    | some i => do (← findSource env.header.moduleNames[i.toNat]!).mapM fun f => IO.FS.lines f
  let (r, p) ← repeatsOf n (lines.bind (writtenIn env · n))
  logInfo ((← r.shown p).text r)

def Shown.toJson (s : Shown) (r : Report) (module : Name) (ms : Nat) : Json :=
  Json.mkObj [("theorem", Lean.toJson (toString ((privateToUserName? r.thm).getD r.thm))), ("module", Lean.toJson (toString module)), ("steps", Lean.toJson r.steps), ("ms", Lean.toJson ms),
    ("facts", Json.arr (s.facts.map fun (ns, t, gone, saves) =>
      Json.mkObj [("steps", Lean.toJson ns), ("lemma", Lean.toJson t), ("gone", Lean.toJson gone), ("saves", Lean.toJson saves)])),
    ("calls", Lean.toJson s.calls),
    ("constructions", Json.arr (s.constructions.map fun (ns, v, near) =>
      Json.mkObj [("lets", Lean.toJson ns), ("value", Lean.toJson v), ("near", Lean.toJson near)])),
    ("turn", Lean.toJson s.turn), ("swap", Lean.toJson r.swap), ("pairs", Lean.toJson s.pairs), ("alone", Lean.toJson s.alone)]

/-- Read the proofs of the theorems of `mods`, for at most `seconds` in each module and `perProof` in each proof. -/
def runRepeats (roots mods : Array Name) (out : System.FilePath) (seconds : Nat) (perProof : Nat := 20) : IO Unit := do
  -- the clock that stops a proof
  let running ← IO.mkRef (none : Option (Nat × IO.CancelToken))
  discard <| IO.asTask (prio := .dedicated) do
    while !(← IO.checkCanceled) do
      IO.sleep 200
      if let some (t, tk) ← running.get then
        if (← IO.monoMsNow) > t + perProof * 1000 then tk.set
  let env ← importModules ((roots ++ mods).map fun m => { module := m }) {} (trustLevel := 1024) (loadExts := true)
  let h ← IO.FS.Handle.mk out .write
  let opts := ({} : Options).set `Elab.async false
  let ctx : Core.Context := { fileName := "<repeats>", fileMap := default, maxHeartbeats := 0, maxRecDepth := 20000, options := opts }
  for m in mods do
    let some i := env.getModuleIdx? m | throw (IO.userError s!"{m} is not in the build")
    let lines ← (← findSource m).mapM fun f => IO.FS.lines f
    let t0 ← IO.monoMsNow
    let mut read := 0
    let mut slow := 0
    for n in env.header.moduleData[i.toNat]!.constNames do
      let some ci := env.find? n | continue
      unless ci.isTheorem && !AU.auxTheorem env n && (declRangeExt.find? env n).isSome do continue
      if (← IO.monoMsNow) - t0 > seconds * 1000 then
        slow := slow + 1
        continue
      let t ← IO.monoMsNow
      let act : MetaM (Option Json) := do
        let some (r, p) ← Gen.bounded 1000000 (repeatsOf n (lines.bind (writtenIn env · n))) | return some (Json.mkObj [("theorem", Lean.toJson (toString ((privateToUserName? n).getD n))), ("failed", true)])
        if r.any then return some ((← r.shown p).toJson r m ((← IO.monoMsNow) - t)) else return none
      let tk ← IO.CancelToken.new
      running.set (t, tk)
      let j? : Option Json ← try pure (← (act.run' Elab.Command.mkMetaContext {}).toIO { ctx with cancelTk? := some tk } { env }).1 catch ex => do
        unless ← tk.isSet do throw ex
        pure (some (Json.mkObj [("theorem", Lean.toJson (toString ((privateToUserName? n).getD n))), ("failed", true)]))
      running.set none
      read := read + 1
      if let some j := j? then
        h.putStrLn j.compress
        h.flush
    h.putStrLn (Json.mkObj [("module", Lean.toJson (toString m)), ("read", Lean.toJson read), ("notRead", Lean.toJson slow),
      ("ms", Lean.toJson ((← IO.monoMsNow) - t0))]).compress
    h.flush

end Paclib.Repeats
