import Paclib

open Lean Paclib

/-- Find the source file of a module in this package or one of its dependencies. -/
def findSource (mod : Name) : IO (Option System.FilePath) := do
  let rel := (mod.components.map toString |> System.mkFilePath).addExtension "lean"
  let mut roots : Array System.FilePath := #["."]
  let pkgs : System.FilePath := ".lake" / "packages"
  if ← pkgs.isDir then
    for d in ← pkgs.readDir do roots := roots.push d.path
  for r in roots do
    if ← (r / rel).pathExists then return some (r / rel)
  return none

def usage : String :=
  "usage: lake exe paclib extract [--out DIR] [--min-rate PCT] MODULE...\n\
   \n\
   Re-elaborates each module, extracts every theorem's proof term as paclib IR (with tactic leaves\n\
   for decision procedures), and round-trips it through Lean syntax and the kernel.\n\
   Writes DIR/MODULE.jsonl (one record per theorem), DIR/MODULE.summary.json and DIR/summary.json.\n\
   DIR defaults to data/. With --min-rate, exits with code 2 if the overall round-trip rate is\n\
   below PCT percent."

/-- Extract one module in this process; writes `DIR/MODULE.jsonl` and `DIR/MODULE.summary.json`. -/
unsafe def extractOne (out : System.FilePath) (mod : Name) : IO UInt32 := do
  let some path ← findSource mod
    | IO.eprintln s!"cannot find the source of {mod}"; return 1
  initSearchPath (← findSysroot)
  enableInitializersExecution
  IO.println s!"extracting {mod} from {path}"
  let h ← IO.FS.Handle.mk (out / s!"{mod}.jsonl") .write
  let s ← extractFile path mod fun r => h.putStrLn r.toJson.compress
  h.flush
  IO.FS.writeFile (out / s!"{mod}.summary.json") s.toJson.pretty
  IO.println s.toJson.pretty
  return 0

/-- Extract several modules, each in its own process (Lean cannot import twice in one process),
then write `DIR/summary.json` with per-file and overall numbers. -/
unsafe def extractMain (args : List String) : IO UInt32 := do
  let mut out : System.FilePath := "data"
  let mut mods : Array Name := #[]
  let mut minRate : Nat := 0
  let mut rest := args
  while !rest.isEmpty do
    match rest with
    | "--out" :: d :: tl => out := d; rest := tl
    | "--min-rate" :: r :: tl => minRate := r.toNat?.getD 0; rest := tl
    | m :: tl => mods := mods.push m.toName; rest := tl
    | [] => break
  if mods.isEmpty then IO.eprintln usage; return 1
  IO.FS.createDirAll out
  if h : mods.size = 1 then
    if minRate == 0 then return ← extractOne out mods[0]
  let self ← IO.appPath
  let mut files : Array Json := #[]
  let mut total := 0
  let mut ok := 0
  let mut source := 0
  let mut sourceOk := 0
  for mod in mods do
    let child ← IO.Process.spawn { cmd := self.toString, args := #["extract", "--out", out.toString, toString mod] }
    let code ← child.wait
    if code != 0 then IO.eprintln s!"extraction of {mod} failed (exit code {code})"; return code
    let j ← IO.ofExcept (Json.parse (← IO.FS.readFile (out / s!"{mod}.summary.json")))
    let get (k : String) : Nat := (j.getObjValAs? Nat k).toOption.getD 0
    total := total + get "theorems"
    ok := ok + get "roundTripTextOk"
    source := source + get "bodyFound"
    sourceOk := sourceOk + get "roundTripTextOkSourceBodies"
    files := files.push j
  let pct (a b : Nat) : Float := if b == 0 then 0 else (Float.ofNat a / Float.ofNat b * 1000).round / 10
  let show1 (x : Float) : String :=
    let t := (x * 10).round.toUInt64.toNat
    s!"{t / 10}.{t % 10}"
  let overall := Json.mkObj [("theorems", total), ("roundTripTextOk", ok),
    ("roundTripRateText", Lean.toJson (pct ok total)),
    ("sourceTheorems", source), ("sourceRoundTripTextOk", sourceOk),
    ("sourceRoundTripRateText", Lean.toJson (pct sourceOk source)),
    ("files", Json.arr files)]
  IO.FS.writeFile (out / "summary.json") overall.pretty
  IO.println s!"overall: {ok}/{total} theorems round-trip ({show1 (pct ok total)}%); \
    theorems with a source proof: {sourceOk}/{source} ({show1 (pct sourceOk source)}%)"
  if pct ok total < Float.ofNat minRate then
    IO.eprintln s!"round-trip rate {show1 (pct ok total)}% is below the required {minRate}%"
    return 2
  return 0

unsafe def main (args : List String) : IO UInt32 := do
  match args with
  | "extract" :: rest => extractMain rest
  | _ => IO.eprintln usage; return 1
