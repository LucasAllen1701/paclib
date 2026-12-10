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
  "usage: lake exe paclib extract [--out DIR] [--min-rate PCT] [--flatten cse|full] [--no-nf]\n\
   \x20                             [--min-nf-rate PCT] MODULE...\n\
   \n\
   Re-elaborates each module, extracts every theorem's proof term as paclib IR (with tactic leaves\n\
   for decision procedures), and round-trips it through Lean syntax and the kernel (M0). Then\n\
   computes each proof's have/show normal form (M1a) and round-trips that too, unless --no-nf.\n\
   --flatten cse (default) adds a have only for shared sub-proofs; --flatten full (or a bare\n\
   --flatten) also flattens every nested proof.\n\
   Writes DIR/MODULE.jsonl (one record per theorem), DIR/MODULE.summary.json, DIR/summary.json and\n\
   DIR/MODULE.nf.lean (the normal forms as declarations, for review). DIR defaults to data/.\n\
   With --min-rate / --min-nf-rate, exits with code 2 if the overall round-trip rate of the M0\n\
   printing / of the normal form is below PCT percent."

structure Flags where
  out : System.FilePath := "data"
  minRate : Nat := 0
  minNFRate : Nat := 0
  nf : Bool := true
  flatten : Flatten := .cse

def Flags.childArgs (f : Flags) : Array String :=
  #["extract", "--out", f.out.toString, "--flatten", toString f.flatten] ++ (if f.nf then #[] else #["--no-nf"])

/-- Extract one module in this process; writes `DIR/MODULE.jsonl` and `DIR/MODULE.summary.json`. -/
unsafe def extractOne (flags : Flags) (mod : Name) : IO UInt32 := do
  let out := flags.out
  let some path ← findSource mod
    | IO.eprintln s!"cannot find the source of {mod}"; return 1
  initSearchPath (← findSysroot)
  enableInitializersExecution
  IO.println s!"extracting {mod} from {path}"
  let h ← IO.FS.Handle.mk (out / s!"{mod}.jsonl") .write
  let hnf ← IO.FS.Handle.mk (out / s!"{mod}.nf.lean") .write
  hnf.putStrLn s!"/-! Normal forms (M1a, --flatten {flags.flatten}) of the theorems in {mod}, for review.\n\
    Each proof round-tripped through Lean and the kernel as a term; this file is not meant to\n\
    compile on its own (namespaces, `variable`s and `open`s are not reproduced). -/\n"
  let s ← extractFile path mod (nfOn := flags.nf) (cfg := { flatten := flags.flatten }) fun r => do
    h.putStrLn r.toJson.compress
    if let some nf := r.nf then
      if nf.ok then hnf.putStrLn (nf.decl ++ "\n")
      else hnf.putStrLn s!"-- {r.name}: no normal form ({nf.rt.stage})\n"
  h.flush
  hnf.flush
  IO.FS.writeFile (out / s!"{mod}.summary.json") s.toJson.pretty
  IO.println s.toJson.pretty
  return 0

/-- Extract several modules, each in its own process (Lean cannot import twice in one process),
then write `DIR/summary.json` with per-file and overall numbers. -/
unsafe def extractMain (args : List String) : IO UInt32 := do
  let mut flags : Flags := {}
  let mut mods : Array Name := #[]
  let mut rest := args
  while !rest.isEmpty do
    match rest with
    | "--out" :: d :: tl => flags := { flags with out := d }; rest := tl
    | "--min-rate" :: r :: tl => flags := { flags with minRate := r.toNat?.getD 0 }; rest := tl
    | "--min-nf-rate" :: r :: tl => flags := { flags with minNFRate := r.toNat?.getD 0 }; rest := tl
    | "--no-nf" :: tl => flags := { flags with nf := false }; rest := tl
    | "--flatten" :: m :: tl =>
      -- `--flatten cse|full`; a bare `--flatten` (as SPEC §5.3 writes it) means `full`
      match Flatten.ofString? m with
      | some fl => flags := { flags with flatten := fl }; rest := tl
      | none => flags := { flags with flatten := .full }; rest := m :: tl
    | ["--flatten"] => flags := { flags with flatten := .full }; rest := []
    | m :: tl => mods := mods.push m.toName; rest := tl
    | [] => break
  if mods.isEmpty then IO.eprintln usage; return 1
  let out := flags.out
  IO.FS.createDirAll out
  if h : mods.size = 1 then
    if flags.minRate == 0 && flags.minNFRate == 0 then return ← extractOne flags mods[0]
  let self ← IO.appPath
  let mut files : Array Json := #[]
  let mut tot : Std.HashMap String Nat := {}
  let keys := ["theorems", "roundTripTextOk", "bodyFound", "roundTripTextOkSourceBodies", "nfOk",
    "nfOkSourceBodies", "nfWithNotation", "nfWithHaves", "nfHaves", "nfSharedHaves", "sizeTheorems",
    "srcSize", "m0Size", "nfSize", "m0IRSize", "nfIRSize"]
  for mod in mods do
    let child ← IO.Process.spawn { cmd := self.toString, args := flags.childArgs.push (toString mod) }
    let code ← child.wait
    if code != 0 then IO.eprintln s!"extraction of {mod} failed (exit code {code})"; return code
    let j ← IO.ofExcept (Json.parse (← IO.FS.readFile (out / s!"{mod}.summary.json")))
    for k in keys do
      tot := tot.insert k (tot.getD k 0 + ((j.getObjValAs? Nat k).toOption.getD 0))
    files := files.push j
  let g (k : String) : Nat := tot.getD k 0
  let pct (a b : Nat) : Float := if b == 0 then 0 else (Float.ofNat a / Float.ofNat b * 1000).round / 10
  let show1 (x : Float) : String :=
    let t := (x * 10).round.toUInt64.toNat
    s!"{t / 10}.{t % 10}"
  let total := g "theorems"
  let ok := g "roundTripTextOk"
  let source := g "bodyFound"
  let sourceOk := g "roundTripTextOkSourceBodies"
  let overall := Json.mkObj ([("theorems", Json.num total), ("roundTripTextOk", ok),
    ("roundTripRateText", Lean.toJson (pct ok total)),
    ("sourceTheorems", source), ("sourceRoundTripTextOk", sourceOk),
    ("sourceRoundTripRateText", Lean.toJson (pct sourceOk source))] ++
    (if flags.nf then [("flatten", Json.str (toString flags.flatten)),
      ("nfRate", Lean.toJson (pct (g "nfOk") total)),
      ("nfRateSource", Lean.toJson (pct (g "nfOkSourceBodies") source))] ++
      (keys.drop 4).map (fun k => (k, Lean.toJson (g k))) else []) ++
    [("files", Json.arr files)])
  IO.FS.writeFile (out / "summary.json") overall.pretty
  IO.println s!"overall: {ok}/{total} theorems round-trip ({show1 (pct ok total)}%); \
    theorems with a source proof: {sourceOk}/{source} ({show1 (pct sourceOk source)}%)"
  if flags.nf then
    IO.println s!"normal form (--flatten {flags.flatten}): {g "nfOk"}/{total} round-trip \
      ({show1 (pct (g "nfOk") total)}%), {g "nfWithNotation"} with notation, \
      {g "nfWithHaves"} with haves ({g "nfHaves"} haves, {g "nfSharedHaves"} shared); \
      source size over {g "sizeTheorems"} theorems: written {g "srcSize"}, M0 {g "m0Size"}, \
      normal form {g "nfSize"}"
  let mut code : UInt32 := 0
  if pct ok total < Float.ofNat flags.minRate then
    IO.eprintln s!"round-trip rate {show1 (pct ok total)}% is below the required {flags.minRate}%"
    code := 2
  if flags.nf && pct (g "nfOk") total < Float.ofNat flags.minNFRate then
    IO.eprintln s!"normal-form round-trip rate {show1 (pct (g "nfOk") total)}% is below the required \
      {flags.minNFRate}%"
    code := 2
  return code

unsafe def main (args : List String) : IO UInt32 := do
  match args with
  | "extract" :: rest => extractMain rest
  | _ => IO.eprintln usage; return 1
