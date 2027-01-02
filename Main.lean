import Paclib

open Lean Paclib

/-- A module name from the command line, split on `.` (unlike `String.toName`, this accepts
components that are not identifiers, such as `Analysis.Misc.Real-EReal-ENNReal`). -/
def modName (s : String) : Name :=
  (s.splitOn ".").foldl (fun n c => Name.str n (c.replace "«" "" |>.replace "»" "")) .anonymous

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

def compressUsage : String :=
  "usage: lake exe paclib compress --data DIR [--out DIR] [--learned FILE] [--stitch PATH]\n\
   \x20                              [-i ITERATIONS] [-a ARITY] [--no-mdl] MODULE...\n\
   \n\
   Library learning (M1b) over the normal forms in DIR/MODULE.jsonl (written by `extract`): Stitch\n\
   proposes abstractions, each is elaborated into a lemma and kernel-checked, and every proof\n\
   rewritten with it must round-trip. Writes the lemmas to FILE (a Lean file importing the\n\
   modules), the rewritten proofs to OUT/MODULE.m1b.lean and the numbers to OUT/compress.json.\n\
   The Stitch binary defaults to $PACLIB_STITCH, else .lake/stitch/target/release/compress\n\
   (scripts/stitch.sh builds it)."

/-- Indent every line of `s`. -/
private def indent (s : String) (k : Nat := 2) : String :=
  "\n".intercalate ((s.splitOn "\n").map fun l => if l.isEmpty then l else "".pushn ' ' k ++ l)

unsafe def compressMain (args : List String) : IO UInt32 := do
  let mut data : Option System.FilePath := none
  let mut out : Option System.FilePath := none
  let mut learned : Option System.FilePath := none
  let mut stitch : Option System.FilePath := (← IO.getEnv "PACLIB_STITCH").map (⟨·⟩)
  let mut cfg : CompressConfig := { stitch := ".lake/stitch/target/release/compress" }
  let mut mods : Array Name := #[]
  let mut rest := args
  while !rest.isEmpty do
    match rest with
    | "--data" :: d :: tl => data := some d; rest := tl
    | "--out" :: d :: tl => out := some d; rest := tl
    | "--learned" :: f :: tl => learned := some f; rest := tl
    | "--stitch" :: f :: tl => stitch := some f; rest := tl
    | "-i" :: n :: tl => cfg := { cfg with iterations := n.toNat?.getD 100 }; rest := tl
    | "-a" :: n :: tl => cfg := { cfg with arity := n.toNat?.getD 3 }; rest := tl
    | "--no-mdl" :: tl => cfg := { cfg with mdl := false }; rest := tl
    | m :: tl => mods := mods.push m.toName; rest := tl
    | [] => break
  let some dataDir := data | IO.eprintln compressUsage; return 1
  if mods.isEmpty then IO.eprintln compressUsage; return 1
  let outDir := out.getD dataDir
  if let some s := stitch then cfg := { cfg with stitch := s }
  unless ← cfg.stitch.pathExists do
    IO.eprintln s!"stitch not found at {cfg.stitch} (run scripts/stitch.sh or pass --stitch)"; return 1
  IO.FS.createDirAll outDir
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let env ← importModules (mods.map ({ module := · })) {} (loadExts := true)
  let thms ← loadCorpus dataDir mods
  let (res, _) ← compress env cfg outDir thms
  -- final uses of each abstraction
  let usesOf (a : Abstraction) : Array CThm :=
    res.theorems.filter fun t => t.active && t.body.mentions a.stitchName
  let libSize := res.accepted.foldl (fun (acc : Nat) a => acc + a.declSize) 0
  let sizeOf (t : CThm) : Nat := if t.active then t.size else t.nfSize
  let baseOf (t : CThm) : Nat := t.nfSize
  let sumBase (ts : Array CThm) : Nat := ts.foldl (fun acc t => acc + baseOf t) 0
  let sumSize (ts : Array CThm) : Nat := ts.foldl (fun acc t => acc + sizeOf t) 0
  -- library file
  if let some f := learned then
    let mut s := ""
    for m in mods do s := s ++ s!"import {m}\n"
    s := s ++ s!"\n/-!\n# Learned library (M1b)\n\nGenerated by `lake exe paclib compress` over the normal forms of \
      {", ".intercalate (mods.toList.map toString)}; do not edit by hand. Stitch proposed the \
      abstractions; each was elaborated into the lemma below and kernel-checked, and every proof \
      rewritten with it round-tripped through Lean and the kernel. See docs/M1b.md.\n-/\n\n\
      namespace {cfg.namespace_}\n\n"
    for a in res.accepted do
      let us := usesOf a
      let files := (us.map (·.module)).toList.eraseDups.length
      let inLib := (res.accepted.filter (·.pattern.mentions a.stitchName)).size
      s := s ++ s!"/-- Used in {us.size} proofs in {files} files{if inLib > 0 then s!" and {inLib} learned lemmas" else ""}; \
        saves {a.saved} characters ({a.stitchName}). -/\n{a.decl}\n\n"
    s := s ++ s!"end {cfg.namespace_}\n"
    IO.FS.writeFile f s
  -- rewritten proofs
  for m in mods do
    let mut s := s!"/-! Proofs of {m} rewritten with the learned library (M1b), for review. Each one \
      round-tripped through Lean and the kernel with `open {cfg.namespace_}`; like `MODULE.nf.lean`, \
      this file is not meant to compile on its own. -/\n\n"
    for t in res.theorems.filter (·.module == m) do
      if !t.active then continue
      let changed := t.decl != t.baseDecl
      s := s ++ (if changed then s!"-- rewritten: {t.nfSize} → {t.size} characters\n" else "") ++ t.decl ++ "\n\n"
    IO.FS.writeFile (outDir / s!"{m}.m1b.lean") s
  -- numbers
  let files := mods.map fun m =>
    let ts := res.theorems.filter (·.module == m)
    let before := ts.foldl (fun (acc : Nat) t => acc + baseOf t) 0
    let after := ts.foldl (fun (acc : Nat) t => acc + sizeOf t) 0
    let rewritten := (ts.filter fun t => t.decl != t.baseDecl).size
    let src := ts.filter (·.hasSource)
    Json.mkObj [("module", toString m), ("theorems", ts.size), ("compressed", (ts.filter (·.active)).size),
      ("rewritten", rewritten), ("before", before), ("after", after),
      ("sourceTheorems", src.size), ("sourceRewritten", (src.filter fun t => t.decl != t.baseDecl).size),
      ("sourceBefore", sumBase src),
      ("sourceAfter", sumSize src)]
  let before := res.theorems.foldl (fun (acc : Nat) t => acc + baseOf t) 0
  let after := res.theorems.foldl (fun (acc : Nat) t => acc + sizeOf t) 0
  let absJson := res.accepted.map fun a =>
    let us := usesOf a
    Json.mkObj [("name", toString a.name), ("stitch", a.stitchName), ("arity", a.arity),
      ("decl", a.decl), ("declSize", a.declSize), ("saved", a.saved), ("utility", a.utility),
      ("sitesWhenAccepted", a.sites), ("proofs", us.size),
      ("files", (us.map (·.module)).toList.eraseDups.length),
      ("usedInLibrary", (res.accepted.filter (·.pattern.mentions a.stitchName)).size),
      ("pattern", toString a.pattern)]
  let j := Json.mkObj [
    ("modules", Lean.toJson (mods.map toString)), ("theorems", res.theorems.size),
    ("compressed", (res.theorems.filter (·.active)).size),
    ("rewritten", (res.theorems.filter fun t => t.decl != t.baseDecl).size),
    ("before", before), ("afterProofs", after), ("library", libSize), ("after", after + libSize),
    ("sourceTheorems", (res.theorems.filter (·.hasSource)).size),
    ("sourceBefore", sumBase (res.theorems.filter (·.hasSource))),
    ("sourceAfter", sumSize (res.theorems.filter (·.hasSource))),
    ("proposed", res.accepted.size + res.rejected.size), ("accepted", res.accepted.size),
    ("files", Json.arr files), ("abstractions", Json.arr absJson),
    ("rejected", Json.arr (res.rejected.map fun (n, why) => Json.mkObj [("stitch", n), ("why", why)])),
    ("examples", Json.arr (res.examples.map fun (n, b, a) =>
      Json.mkObj [("theorem", toString n), ("before", b), ("after", a)]))]
  IO.FS.writeFile (outDir / "compress.json") j.pretty
  IO.println s!"compress: {res.accepted.size} of {res.accepted.size + res.rejected.size} abstractions kept; \
    source size {before} → {after} in proofs + {libSize} library = {after + libSize}"
  return 0

def tacticsUsage : String :=
  "usage: lake exe paclib tactics [--out DIR] [-Dname=value]... MODULE...\n\
   \n\
   M1c: re-elaborates each module and writes DIR/MODULE.tactics.jsonl, one record per theorem\n\
   written in the file: the proof's source range, its tokens (identifiers with the constant they\n\
   resolve to), its tactic sequences, and the lemmas each simp call used (as simp? reports them).\n\
   Options given with -D (as for lean) apply to the elaboration (e.g. a corpus's lakefile options)."

/-- An option given as `-Dname=value` (as for `lean`): a Boolean, a natural number or a string. -/
def parseOpt (opts : Options) (s : String) : Options :=
  match (s.drop 2).toString.splitOn "=" with
  | [n, v] =>
    let n := modName n
    if v == "true" then opts.set n true else if v == "false" then opts.set n false
    else match v.toNat? with
      | some k => opts.set n k
      | none => opts.set n v
  | _ => opts

/-- M1c extraction of tactic scripts; one module per process. -/
unsafe def tacticsMain (args : List String) : IO UInt32 := do
  let mut out : System.FilePath := "data"
  let mut mods : Array Name := #[]
  let mut opts : Options := {}
  let mut optArgs : Array String := #[]
  let mut rest := args
  while !rest.isEmpty do
    match rest with
    | "--out" :: d :: tl => out := d; rest := tl
    | o :: tl =>
      if o.startsWith "-D" then
        opts := parseOpt opts o; optArgs := optArgs.push o; rest := tl
      else mods := mods.push (modName o); rest := tl
    | [] => break
  if mods.isEmpty then IO.eprintln tacticsUsage; return 1
  IO.FS.createDirAll out
  if h : mods.size = 1 then
    let mod := mods[0]
    let some path ← findSource mod | IO.eprintln s!"cannot find the source of {mod}"; return 1
    initSearchPath (← findSysroot)
    enableInitializersExecution
    let t0 ← IO.monoMsNow
    let h ← IO.FS.Handle.mk (out / s!"{mod.toString (escape := false)}.tactics.jsonl") .write
    let n ← IO.mkRef 0
    let errs ← Tactics.extractFile path mod (opts := opts) fun r => do
      h.putStrLn (r.toJson mod).compress; n.modify (· + 1)
    h.flush
    IO.println s!"{mod}: {← n.get} theorems, {errs} elaboration errors, {((← IO.monoMsNow) - t0) / 1000} s"
    return if errs == 0 then 0 else 3
  let self ← IO.appPath
  let mut code : UInt32 := 0
  for mod in mods do
    let c ← (← IO.Process.spawn { cmd := self.toString, args := #["tactics", "--out", out.toString] ++ optArgs ++ #[mod.toString (escape := false)] }).wait
    if c != 0 then IO.eprintln s!"tactics: {mod} exited with code {c}"; code := c
  return code

def nameEvalUsage : String :=
  "usage: lake exe paclib name-eval [--every M] [--from K] [--root LIB] [--space] --out FILE MODULE...\n\
   \n\
   Imports the modules and writes, for every M-th theorem of the library LIB (default Mathlib),\n\
   its real name next to all the names the naming tool considers. Read by scripts/naming/rank.py.\n\
   --space tells the tool the namespace of each theorem."

/-- The naming tool against real names; see `Paclib.Tactic.Naming.Eval`. -/
unsafe def nameEvalMain (args : List String) : IO UInt32 := do
  let mut out : Option System.FilePath := none
  let mut every := 1
  let mut first := 0
  let mut root := `Mathlib
  let mut space := false
  let mut mods : Array Name := #[]
  let mut rest := args
  while !rest.isEmpty do
    match rest with
    | "--out" :: f :: tl => out := some f; rest := tl
    | "--every" :: n :: tl => every := max 1 (n.toNat?.getD every); rest := tl
    | "--from" :: n :: tl => first := n.toNat?.getD first; rest := tl
    | "--space" :: tl => space := true; rest := tl
    | "--root" :: r :: tl => root := modName r; rest := tl
    | m :: tl => mods := mods.push (modName m); rest := tl
    | [] => break
  let some outF := out | IO.eprintln nameEvalUsage; return 1
  if mods.isEmpty then IO.eprintln nameEvalUsage; return 1
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let env ← importModules (mods.map ({ module := · })) {} (loadExts := true)
  let (n, _) ← (Naming.dump root first every space outF).run'.toIO
    { fileName := "<name-eval>", fileMap := default, maxHeartbeats := 0 } { env }
  IO.println s!"{n} theorems written to {outF}"
  return 0

/-- M4a: generalize statement families. `--job FILE` lists the families (written by
`scripts/m4a/generalize.py`); the members' modules are imported; one JSON line per family. -/
unsafe def generalizeMain (args : List String) : IO UInt32 := do
  let mut job : Option System.FilePath := none
  let mut out : Option System.FilePath := none
  let mut hb : Nat := 400000
  let mut rest := args
  while !rest.isEmpty do
    match rest with
    | "--job" :: f :: tl => job := some f; rest := tl
    | "--out" :: f :: tl => out := some f; rest := tl
    | "--heartbeats" :: n :: tl => hb := n.toNat?.getD hb; rest := tl
    | _ :: tl => rest := tl
    | [] => break
  let (some jobF, some outF) := (job, out)
    | IO.eprintln "usage: lake exe paclib generalize --job FILE --out FILE [--heartbeats N]"; return 1
  let j ← IO.ofExcept (Json.parse (← IO.FS.readFile jobF))
  let imports ← IO.ofExcept (j.getObjValAs? (Array String) "imports")
  let fams ← IO.ofExcept ((← IO.ofExcept (j.getObjValAs? (Array Json) "families")).mapM Generalize.Family.ofJson)
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let env ← importModules (imports.map fun m => { module := m.toName }) {} (loadExts := true)
  let h ← IO.FS.Handle.mk outF .write
  for fam in fams do
    let t0 ← IO.monoMsNow
    let rs ← try
        let (rs, _) ← runTermIn env .anonymous [] (Generalize.generalizeAll fam hb)
        pure rs
      catch ex => pure #[{ id := fam.id, ok := false, reason := s!"crash: {ex}", stage := "crash" }]
    let secs := Float.ofNat ((← IO.monoMsNow) - t0) / 1000
    for r in rs do
      let j := r.toJson.setObjVal! "seconds" (Lean.toJson secs)
      h.putStrLn j.compress
      IO.println s!"family {fam.id}/{r.sub}: {if r.ok then "ok" else r.stage ++ ": " ++ (r.reason.take 120).toString}"
    h.flush
  return 0

/-- E1 Stage A: the have-factoring census of one module (`Paclib/Tactic/Census.lean`). -/
unsafe def censusMain (args : List String) : IO UInt32 := do
  let mut out : Option System.FilePath := none
  let mut cfg : Census.Cfg := {}
  let mut opts : Options := {}
  let mut mods : Array Name := #[]
  let mut rest := args
  while !rest.isEmpty do
    match rest with
    | "--out" :: f :: tl => out := some f; rest := tl
    | "--heartbeats" :: n :: tl => cfg := { cfg with heartbeats := n.toNat?.getD 400000 }; rest := tl
    | "--max-prove" :: n :: tl => cfg := { cfg with maxProve := n.toNat?.getD 150 }; rest := tl
    | "--no-closure" :: tl => cfg := { cfg with closure := false }; rest := tl
    | "--calls" :: tl => cfg := { cfg with calls := true }; rest := tl
    | o :: tl =>
      if o.startsWith "-D" then opts := parseOpt opts o else mods := mods.push (modName o)
      rest := tl
    | [] => break
  let (some outF, some mod) := (out, mods[0]?)
    | IO.eprintln "usage: lake exe paclib census --out FILE [--heartbeats K] [--max-prove N] [--no-closure] [-Dopt=v] MODULE"; return 1
  let some path ← findSource mod | IO.eprintln s!"cannot find the source of {mod}"; return 1
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let j ← Census.run path mod opts cfg
  IO.FS.writeFile outF j.pretty
  IO.println s!"{mod}: done"
  return 0

/-- E1 Stage B, piece 2: one-call plans for the blocks of one module (`Paclib/Tactic/Collapse.lean`). -/
unsafe def cutsMain (args : List String) : IO UInt32 := do
  let mut out : Option System.FilePath := none
  let mut cfg : Collapse.Cfg := {}
  let mut opts : Options := {}
  let mut mods : Array Name := #[]
  let mut rest := args
  while !rest.isEmpty do
    match rest with
    | "--out" :: f :: tl => out := some f; rest := tl
    | "--heartbeats" :: n :: tl => cfg := { cfg with heartbeats := n.toNat?.getD 200000 }; rest := tl
    | "--skip" :: f :: tl =>
      let j ← IO.ofExcept (Json.parse (← IO.FS.readFile f))
      let arr ← IO.ofExcept (j.getArr?)
      cfg := { cfg with skip := arr.foldl (fun s x => match x.getStr? with | .ok t => s.insert t | _ => s) {} }
      rest := tl
    | o :: tl =>
      if o.startsWith "-D" then opts := parseOpt opts o else mods := mods.push (modName o)
      rest := tl
    | [] => break
  let (some outF, some mod) := (out, mods[0]?)
    | IO.eprintln "usage: lake exe paclib cuts --out FILE [--heartbeats K] [-Dopt=v] MODULE"; return 1
  let some path ← findSource mod | IO.eprintln s!"cannot find the source of {mod}"; return 1
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let j ← Collapse.run path mod opts cfg
  IO.FS.writeFile outF j.pretty
  IO.println s!"{mod}: done"
  return 0

/-- E1: the H-formalizer metaprogram (`Paclib/Tactic/HForm.lean`). -/
unsafe def hformMain (args : List String) : IO UInt32 := do
  let mut out : Option System.FilePath := none
  let mut opts : Options := {}
  let mut only : Std.HashSet String := {}
  let mut hb := 200000
  let mut mods : Array Name := #[]
  let mut rest := args
  while !rest.isEmpty do
    match rest with
    | "--out" :: f :: tl => out := some f; rest := tl
    | "--heartbeats" :: n :: tl => hb := n.toNat?.getD 200000; rest := tl
    | "--only" :: f :: tl =>
      for l in (← IO.FS.readFile f).splitOn "\n" do
        if Paclib.Census.trimS l != "" then only := only.insert (Paclib.Census.trimS l)
      rest := tl
    | o :: tl =>
      if o.startsWith "-D" then opts := parseOpt opts o else mods := mods.push (modName o)
      rest := tl
    | [] => break
  let (some outF, some mod) := (out, mods[0]?)
    | IO.eprintln "usage: lake exe paclib hform --out FILE [--only NAMES] [--heartbeats K] MODULE"; return 1
  let some path ← findSource mod | IO.eprintln s!"cannot find the source of {mod}"; return 1
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let j ← HForm.run path mod opts only hb
  IO.FS.writeFile outF j.pretty
  IO.println s!"{mod}: done"
  return 0

/-- Name the steps of proofs in H-form with the naming tool (`Paclib/Tactic/StepNames.lean`). -/
unsafe def stepsMain (args : List String) : IO UInt32 := do
  let mut out : Option System.FilePath := none
  let mut opts : Options := {}
  let mut only : Std.HashSet String := {}
  let mut all := false
  let mut mods : Array Name := #[]
  let mut rest := args
  while !rest.isEmpty do
    match rest with
    | "--out" :: f :: tl => out := some f; rest := tl
    | "--all" :: tl => all := true; rest := tl
    | "--only" :: f :: tl =>
      for l in (← IO.FS.readFile f).splitOn "\n" do
        if Paclib.Census.trimS l != "" then only := only.insert (Paclib.Census.trimS l)
      rest := tl
    | o :: tl =>
      if o.startsWith "-D" then opts := parseOpt opts o else mods := mods.push (modName o)
      rest := tl
    | [] => break
  let (some outF, some mod) := (out, mods[0]?)
    | IO.eprintln "usage: lake exe paclib steps --out FILE [--only NAMES] [--all] MODULE"; return 1
  let some path ← findSource mod | IO.eprintln s!"cannot find the source of {mod}"; return 1
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let j ← StepNames.run path mod opts only all
  IO.FS.writeFile outF j.pretty
  IO.println s!"{mod}: done"
  return 0

/-- E1 batches: what the reshaping passes need from one module (`Paclib/Tactic/Shape.lean`). -/
unsafe def shapeMain (args : List String) : IO UInt32 := do
  let mut out : Option System.FilePath := none
  let mut opts : Options := {}
  let mut mods : Array Name := #[]
  let mut rest := args
  while !rest.isEmpty do
    match rest with
    | "--out" :: f :: tl => out := some f; rest := tl
    | o :: tl =>
      if o.startsWith "-D" then opts := parseOpt opts o else mods := mods.push (modName o)
      rest := tl
    | [] => break
  let (some outF, some mod) := (out, mods[0]?)
    | IO.eprintln "usage: lake exe paclib shape --out FILE [-Dopt=v] MODULE"; return 1
  let some path ← findSource mod | IO.eprintln s!"cannot find the source of {mod}"; return 1
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let j ← Shape.run path mod opts
  IO.FS.writeFile outF j.pretty
  IO.println s!"{mod}: done"
  return 0


/-- E1 gold set: anti-unify proof subterms of sibling theorems (`Paclib/Tactic/ProofAU.lean`). -/
unsafe def proofauMain (args : List String) : IO UInt32 := do
  let mut out : Option System.FilePath := none
  let mut opts : Options := {}
  let mut mod : Option Name := none
  let mut decls : Array Name := #[]
  let mut minSize := 40
  let mut maxSize := 4000
  let mut maxPairs := 3000
  let mut top := false
  let mut rest := args
  while !rest.isEmpty do
    match rest with
    | "--out" :: f :: tl => out := some f; rest := tl
    | "--min" :: n :: tl => minSize := n.toNat!; rest := tl
    | "--max" :: n :: tl => maxSize := n.toNat!; rest := tl
    | "--pairs" :: n :: tl => maxPairs := n.toNat!; rest := tl
    | "--top" :: tl => top := true; rest := tl
    | o :: tl =>
      if o.startsWith "-D" then opts := parseOpt opts o
      else if mod.isNone then mod := some (modName o) else decls := decls.push o.toName
      rest := tl
    | [] => break
  let (some outF, some m) := (out, mod)
    | IO.eprintln "usage: lake exe paclib proofau --out FILE [-Dopt=v] MODULE DECL..."; return 1
  let some path ← findSource m | IO.eprintln s!"cannot find the source of {m}"; return 1
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let j ← ProofAU.run path m opts decls minSize maxSize maxPairs top
  IO.FS.writeFile outF j.pretty
  IO.println s!"{m}: done"
  return 0

/-- A1: the antiunifier, piece 1 (`Paclib/Tactic/AU/`). -/
unsafe def auMain (args : List String) : IO UInt32 := do
  let mut out : Option System.FilePath := none
  let mut opts : Options := {}
  let mut mod : Option Name := none
  let mut decls : Array Name := #[]
  let mut cfg : AU.CollectCfg := {}
  let mut maxPairs := 2000
  let mut seconds := 900
  let mut rest := args
  while !rest.isEmpty do
    match rest with
    | "--out" :: f :: tl => out := some f; rest := tl
    | "--seconds" :: n :: tl => seconds := n.toNat!; rest := tl
    | "--min" :: n :: tl => cfg := { cfg with minSub := n.toNat! }; rest := tl
    | "--max" :: n :: tl => cfg := { cfg with maxSub := n.toNat! }; rest := tl
    | "--pairs" :: n :: tl => maxPairs := n.toNat!; rest := tl
    | o :: tl =>
      if o.startsWith "-D" then opts := parseOpt opts o
      else if mod.isNone then mod := some (modName o) else decls := decls.push o.toName
      rest := tl
    | [] => break
  let (some outF, some m) := (out, mod)
    | IO.eprintln "usage: lake exe paclib au --out FILE [--pairs N] [--seconds N] [--min N] [--max N] [-Dopt=v] MODULE DECL..."; return 1
  let some path ← findSource m | IO.eprintln s!"cannot find the source of {m}"; return 1
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let j ← AU.run path m opts decls cfg maxPairs seconds
  IO.FS.writeFile outF j.pretty
  IO.println s!"{m}: done"
  return 0

unsafe def auCrossMain (args : List String) : IO UInt32 := do
  let mut out : Option System.FilePath := none
  let mut exp : Option System.FilePath := none
  let mut units : Array System.FilePath := #[]
  let mut batch : Array Name := #[]
  let mut mod : Option Name := none
  let mut opts : Options := {}
  let mut cfg : AU.CollectCfg := {}
  let mut maxPairs := 2000
  let mut seconds := 600
  let mut rest := args
  while !rest.isEmpty do
    match rest with
    | "--out" :: f :: tl => out := some f; rest := tl
    | "--export" :: f :: tl => exp := some f; rest := tl
    | "--units" :: f :: tl => units := units.push f; rest := tl
    | "--batch" :: f :: tl => batch := batch ++ (f.splitOn ",").toArray.map modName; rest := tl
    | "--seconds" :: n :: tl => seconds := n.toNat!; rest := tl
    | "--pairs" :: n :: tl => maxPairs := n.toNat!; rest := tl
    | "--max" :: n :: tl => cfg := { cfg with maxSub := n.toNat! }; rest := tl
    | o :: tl =>
      if o.startsWith "-D" then opts := parseOpt opts o else mod := some (modName o)
      rest := tl
    | [] => break
  let (some outF, some expF, some m) := (out, exp, mod)
    | IO.eprintln "usage: lake exe paclib au-cross --out FILE --export FILE [--units FILE]... --batch M1,M2,... [--pairs N] [--seconds N] [-Dopt=v] MODULE"; return 1
  let some path ← findSource m | IO.eprintln s!"cannot find the source of {m}"; return 1
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let mut earlier := #[]
  for f in units do
    match Json.parse (← IO.FS.readFile f) with
    | .ok j => earlier := earlier.push j
    | .error e => IO.eprintln s!"{f}: {e}"; return 1
  let bs : Std.HashSet Name := (batch.push m).foldl (·.insert ·) {}
  let j ← AU.crossFile bs m path opts cfg maxPairs seconds earlier expF
  IO.FS.writeFile outF j.pretty
  IO.println s!"{m}: done"
  return 0

/-- A2: the goals before runs of tactics, stated on their own (`Paclib.AU.Runs`).
`REQS` is a JSON array of `{"id", "start"}` (byte positions in the module's source). -/
unsafe def runsMain (args : List String) : IO UInt32 := do
  let mut opts : Options := {}
  let mut pos : Array String := #[]
  for a in args do
    if a.startsWith "-D" then opts := parseOpt opts a else pos := pos.push a
  let #[m, reqF, outF] := pos
    | IO.eprintln "usage: lake exe paclib runs [-Dopt=v] MODULE REQS.json OUT.json"; return 1
  let m := modName m
  let some path ← findSource m | IO.eprintln s!"cannot find the source of {m}"; return 1
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let j ← IO.ofExcept (Json.parse (← IO.FS.readFile reqF))
  let reqs := (j.getArr?.toOption.getD #[]).filterMap fun r =>
    match r.getObjValAs? String "id", r.getObjValAs? Nat "start" with
    | .ok i, .ok s => some (i, s)
    | _, _ => none
  let out ← AU.runGoals path m (AU.auOpts opts) reqs
  IO.FS.writeFile outF out.pretty
  IO.println s!"{m}: {reqs.size} runs"
  return 0

/-- A3: the groups of statements that are the same up to renaming variables. -/
unsafe def sameMain (args : List String) : IO UInt32 := do
  let mut out : Option System.FilePath := none
  let mut opts : Options := {}
  let mut mod : Option Name := none
  let mut all := false
  let mut rest := args
  while !rest.isEmpty do
    match rest with
    | "--out" :: f :: tl => out := some f; rest := tl
    | "--all" :: tl => all := true; rest := tl
    | o :: tl =>
      if o.startsWith "-D" then opts := parseOpt opts o else if mod.isNone then mod := some (modName o)
      rest := tl
    | [] => break
  let (some outF, some m) := (out, mod)
    | IO.eprintln "usage: lake exe paclib same --out FILE [--all] [-Dopt=v] MODULE"; return 1
  let some path ← findSource m | IO.eprintln s!"cannot find the source of {m}"; return 1
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let j ← AU.runSame path m opts all
  IO.FS.writeFile outF j.pretty
  IO.println s!"{m}: done"
  return 0

/-- Try the lemma generalizer on the theorems of built modules (docs/generalize.md). -/
unsafe def genMain (args : List String) : IO UInt32 := do
  let mut out : Option System.FilePath := none
  let mut mods : Array Name := #[]
  let mut roots : Array Name := #[]
  let mut limit := 1000000
  let mut heartbeats := 200000
  let mut rest := args
  while !rest.isEmpty do
    match rest with
    | "--out" :: f :: tl => out := some f; rest := tl
    | "--root" :: m :: tl => roots := roots.push (modName m); rest := tl
    | "--limit" :: k :: tl => limit := k.toNat?.getD limit; rest := tl
    | "--heartbeats" :: k :: tl => heartbeats := k.toNat?.getD heartbeats; rest := tl
    | m :: tl => mods := mods.push (modName m); rest := tl
    | [] => break
  let some outF := out
    | IO.eprintln "usage: lake exe paclib gen --out FILE [--root MODULE]... [--limit N] [--heartbeats K] MODULE..."; return 1
  initSearchPath (← findSysroot)
  enableInitializersExecution
  Gen.runBatch (roots ++ mods) mods outF limit heartbeats
  return 0

/-- Look for lemmas that cover several statements of built modules, or of one source file (docs/join.md). -/
unsafe def joinMain (args : List String) : IO UInt32 := do
  let mut out : Option System.FilePath := none
  let mut mods : Array Name := #[]
  let mut roots : Array Name := #[]
  let mut source := false
  let mut file : Option System.FilePath := none
  let mut opts : Options := {}
  let mut cfg : Gen.JoinConfig := {}
  let mut rest := args
  while !rest.isEmpty do
    match rest with
    | "--out" :: f :: tl => out := some f; rest := tl
    | "--root" :: m :: tl => roots := roots.push (modName m); rest := tl
    | "--source" :: tl => source := true; rest := tl
    | "--file" :: f :: tl => source := true; file := some f; rest := tl
    | "--no-steps" :: tl => cfg := { cfg with steps := false }; rest := tl
    | "--within" :: tl => cfg := { cfg with within := true }; rest := tl
    | "--standard" :: tl => cfg := { cfg with standard := true }; rest := tl
    | "--unfold" :: k :: tl => cfg := { cfg with unfold := k.toNat?.getD 3 }; rest := tl
    | "--shard" :: i :: n :: tl => cfg := { cfg with shard := (i.toNat?.getD 0, max 1 (n.toNat?.getD 1)) }; rest := tl
    | "--differ" :: k :: tl => cfg := { cfg with maxDiffer := k.toNat?.getD cfg.maxDiffer }; rest := tl
    | "--seconds" :: k :: tl => cfg := { cfg with seconds := k.toNat?.getD cfg.seconds }; rest := tl
    | "--heartbeats" :: k :: tl => cfg := { cfg with heartbeats := k.toNat?.getD cfg.heartbeats }; rest := tl
    | "--twins" :: f :: tl =>
      for l in ← IO.FS.lines f do
        if let [a, b] := l.splitOn " " then cfg := { cfg with twins := cfg.twins.insert (modName a) (modName b) }
      rest := tl
    | o :: tl =>
      if o.startsWith "-D" then opts := parseOpt opts o else mods := mods.push (modName o)
      rest := tl
    | [] => break
  let some outF := out
    | IO.eprintln "usage: lake exe paclib join --out FILE [--root MODULE]... [--twins FILE] [--no-steps] [--within] [--standard] [--unfold K] [--shard I N] [--differ N] [--seconds N] [--heartbeats K] MODULE...\n       lake exe paclib join --out FILE (--source | --file PATH) [-Dopt=v]... MODULE"; return 1
  if source then
    let some path ← (match file with | some f => pure (some f) | none => findSource mods[0]!) | IO.eprintln s!"cannot find the source of {mods[0]!}"; return 1
    initSearchPath (← findSysroot)
    enableInitializersExecution
    Gen.runJoinSource path mods[0]! outF opts cfg
  else
    initSearchPath (← findSysroot)
    enableInitializersExecution
    Gen.runJoin roots mods outF cfg
  return 0

/-- Write the repeats of one file as lemmas with their uses, for `scripts/au/factor.py` (docs/factor.md). -/
unsafe def factorMain (args : List String) : IO UInt32 := do
  let mut out : Option System.FilePath := none
  let mut file : Option System.FilePath := none
  let mut mod : Option Name := none
  let mut ways := ["same"]
  let mut all := false
  let mut opts : Options := {}
  let mut cfg : Gen.JoinConfig := {}
  let mut rest := args
  while !rest.isEmpty do
    match rest with
    | "--out" :: f :: tl => out := some f; rest := tl
    | "--file" :: f :: tl => file := some f; rest := tl
    | "--ways" :: w :: tl => ways := w.splitOn ","; rest := tl
    | "--all" :: tl => all := true; rest := tl
    | "--seconds" :: k :: tl => cfg := { cfg with seconds := k.toNat?.getD cfg.seconds }; rest := tl
    | o :: tl =>
      if o.startsWith "-D" then opts := parseOpt opts o else mod := some (modName o)
      rest := tl
    | [] => break
  let (some outF, some m) := (out, mod)
    | IO.eprintln "usage: lake exe paclib factor --out FILE --ways same,near,inside [--all] [--file PATH] [--seconds N] [-Dopt=v]... MODULE"; return 1
  let some path ← (match file with | some f => pure (some f) | none => findSource m) | IO.eprintln s!"cannot find the source of {m}"; return 1
  initSearchPath (← findSysroot)
  enableInitializersExecution
  Factor.run path m ways all outF opts cfg
  return 0

/-- Look for parts that repeat inside the proofs of built modules (docs/repeats.md). -/
unsafe def repeatsMain (args : List String) : IO UInt32 := do
  let mut out : Option System.FilePath := none
  let mut mods : Array Name := #[]
  let mut roots : Array Name := #[]
  let mut seconds := 600
  let mut rest := args
  while !rest.isEmpty do
    match rest with
    | "--out" :: f :: tl => out := some f; rest := tl
    | "--root" :: m :: tl => roots := roots.push (modName m); rest := tl
    | "--seconds" :: k :: tl => seconds := k.toNat?.getD seconds; rest := tl
    | m :: tl => mods := mods.push (modName m); rest := tl
    | [] => break
  let some outF := out
    | IO.eprintln "usage: lake exe paclib repeats --out FILE [--root MODULE]... [--seconds N] MODULE..."; return 1
  initSearchPath (← findSysroot)
  enableInitializersExecution
  Repeats.runRepeats roots mods outF seconds
  return 0

/-- Search a built library for definitions that are cases of one (docs/generalize.md). -/
unsafe def commonMain (args : List String) : IO UInt32 := do
  let mut out : Option System.FilePath := none
  let mut prefixes : Array Name := #[]
  let mut roots : Array Name := #[]
  let mut twins : Std.HashMap Name Name := {}
  let mut jobs := 4
  let mut maxShape := 40
  let mut rest := args
  while !rest.isEmpty do
    match rest with
    | "--out" :: f :: tl => out := some f; rest := tl
    | "--root" :: m :: tl => roots := roots.push (modName m); rest := tl
    | "--jobs" :: k :: tl => jobs := k.toNat?.getD jobs; rest := tl
    | "--max-shape" :: k :: tl => maxShape := k.toNat?.getD maxShape; rest := tl
    | "--twins" :: f :: tl =>
      for l in ← IO.FS.lines f do
        if let [a, b] := l.splitOn " " then twins := twins.insert (modName a) (modName b)
      rest := tl
    | m :: tl => prefixes := prefixes.push (modName m); rest := tl
    | [] => break
  let some outF := out
    | IO.eprintln "usage: lake exe paclib common --out FILE [--twins FILE] [--jobs J] [--max-shape N] --root MODULE... MODULE_PREFIX..."; return 1
  initSearchPath (← findSysroot)
  enableInitializersExecution
  Gen.runCommon roots prefixes outF twins jobs maxShape
  return 0

/-- The hypotheses of theorems and proof steps, for `scripts/bundles/run.py` (`Paclib.Bundles`). -/
unsafe def bundlesMain (args : List String) : IO UInt32 := do
  let mut out : Option System.FilePath := none
  let mut prefixes : Array Name := #[]
  let mut roots : Array Name := #[]
  let mut skip : Std.HashSet Name := {}
  let mut steps := false
  let mut jobs := 4
  let mut rest := args
  while !rest.isEmpty do
    match rest with
    | "--out" :: f :: tl => out := some f; rest := tl
    | "--root" :: m :: tl => roots := roots.push (modName m); rest := tl
    | "--steps" :: tl => steps := true; rest := tl
    | "--jobs" :: k :: tl => jobs := k.toNat?.getD jobs; rest := tl
    | "--twins" :: f :: tl =>
      for l in ← IO.FS.lines f do
        if let [_, b] := l.splitOn " " then skip := skip.insert (modName b)
      rest := tl
    | m :: tl => prefixes := prefixes.push (modName m); rest := tl
    | [] => break
  let some outF := out
    | IO.eprintln "usage: lake exe paclib bundles --out FILE [--steps] [--twins FILE] [--jobs J] --root MODULE... MODULE_PREFIX..."; return 1
  initSearchPath (← findSysroot)
  enableInitializersExecution
  Bundles.runBundles roots prefixes outF steps skip jobs
  return 0

/-- Bundles as families of any size, for `scripts/bundles/run.py` (`Paclib.Families`). -/
unsafe def familiesMain (args : List String) : IO UInt32 := do
  let mut inp : Option System.FilePath := none
  let mut out : Option System.FilePath := none
  let mut roots : Array Name := #[]
  let mut jobs := 4
  let mut rest := args
  while !rest.isEmpty do
    match rest with
    | "--in" :: f :: tl => inp := some f; rest := tl
    | "--out" :: f :: tl => out := some f; rest := tl
    | "--jobs" :: k :: tl => jobs := k.toNat?.getD jobs; rest := tl
    | "--root" :: m :: tl | m :: tl => roots := roots.push (modName m); rest := tl
    | [] => break
  let (some inF, some outF) := (inp, out)
    | IO.eprintln "usage: lake exe paclib families --in FILE --out FILE [--jobs J] [--root MODULE...]"; return 1
  initSearchPath (← findSysroot)
  enableInitializersExecution
  Families.runFamilies roots inF outF jobs
  return 0

/-- The shapes of the proofs of one file, for `scripts/patterns/run.py` (`Paclib.Patterns`). -/
unsafe def patternsMain (args : List String) : IO UInt32 := do
  let mut out : Option System.FilePath := none
  let mut opts : Options := {}
  let mut mods : Array Name := #[]
  let mut rest := args
  while !rest.isEmpty do
    match rest with
    | "--out" :: f :: tl => out := some f; rest := tl
    | o :: tl =>
      if o.startsWith "-D" then opts := parseOpt opts o else mods := mods.push (modName o)
      rest := tl
    | [] => break
  let (some outF, some mod) := (out, mods[0]?)
    | IO.eprintln "usage: lake exe paclib patterns --out FILE MODULE"; return 1
  let some path ← findSource mod | IO.eprintln s!"cannot find the source of {mod}"; return 1
  initSearchPath (← findSysroot)
  enableInitializersExecution
  Patterns.run path mod opts outF
  return 0

/-- A5: theorem statements read from a build (`Paclib.AU.runStmts`). -/
unsafe def stmtsMain (args : List String) : IO UInt32 := do
  let mut out : Option System.FilePath := none
  let mut prefixes : Array Name := #[]
  let mut roots : Array Name := #[]
  let mut print : Option System.FilePath := none
  let mut rest := args
  while !rest.isEmpty do
    match rest with
    | "--out" :: f :: tl => out := some f; rest := tl
    | "--prefix" :: p :: tl => prefixes := prefixes.push (modName p); rest := tl
    | "--print" :: f :: tl => print := some f; rest := tl
    | m :: tl => roots := roots.push (modName m); rest := tl
    | [] => break
  let some outD := out
    | IO.eprintln "usage: lake exe paclib stmts --out DIR [--print KEYS] --prefix MODULE_PREFIX... ROOT_MODULE..."; return 1
  initSearchPath (← findSysroot)
  enableInitializersExecution
  AU.runStmts roots prefixes outD print
  return 0

/-- The declarations of built modules, for the review of a pull request (`Paclib.Review`). -/
unsafe def declsMain (args : List String) : IO UInt32 := do
  let "--out" :: out :: mods := args | IO.eprintln "usage: lake exe paclib decls --out FILE MODULE..."; return 1
  initSearchPath (← findSysroot)
  enableInitializersExecution
  Review.runDecls (mods.map modName).toArray out
  return 0

/-- Which declarations of the library use which, for `scripts/graph/run.py` (`Paclib.Graph`). -/
unsafe def graphMain (args : List String) : IO UInt32 := do
  let "--out" :: out :: mods := args | IO.eprintln "usage: lake exe paclib graph --out FILE MODULE..."; return 1
  initSearchPath (← findSysroot)
  enableInitializersExecution
  Graph.runGraph (mods.map modName).toArray out
  return 0

/-- Statements and proofs in English, for `scripts/english/run.py` (`Paclib.English`). -/
unsafe def englishMain (args : List String) : IO UInt32 := do
  if let "--phrases" :: phrases :: "--check" :: mods := args then
    let ps ← IO.ofExcept ((English.Phrases.parse (← IO.FS.readFile phrases)).mapError IO.userError)
    initSearchPath (← findSysroot)
    enableInitializersExecution
    let bad ← English.checkPhrases ps (mods.map modName).toArray
    for b in bad do IO.println b
    return if bad.isEmpty then 0 else 1
  let "--phrases" :: phrases :: "--out" :: out :: mods := args
    | IO.eprintln "usage: lake exe paclib english --phrases FILE --out FILE MODULE...\n       lake exe paclib english --phrases FILE --out FILE --proofs MODULE [-Dopt=v ...]\n       lake exe paclib english --phrases FILE --check MODULE..."; return 1
  let ps ← IO.ofExcept ((English.Phrases.parse (← IO.FS.readFile phrases)).mapError IO.userError)
  initSearchPath (← findSysroot)
  enableInitializersExecution
  if let "--proofs" :: m :: opts := mods then
    let mod := modName m
    let some path ← findSource mod | IO.eprintln s!"cannot find the source of {mod}"; return 1
    English.runProofs ps path mod (opts.foldl parseOpt {}) out
  else English.runStatements ps (mods.map modName).toArray out
  return 0

/-- Which theorems follow from one theorem of Mathlib, or of the library (`Paclib.Review`). -/
unsafe def reviewMain (args : List String) : IO UInt32 := do
  let mut out : Option System.FilePath := none
  let mut todo : Array (String × Name) := #[]
  let mut news : Std.HashSet Name := {}
  let mut mods : Array Name := #[]
  let mut heartbeats := 1000000
  let mut rest := args
  while !rest.isEmpty do
    match rest with
    | "--out" :: f :: tl => out := some f; rest := tl
    | "--todo" :: f :: tl =>
      for l in ← IO.FS.lines f do
        if let [scope, n] := l.splitOn " " then todo := todo.push (scope, n.toName)
      rest := tl
    | "--new" :: f :: tl =>
      for l in ← IO.FS.lines f do news := news.insert l.toName
      rest := tl
    | "--heartbeats" :: k :: tl => heartbeats := k.toNat?.getD heartbeats; rest := tl
    | m :: tl => mods := mods.push (modName m); rest := tl
    | [] => break
  let some outF := out
    | IO.eprintln "usage: lake exe paclib review --out FILE --todo FILE [--new FILE] [--heartbeats K] MODULE..."; return 1
  initSearchPath (← findSysroot)
  enableInitializersExecution
  Review.runSearch (#[`Mathlib] ++ mods) mods todo news outF heartbeats
  return 0

unsafe def main (args : List String) : IO UInt32 := do
  match args with
  | "extract" :: rest => extractMain rest
  | "compress" :: rest => compressMain rest
  | "tactics" :: rest => tacticsMain rest
  | "generalize" :: rest => generalizeMain rest
  | "census" :: rest => censusMain rest
  | "cuts" :: rest => cutsMain rest
  | "shape" :: rest => shapeMain rest
  | "hform" :: rest => hformMain rest
  | "steps" :: rest => stepsMain rest
  | "proofau" :: rest => proofauMain rest
  | "au" :: rest => auMain rest
  | "same" :: rest => sameMain rest
  | "gen" :: rest => genMain rest
  | "join" :: rest => joinMain rest
  | "repeats" :: rest => repeatsMain rest
  | "factor" :: rest => factorMain rest
  | "common" :: rest => commonMain rest
  | "bundles" :: rest => bundlesMain rest
  | "families" :: rest => familiesMain rest
  | "patterns" :: rest => patternsMain rest
  | "stmts" :: rest => stmtsMain rest
  | "decls" :: rest => declsMain rest
  | "graph" :: rest => graphMain rest
  | "english" :: rest => englishMain rest
  | "review" :: rest => reviewMain rest
  | "au-cross" :: rest => auCrossMain rest
  | "runs" :: rest => runsMain rest
  | "name-eval" :: rest => nameEvalMain rest
  | _ => IO.eprintln usage; IO.eprintln ""; IO.eprintln compressUsage; return 1
