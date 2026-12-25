import Paclib.Tactic.AU.Copy

/-!
# A1, the antiunifier: the run over a file

Elaborates the file, collects its units, pairs them, and tries the routes on each pair in order:
term, closure (piece 2), and for sibling theorems the first instance's own proof (route (c),
`Paclib.AU.Copy`, piece 3).
-/

namespace Paclib.AU

open Lean Meta Elab ProofAU

def pairKindRank (a b : AUnit) : Nat :=
  match a.kind, b.kind with
  | "theorem", "theorem" => 0
  | "step", "step" => 0
  | "core", "core" => 0
  | "chain", "chain" => 0
  | "step", "sub" | "sub", "step" => 1
  | _, _ => 2

/-- The tactic calls of a route (c) proof: its top-level lines, less the opening `intro` and the
`have a := b` aliases (A2's filter: a merge is worth a lemma when its proof takes two or more
calls, whatever lemmas they name). -/
def bodyCalls (body : String) : Nat := Id.run do
  let ls := (body.splitOn "\n").filter (·.trimAscii.toString != "")
  let ind (l : String) := (l.toList.takeWhile (· == ' ')).length
  let some m := (ls.map ind).min? | return 0
  let top := ls.filter fun l => ind l == m
  let isAlias (s : String) := s.startsWith "have " && !(s.splitOn ":=")[1]!.trimAscii.toString.contains ' '
  return (top.filter fun l =>
    let s := l.trimAscii.toString
    !(s.startsWith "intro " || s == "intro" || (s.splitOn ":=").length == 2 && isAlias s)).length

/-- The routes for one pair, in order: term, closure, and route (c) (sibling theorems, or steps
when `stepCopy`). `sc` is the scope the lemma is printed in (term and closure routes), `sc1` and
`sc2` the instances' scopes (route (c)). Also says whether a step pair was replayed. -/
def tryRoutes (c1 c2 : AUnit) (lctx : LocalContext) (sc sc1 sc2 : DeclScope)
    (d1? d2? : Option DeclSrc) (stepCopy : Bool) : MetaM (Option Cand × Bool) := do
  let mut copied := false
  let lim {α} (x : MetaM (Option α)) : MetaM (Option α) :=
    withTheReader Core.Context (fun c => { c with maxHeartbeats := 200000 * 1000 }) (withCurrHeartbeats do
      let saved ← saveState
      tryCatchRuntimeEx x (fun e => do
        trace s!"failed: {tk (← e.toMessageData.toString) 300}"
        saved.restore; pure none))
  -- route (c) replays whole proofs: each tactic has its own budget, and the replay a larger one
  let limCopy {α} (x : MetaM (Option α)) : MetaM (Option α) :=
    withTheReader Core.Context (fun c => { c with maxHeartbeats := 5000000 * 1000 }) (withCurrHeartbeats do
      let saved ← saveState
      tryCatchRuntimeEx x (fun e => do
        trace s!"failed: {tk (← e.toMessageData.toString) 300}"
        saved.restore; pure none))
  let viaFinish (g : Option Gen) : MetaM (Option Cand) := do
    match g with
    | some g => lim (finish g c1 c2 lctx sc)
    | none => pure none
  let mut r ← if c1.kind == "core" || c2.kind == "core" then pure none
    else viaFinish (← lim (termPair c1 c2))
  if r.all (·.proof == "") then
    if let some c ← viaFinish (← lim (closurePair c1 c2)) then
      if r.isNone || c.proof != "" then r := some c
  -- route (c): sibling theorems, by the first one's own proof
  -- (the replay of a very large proof can exhaust memory: those are left out)
  -- (A2, with few pairs per file, allows larger ones: `PACLIB_AU_COPY_MAX`)
  let copyMax := ((← IO.getEnv "PACLIB_AU_COPY_MAX").bind (·.toNat?)).getD 30000
  let copySized := c1.size ≤ copyMax && c2.size ≤ copyMax
  if c1.kind == "theorem" && c2.kind == "theorem" && r.all (·.proof == "") && copySized then
    if let (some d1, some d2) := (d1?, d2?) then
      if let some g ← lim (closurePair c1 c2) then
        if let some o ← limCopy (copyRoute g c1 c2 d1 d2 sc1 sc2) then
          let disp ← ppClosed o.stmt
          r := some { u1 := c1.id, u2 := c2.id, route := "copy", statement := tk disp 3000,
                      proof := "(copy)", lemmas := o.lemmas, holes := g.holes,
                      premises := o.facts + o.premises, roundTrip := true, shallow := o.shallow,
                      nontrivial := o.lemmas.size ≥ 2 || bodyCalls o.body ≥ 2, values := #[], name := o.name,
                      source := some o.source, apps := o.apps, body := o.body,
                      lifted := o.premises }
  -- route (c) for steps: the first one's own proof
  if c1.kind == "step" && c2.kind == "step" && r.all (·.proof == "") && stepCopy && copySized then
    if let some d1 := d1? then
      if let some g ← lim (closurePair c1 c2) then
        copied := true
        if let some o ← limCopy (copyStep g c1 c2 d1 lctx sc1 sc2) then
          let disp ← ppClosed o.stmt
          r := some { u1 := c1.id, u2 := c2.id, route := "copy", statement := tk disp 3000,
                      proof := "(copy)", lemmas := o.lemmas, holes := g.holes,
                      premises := (g.kinds.filter (· == "prem")).size + o.facts + o.premises,
                      roundTrip := true, shallow := o.shallow,
                      nontrivial := o.lemmas.size ≥ 2 || bodyCalls o.body ≥ 2, values := #[], name := o.name,
                      source := some o.source, apps := o.apps, body := o.body,
                      lifted := o.premises }
  return (r, copied)

/-- A2: the flagged groups of the file (`scripts/au/groups.py`), read from the file named by
`PACLIB_AU_GROUPS`. For each group, the theorems that are its members (a family) and its sites
(a sequence: the main-chain step each occurrence sits in, `(theorem, step, occurrence)`). -/
structure Groups where
  members : Array (Array String) := #[]
  sites : Array (Array (String × String × Nat)) := #[]

def readGroups : IO (Option Groups) := do
  let some p ← IO.getEnv "PACLIB_AU_GROUPS" | return none
  let j ← IO.ofExcept (Json.parse (← IO.FS.readFile p))
  let gs ← IO.ofExcept (j.getObjValAs? (Array Json) "groups")
  let mut out : Groups := {}
  for g in gs do
    let ms := (g.getObjValAs? (Array String) "members").toOption.getD #[]
    let ss := (g.getObjValAs? (Array (Array Json)) "sites").toOption.getD #[]
    let ss := ss.filterMap fun s =>
      match s[0]?.bind (·.getStr?.toOption), s[1]?.bind (·.getStr?.toOption), s[2]?.bind (·.getNat?.toOption) with
      | some d, some n, some k => some (d, n, k)
      | _, _, _ => none
    out := { members := out.members.push ms, sites := out.sites.push ss }
  return some out

/-- A declaration named in a group: by its full name, or by the name the extraction records
(which may leave out the namespace). -/
def declIs (d : Name) (s : String) : Bool :=
  d.toString == s || d.toString.endsWith ("." ++ s)

/-- The groups a unit belongs to: a theorem unit to the families it is a member of and to the
sequences with a site in its final lines; any other unit to the sequences with a site at the
main-chain step it sits in. -/
def unitGroups (gs : Groups) (u : AUnit) : Array Nat := Id.run do
  let mut out := #[]
  for i in [0:gs.members.size] do
    let inFam := u.kind == "theorem" && gs.members[i]!.any (declIs u.decl ·)
    let inSeq := gs.sites[i]!.any fun (d, n, k) =>
      declIs u.decl d && (if u.kind == "theorem" then n == "" else n == u.step && k == u.stepOcc) &&
        -- a step: the main-chain step itself, not a step nested in it
        (u.kind != "step" || u.name == u.step)
    if inFam || inSeq then out := out.push i
  return out

def runAll (env : Environment) (decls : Array Name) (cfg : CollectCfg) (maxPairs : Nat)
    (scopes : Std.HashMap Name DeclScope) (seconds : Nat := 900)
    (srcs : Std.HashMap Name DeclSrc := {}) : MetaM Json := do
  let t0 ← IO.monoMsNow
  let (units, lctx) ← collect env decls cfg
  withLCtx lctx {} do
    let mut byKey : Std.HashMap String (Array Nat) := {}
    for u in units do
      byKey := byKey.insert (key env u) ((byKey.getD (key env u) #[]).push u.id)
    let mut pairs : Array (Nat × Nat × Nat × Nat) := #[]
    let copyOnly := (← IO.getEnv "PACLIB_AU_COPY_ONLY").isSome
    for (_, ids) in byKey.toList do
      for a in [0:ids.size] do
        for b in [a+1:ids.size] do
          let c1 := units[ids[a]!]!
          let c2 := units[ids[b]!]!
          -- sibling theorems pair with each other only
          if (c1.kind == "theorem") != (c2.kind == "theorem") then continue
          if c1.size * 4 < c2.size || c2.size * 4 < c1.size then continue
          if c1.decl == c2.decl && (c1.e.occurs c2.e || c2.e.occurs c1.e || c1.e == c2.e) then continue
          if c1.kind == "sub" && c2.kind == "sub" && c1.decl == c2.decl then continue
          if copyOnly && !(c1.kind == c2.kind && (c1.kind == "theorem" || c1.kind == "step")) then continue
          pairs := pairs.push (pairKindRank c1 c2, min c1.size c2.size, ids[a]!, ids[b]!)
    -- sibling theorems also pair on a coarser key (the conclusion two levels deep), for route (c)
    let mut thmKey : Std.HashMap String (Array Nat) := {}
    for u in units do
      if u.kind == "theorem" then
        let k := skel env (conclusion u.type) 2
        thmKey := thmKey.insert k ((thmKey.getD k #[]).push u.id)
    for (_, ids) in thmKey.toList do
      for a in [0:ids.size] do
        for b in [a+1:ids.size] do
          let c1 := units[ids[a]!]!
          let c2 := units[ids[b]!]!
          if key env c1 == key env c2 then continue
          if c1.size * 4 < c2.size || c2.size * 4 < c1.size then continue
          pairs := pairs.push (0, min c1.size c2.size, ids[a]!, ids[b]!)
    -- A2: merge only within the flagged groups, when they are given
    -- rank 0 is tried in full, whatever the pair cap (with groups: the sites of repeated
    -- sequences; without: every structured pair)
    if let some gs ← readGroups then
      let ug : Array (Array Nat) := units.map (unitGroups gs)
      pairs := pairs.filter fun (_, _, a, b) => ug[a]!.any (ug[b]!.contains ·)
      -- the group's own sites pair with each other whatever their keys (`right_lim α I.a` and
      -- `right_lim α I.b` differ in a projection, so the keys alone never pair them)
      let mut have_ : Std.HashSet (Nat × Nat) := {}
      for (_, _, a, b) in pairs do have_ := have_.insert (min a b, max a b)
      for i in [0:gs.members.size] do
        let site := units.filter fun u => (u.kind == "theorem" || u.kind == "step") && ug[u.id]!.contains i
        for a in [0:site.size] do
          for b in [a+1:site.size] do
            let c1 := site[a]!
            let c2 := site[b]!
            if c1.kind != c2.kind then continue
            let k := (min c1.id c2.id, max c1.id c2.id)
            if have_.contains k then continue
            have_ := have_.insert k
            pairs := pairs.push (0, min c1.size c2.size, c1.id, c2.id)
      -- a pair in a repeated sequence first (the flagged repeats themselves), then a pair of
      -- family members only: a large family alone has thousands of pairs
      let isSeq (i : Nat) := !gs.sites[i]!.isEmpty
      -- the sites themselves (theorem and step units) before cores, chains and sub-terms
      let isSite (u : AUnit) := u.kind == "theorem" || u.kind == "step"
      pairs := pairs.map fun (rk, sz, a, b) =>
        let seq := if ug[a]!.any (fun i => isSeq i && ug[b]!.contains i) then 0 else 1
        ((if isSite units[a]! && isSite units[b]! then 0 else 2 + 2 * rk) + seq, sz, a, b)
      IO.eprintln s!"[au] groups: {gs.members.size}, {(ug.filter (!·.isEmpty)).size} units in them, {pairs.size} pairs"
      if (← IO.getEnv "PACLIB_AU_TRACE").isSome then
        for i in [0:gs.members.size] do
          let us := units.filter (ug[·.id]!.contains i)
          IO.eprintln s!"[au] group {i}: {us.size} units ({(us.filter (·.kind == "theorem")).size} theorems, {(us.filter (·.kind == "step")).size} steps)"
    pairs := pairs.qsort fun x y => x.1 < y.1 || (x.1 == y.1 && x.2.1 > y.2.1)
    let mut out : Array Cand := #[]
    let mut seen : Std.HashSet String := {}
    let mut tried := 0
    let mut byRoute : Std.HashMap String Nat := {}
    -- every structured pair (rank 0: theorems, steps, cores, chains) first, then sub-terms
    let mut perRank : Std.HashMap Nat Nat := {}
    for (rk, _, _, _) in pairs do perRank := perRank.insert rk (perRank.getD rk 0 + 1)
    let mut stopped := false
    -- step pairs replayed by route (c), at most this many per file
    let mut copies := 0
    let maxCopies := 150
    for (rk, _, ia, ib) in pairs do
      if tried ≥ maxPairs && rk > 0 then break
      -- a time budget: pairs are in order of promise, so the run stops where it is
      if (← IO.monoMsNow) - t0 > seconds * 1000 then stopped := true; break
      if tried % 100 == 0 then
        IO.eprintln s!"[au] {tried} of {pairs.size} pairs, {out.size} candidates, {((← IO.monoMsNow) - t0) / 1000} s"
      tried := tried + 1
      let c1 := units[ia]!
      let c2 := units[ib]!
      if (← IO.getEnv "PACLIB_AU_TRACE").isSome then
        IO.eprintln s!"pair {tried}: {c1.decl} {c1.kind} {c1.name} {c1.size} / {c2.decl} {c2.kind} {c2.name} {c2.size}"
      let saved ← saveState
      let sc := scopes.getD c1.decl (.anonymous, [])
      let sc2 := scopes.getD c2.decl (.anonymous, [])
      -- the instances' `set_option … in` prefixes (A2): the replay needs them, and so does the lemma
      let os := ((srcs[c1.decl]?.map (declOptions ·.stx)).getD #[]) ++
        (((srcs[c2.decl]?.map (declOptions ·.stx)).getD #[]).filter fun (n, _, _) =>
          !((srcs[c1.decl]?.map (declOptions ·.stx)).getD #[]).any (·.1 == n))
      let (r, copied) ← withDeclOptions os <|
        tryRoutes c1 c2 lctx sc sc sc2 srcs[c1.decl]? srcs[c2.decl]? (copies < maxCopies)
      let r := r.map fun c => { c with options := os.map (·.2.2) }
      if copied then copies := copies + 1
      saved.restore
      if let some c := r then
        byRoute := byRoute.insert c.route (byRoute.getD c.route 0 + 1)
        -- the same statement from another pair is another pair of instances (kept for clusters)
        unless seen.contains s!"{c.statement}|{c.u1}|{c.u2}" do
          seen := seen.insert s!"{c.statement}|{c.u1}|{c.u2}"
          out := out.push c
    let unitJ (u : AUnit) : MetaM Json := do
      return Json.mkObj [("decl", toJson u.decl.toString), ("kind", toJson u.kind),
        ("name", toJson u.name), ("size", toJson u.size), ("type", toJson (← ppStr u.type 300)),
        ("step", toJson u.step), ("stepOcc", toJson u.stepOcc),
        ("line", match u.line with | some (i, n) => toJson [i, n] | none => Json.null),
        ("width", toJson u.width), ("ofStep", toJson u.ofStep)]
    let mut cj := #[]
    for c in out do
      cj := cj.push (Json.mkObj [
        ("u1", ← unitJ units[c.u1]!), ("u2", ← unitJ units[c.u2]!), ("route", toJson c.route),
        ("statement", toJson c.statement), ("proof", toJson c.proof),
        ("lemmas", toJson (c.lemmas.map toString)), ("holes", toJson c.holes),
        ("premises", toJson c.premises), ("roundTrip", toJson c.roundTrip),
        ("shallow", toJson c.shallow), ("nontrivial", toJson c.nontrivial),
        ("values", Json.arr (c.values.map fun (a, b) => Json.arr #[toJson a, toJson b])),
        ("name", toJson c.name), ("source", match c.source with | some t => toJson t | none => Json.null),
        ("apps", toJson c.apps), ("body", toJson c.body), ("lifted", toJson c.lifted), ("options", toJson c.options)])
    let count (k : String) := (units.filter (·.kind == k)).size
    return Json.mkObj [
      ("units", Json.mkObj [("theorem", toJson (count "theorem")), ("step", toJson (count "step")),
                            ("sub", toJson (count "sub")), ("core", toJson (count "core")), ("chain", toJson (count "chain"))]),
      ("pairs", toJson pairs.size), ("tried", toJson tried), ("stoppedByTime", toJson stopped),
      ("seconds", toJson (((← IO.monoMsNow) - t0) / 1000)),
      ("pairsByRank", toJson (perRank.toList.map fun (k, v) => (k, v))),
      ("found", toJson (byRoute.toList.map fun (k, v) => (k, v))),
      ("candidates", Json.arr cj)]

/-- A file elaborated, with what the antiunifier needs from it. -/
structure FileRun where
  env : Environment
  /-- the namespace and `open`s each declaration was elaborated under -/
  scopes : Std.HashMap Name DeclScope
  srcs : Std.HashMap Name DeclSrc
  /-- the file's own theorems -/
  thms : Array Name
  /-- the modules the header imports -/
  imports : Array Name

/-- Elaborate the file at `path` as module `module`. -/
def elabFile (path : System.FilePath) (module : Name) (opts : Options) : IO FileRun := do
  let src ← IO.FS.readFile path
  let inputCtx := Parser.mkInputContext src path.toString
  let (header, parserState, messages) ← Parser.parseHeader inputCtx
  let (env, messages) ← processHeader header opts messages inputCtx (trustLevel := 1024)
    (mainModule := module)
  if messages.hasErrors then
    let ms ← messages.toList.mapM (·.toString)
    throw (IO.userError s!"failed to import the header of {path}: {String.intercalate "; " ms}")
  let cmdState := Command.mkState env messages opts
  let mut st : Frontend.State := { commandState := cmdState, parserState, cmdPos := parserState.pos }
  let mut scopes : Std.HashMap Name DeclScope := {}
  let mut known : Std.HashSet Name := {}
  let mut srcs : Std.HashMap Name DeclSrc := {}
  repeat
    let (done, st') ← (Frontend.processCommand { inputCtx }).run st
    st := { st' with commandState := { st'.commandState with messages := {} } }
    let sc := st.commandState.scopes.head!
    for (n, _) in st.commandState.env.constants.map₂.toList do
      unless known.contains n do
        known := known.insert n
        scopes := scopes.insert n (sc.currNamespace, sc.openDecls)
        if let some c := st.commands.back? then
          srcs := srcs.insert n { stx := c, src, fileMap := inputCtx.fileMap }
    if done then break
  let env := st.commandState.env
  let thms := env.constants.map₂.foldl (init := #[]) fun acc n ci =>
    if ci matches .thmInfo _ && !n.isInternal && (declRangeExt.find? env n).isSome then acc.push n else acc
  return { env, scopes, srcs, thms, imports := env.header.imports.map (·.module) }

def auOpts (opts : Options) : Options :=
  opts.set `Elab.async false |>.set `maxHeartbeats (400000 : Nat) |>.set `pp.maxSteps (4000 : Nat)
    |>.set `maxRecDepth (20000 : Nat)

/-- Declaration line ranges, for the rewriter. -/
def declRanges (env : Environment) (decls : Array Name) : Json :=
  Json.mkObj (decls.filterMap fun d => (declRangeExt.find? env d).map fun r =>
    (d.toString, Json.arr #[toJson r.range.pos.line, toJson r.range.endPos.line])).toList

/-- Elaborate the file, then compare the units of the given theorems (all of the file's own
theorems when none are given). -/
def run (path : System.FilePath) (module : Name) (opts : Options) (decls : Array Name)
    (cfg : CollectCfg) (maxPairs : Nat) (seconds : Nat := 900) : IO Json := do
  let opts := auOpts opts
  let fr ← elabFile path module opts
  let env := fr.env
  let decls := if !decls.isEmpty then decls else fr.thms
  let full := decls.map fun d =>
    if env.contains d then d else
      (env.constants.map₂.foldl (init := none) fun acc n _ =>
        if acc.isNone && n.toString.endsWith ("." ++ d.toString) then some n else acc).getD d
  let coreCtx : Core.Context := { fileName := path.toString, fileMap := default, options := opts,
                                  maxHeartbeats := 400000 * 1000, maxRecDepth := 20000 }
  let (j, _) ← ((runAll env full cfg maxPairs fr.scopes seconds fr.srcs).run' {} {}).toIO coreCtx { env }
  return j.setObjVal! "decls" (declRanges env full)

end Paclib.AU
