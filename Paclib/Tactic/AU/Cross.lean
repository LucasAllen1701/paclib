import Paclib.Tactic.AU.Driver
import Paclib.Tactic.AU.Ser

/-!
# A1, the antiunifier: across files (piece 4)

Each file of a cross-file run is elaborated in its own process (`paclib au-cross`, driven by
`scripts/au/cross.py`), in a fixed order. Its theorems and steps whose statements (with the
variables and hypotheses in scope) mention only imported constants are *portable*: constants of
the file itself, or of another file of the run, make a unit local to its file. The process writes
its portable units as JSON (`Paclib.AU.Ser`; a proof that mentions the file's own constants is
replaced by a stand-in with the free variables and lemmas it uses), reads the earlier files'
units, and pairs its own with theirs (same key as in a file, `Paclib.AU.key`; sibling theorems
also on the coarser key). The routes of a file (`tryRoutes`) run in this file's environment,
where the earlier unit's constants also exist. (One process for all files ran out of memory: a
second import of Mathlib in one process is copied into memory again.)

A lemma found this way goes into a new shared module, imported by the files of its instances. So
that no file imports itself, a pair is only tried when none of the constants either statement
mentions comes from a module that imports one of the two files (as `Section_1_3_4` imports
`Section_1_3_1`). The report lists, per candidate, the modules its shared module needs, and the
modules that depend on files of the run; the rewriter (`scripts/au/cross.py`) writes the shared
modules, the imports and the instances.
-/

namespace Paclib.AU

open Lean Meta Elab ProofAU

/-- For each module of the environment (by index), the modules of `batch` it imports, itself
included. -/
def batchDeps (env : Environment) (batch : Std.HashSet Name) : Array (Array Name) := Id.run do
  let names := env.allImportedModuleNames
  let data := env.header.moduleData
  let mut out : Array (Option (Array Name)) := Array.replicate names.size none
  for i in [0:names.size] do
    if out[i]!.isSome then continue
    let mut stack : Array (Nat × Bool) := #[(i, false)]
    while !stack.isEmpty do
      let (j, expanded) := stack.back!
      stack := stack.pop
      if out[j]!.isSome then continue
      let imps : Array Nat := data[j]!.imports.filterMap fun im =>
        (env.getModuleIdx? im.module).map (·.toNat)
      if expanded then
        let mut s : Array Name := if batch.contains names[j]! then #[names[j]!] else #[]
        for k in imps do
          for n in out[k]!.getD #[] do
            unless s.contains n do s := s.push n
        out := out.set! j (some s)
      else
        stack := stack.push (j, true)
        for k in imps do
          if out[k]!.isNone then stack := stack.push (k, false)
  return out.map (·.getD #[])

/-- A portable unit: a unit whose statement (with its closure) mentions only imported constants. -/
structure PortUnit where
  mod : Name
  u : AUnit
  consts : Array Name
  key : String
  tkey : String
deriving Inhabited

/-- The constants of a unit's statement and of the types (and values) of its closure. -/
def stmtConsts (u : AUnit) : MetaM (Array Name) := do
  let cl ← closureFVars #[u.e, u.type] #[]
  let mut es := #[u.type]
  for x in cl do
    let d ← x.fvarId!.getDecl
    es := es.push d.type
    if let some v := d.value? then es := es.push v
  let mut out : Std.HashSet Name := {}
  for e in es do
    for c in (← instantiateMVars e).getUsedConstants do out := out.insert c
  return out.toArray

/-- Only plain `open N` (no `hiding`, no renaming), and no namespace: a lemma in a shared module
and its uses are printed under these. -/
def plainScope (sc : DeclScope) : DeclScope :=
  (.anonymous, sc.2.filter fun | .simple _ [] => true | _ => false)

def openLines (sc : DeclScope) : Array String :=
  (plainScope sc).2.toArray.filterMap fun
    | .simple ns [] => some s!"open {ns}"
    | _ => none

/-! ## Units handed on between files -/

/-- The JSON of this file's portable units, for the later files: one table of terms; for each
unit its scope's declarations, its statement, its proof (or, when the proof mentions the file's
own constants, a stand-in holding the free variables and lemmas it uses), its keys and constants;
and each declaration's source text and `open`s. -/
def exportUnits (env : Environment) (m : Name) (ps : Array PortUnit)
    (srcs : Std.HashMap Name DeclSrc) (scopes : Std.HashMap Name DeclScope) (batch : Std.HashSet Name) :
    MetaM Json := do
  let mut w : Ser.W := {}
  let mut uj := #[]
  let mut decls : Std.HashSet Name := {}
  let local? (c : Name) : Bool := match env.getModuleIdxFor? c with
    | some i => batch.contains env.allImportedModuleNames[i.toNat]!
    | none => true
  for p in ps do
    let u := p.u
    let mut ok := true
    let mut scope := #[]
    let mut w' := w
    for f in u.scope do
      let some d := (← getLCtx).find? f | ok := false; break
      let t ← instantiateMVars d.type
      let v ← d.value?.mapM instantiateMVars
      match (do
          let ti ← Ser.put t
          let vi ← v.mapM Ser.put
          return (ti, vi)).run w' with
      | .ok ((ti, vi), w2) =>
        w' := w2
        scope := scope.push (Json.mkObj [("id", Ser.nameJ f.name), ("name", Ser.nameJ d.userName),
          ("type", toJson ti), ("value", match vi with | some i => toJson i | none => Json.null),
          ("bi", toJson (Ser.biJ d.binderInfo))])
      | .error _ => ok := false; break
    unless ok do continue
    let e ← instantiateMVars u.e
    let ty ← instantiateMVars u.type
    let lemmas := (lemmasDeep env e).filter (fun l => !plumbingLemma l && !internalLemma l)
    -- a proof that mentions the file's own constants is replaced by a stand-in
    let cl ← closureFVars #[e, ty] #[]
    let e' := if e.getUsedConstants.any local? then
        mkAppN (.const `A1Cross.proof []) (cl ++ lemmas.map (.const · []))
      else e
    match (do
        let ti ← Ser.put ty
        let ei ← Ser.put e'
        return (ti, ei)).run w' with
    | .ok ((ti, ei), w2) =>
      w := w2
      decls := decls.insert u.decl
      uj := uj.push (Json.mkObj [("decl", Ser.nameJ u.decl), ("kind", toJson u.kind), ("name", toJson u.name),
        ("size", toJson u.size), ("step", toJson u.step), ("stepOcc", toJson u.stepOcc),
        ("line", match u.line with | some (i, n) => toJson [i, n] | none => Json.null),
        ("width", toJson u.width), ("ofStep", toJson u.ofStep), ("scope", Json.arr scope),
        ("type", toJson ti), ("e", toJson ei), ("key", toJson p.key), ("tkey", toJson p.tkey),
        ("consts", Json.arr (p.consts.map Ser.nameJ))])
    | .error _ => pure ()
  let mut dj := #[]
  for d in decls do
    let some s := srcs[d]? | continue
    let some a := s.stx.getPos? | continue
    let some b := s.stx.getTailPos? | continue
    let sc := plainScope (scopes.getD d (.anonymous, []))
    dj := dj.push (Json.mkObj [("decl", Ser.nameJ d), ("text", toJson (String.Pos.Raw.extract s.src a b)),
      ("opens", Json.arr (sc.2.toArray.filterMap fun | .simple ns [] => some (Ser.nameJ ns) | _ => none))])
  return Json.mkObj [("module", toJson m.toString), ("nodes", Json.arr w.nodes), ("units", Json.arr uj),
    ("decls", Json.arr dj)]

/-- Read an earlier file's units into the current local context (fresh free variables). -/
def importUnits (j : Json) (firstId : Nat) :
    MetaM (Array PortUnit × LocalContext × Std.HashMap Name DeclSrc × Std.HashMap Name DeclScope) := do
  let m := (j.getObjValAs? String "module").toOption.getD "" |>.toName
  let nodes := (j.getObjValAs? (Array Json) "nodes").toOption.getD #[]
  let units := (j.getObjValAs? (Array Json) "units").toOption.getD #[]
  -- fresh ids for every free variable of the table
  let mut ren : Std.HashMap Name FVarId := {}
  for n in nodes do
    if let .arr #[.str "f", f] := n then
      let k := Ser.nameOf f
      unless ren.contains k do ren := ren.insert k (← mkFreshFVarId)
  for u in units do
    for d in (u.getObjValAs? (Array Json) "scope").toOption.getD #[] do
      let k := Ser.nameOf ((d.getObjVal? "id").toOption.getD Json.null)
      unless ren.contains k do ren := ren.insert k (← mkFreshFVarId)
  let ren' := ren
  let tbl := Ser.readTable nodes fun k => ren'.getD k ⟨k⟩
  let at' (j : Json) (k : String) : Expr := match j.getObjVal? k with
    | .ok (.num i) => tbl[i.mantissa.toNat]!
    | _ => default
  let mut lctx ← getLCtx
  let mut out := #[]
  for uj in units do
    let mut scope := #[]
    for d in (uj.getObjValAs? (Array Json) "scope").toOption.getD #[] do
      let f := ren.getD (Ser.nameOf ((d.getObjVal? "id").toOption.getD Json.null)) default
      scope := scope.push f
      if lctx.contains f then continue
      let n := Ser.nameOf ((d.getObjVal? "name").toOption.getD Json.null)
      let bi := Ser.biOf ((d.getObjValAs? Nat "bi").toOption.getD 0)
      lctx := match d.getObjVal? "value" with
        | .ok (.num _) => lctx.mkLetDecl f n (at' d "type") (at' d "value")
        | _ => lctx.mkLocalDecl f n (at' d "type") bi
    let str (k : String) : String := (uj.getObjValAs? String k).toOption.getD ""
    let nat (k : String) : Nat := (uj.getObjValAs? Nat k).toOption.getD 0
    let line := match uj.getObjVal? "line" with
      | .ok (.arr #[.num i, .num n]) => some (i.mantissa.toNat, n.mantissa.toNat)
      | _ => none
    let declN := Ser.nameOf ((uj.getObjVal? "decl").toOption.getD Json.null)
    let u : AUnit := {
      id := firstId + out.size
      decl := declN
      kind := str "kind"
      name := str "name"
      e := at' uj "e"
      type := at' uj "type"
      size := nat "size"
      scope := scope
      step := str "step"
      stepOcc := nat "stepOcc"
      line := line
      width := nat "width"
      ofStep := (uj.getObjValAs? Bool "ofStep").toOption.getD false }
    let consts := ((uj.getObjValAs? (Array Json) "consts").toOption.getD #[]).map Ser.nameOf
    let pu : PortUnit := { mod := m, u := u, key := str "key", tkey := str "tkey", consts := consts }
    out := out.push pu
  -- declarations: their source, parsed again here, and their `open`s
  let env ← getEnv
  let mut srcs : Std.HashMap Name DeclSrc := {}
  let mut scopes : Std.HashMap Name DeclScope := {}
  for dj in (j.getObjValAs? (Array Json) "decls").toOption.getD #[] do
    let d := Ser.nameOf ((dj.getObjVal? "decl").toOption.getD Json.null)
    let text := (dj.getObjValAs? String "text").toOption.getD ""
    let opens := ((dj.getObjValAs? (Array Json) "opens").toOption.getD #[]).map fun n => OpenDecl.simple (Ser.nameOf n) []
    scopes := scopes.insert d (.anonymous, opens.toList)
    match Parser.runParserCategory env `command text with
    | .ok stx => srcs := srcs.insert d { stx, src := text, fileMap := text.toFileMap }
    | .error _ => pure ()
  return (out, lctx, srcs, scopes)

/-- One file of the run, in its own process: elaborate it, write its portable units for the later
files, read the earlier files' units, and try the pairs between them. -/
def crossFile (batch : Std.HashSet Name) (m : Name) (path : System.FilePath) (opts : Options)
    (cfg : CollectCfg) (maxPairs seconds : Nat) (earlier : Array Json) (exportTo : System.FilePath) :
    IO Json := do
  let opts := auOpts opts
  let fr ← elabFile path m opts
  let env := fr.env
  let deps := batchDeps env batch
  let modOf (c : Name) : Option Name := (env.getModuleIdxFor? c).map fun i => env.allImportedModuleNames[i.toNat]!
  let depsOf (n : Name) : Array Name := match env.getModuleIdx? n with
    | some i => deps[i.toNat]!
    | none => #[]
  let coreCtx : Core.Context := { fileName := path.toString, fileMap := default, options := opts,
                                  maxHeartbeats := 400000 * 1000, maxRecDepth := 20000 }
  let t0 ← IO.monoMsNow
  let x : MetaM Json := do
    let (units, lctxM) ← collect env fr.thms cfg
    withLCtx lctxM {} do
    -- this file's portable units
    let mut fresh : Array PortUnit := #[]
    for u in units do
      unless u.kind == "theorem" || u.kind == "step" do continue
      if u.size > 30000 then continue
      let cs ← try stmtConsts u catch _ => pure #[]
      if cs.isEmpty then continue
      unless cs.all fun c => match modOf c with
          | some n => !batch.contains n
          | none => false do continue
      fresh := fresh.push { mod := m, u, consts := cs, key := key env u,
                            tkey := if u.kind == "theorem" then skel env (conclusion u.type) 2 else "" }
    IO.FS.writeFile exportTo (← exportUnits env m fresh fr.srcs fr.scopes batch).compress
    -- the earlier files' units
    let mut old : Array PortUnit := #[]
    let mut lctx := lctxM
    let mut srcs : Std.HashMap (Name × Name) DeclSrc := {}
    let mut scopes : Std.HashMap (Name × Name) DeclScope := {}
    for (d, s) in fr.srcs.toList do srcs := srcs.insert (m, d) s
    for (d, sc) in fr.scopes.toList do scopes := scopes.insert (m, d) (plainScope sc)
    let base := units.size
    for j in earlier do
      let (ps, l, ss, scs) ← withLCtx lctx {} (importUnits j (base + old.size))
      lctx := l
      for p in ps do
        if p.consts.all env.contains then old := old.push p
      for (d, s) in ss.toList do srcs := srcs.insert ((ps[0]?.map (·.mod)).getD .anonymous, d) s
      for (d, sc) in scs.toList do scopes := scopes.insert ((ps[0]?.map (·.mod)).getD .anonymous, d) sc
    withLCtx lctx {} do
    let mut byKey : Std.HashMap String (Array Nat) := {}
    let mut byTKey : Std.HashMap String (Array Nat) := {}
    for i in [0:old.size] do
      let p := old[i]!
      byKey := byKey.insert p.key ((byKey.getD p.key #[]).push i)
      if p.u.kind == "theorem" then byTKey := byTKey.insert p.tkey ((byTKey.getD p.tkey #[]).push i)
    let mut pairs : Array (Nat × Nat × Nat) := #[]
    for ib in [0:fresh.size] do
      let b := fresh[ib]!
      let mut ids := byKey.getD b.key #[]
      if b.u.kind == "theorem" then
        ids := ids ++ (byTKey.getD b.tkey #[]).filter (!ids.contains ·)
      for i in ids do
        let a := old[i]!
        if a.u.kind != b.u.kind then continue
        if a.u.size * 4 < b.u.size || b.u.size * 4 < a.u.size then continue
        -- no constant may come from a module that imports either file
        unless (a.consts ++ b.consts).all (fun c => match modOf c with
            | some n => (depsOf n).all fun f => f != a.mod && f != m
            | none => false) do continue
        pairs := pairs.push (min a.u.size b.u.size, i, ib)
    pairs := pairs.qsort fun x y => x.1 > y.1
    IO.eprintln s!"[cross] {m}: {units.size} units, {fresh.size} portable, {old.size} from earlier files, {pairs.size} pairs"
    let mut tried := 0
    let mut copies := 0
    let mut cands := #[]
    let root : DeclScope := (.anonymous, [])
    for (_, ia, ib) in pairs do
      if tried ≥ maxPairs then break
      if (← IO.monoMsNow) - t0 > seconds * 1000 then break
      tried := tried + 1
      let a := old[ia]!
      let b := fresh[ib]!
      if (← IO.getEnv "PACLIB_AU_TRACE").isSome then
        IO.eprintln s!"pair: {a.mod} {a.u.decl} {a.u.kind} {a.u.name} / {b.u.decl} {b.u.kind} {b.u.name}"
      let saved ← saveState
      let sc1 := scopes.getD (a.mod, a.u.decl) root
      let sc2 := scopes.getD (m, b.u.decl) root
      let (r, copied) ← tryRoutes a.u b.u lctx root sc1 sc2 (srcs[(a.mod, a.u.decl)]?)
        (srcs[(m, b.u.decl)]?) (copies < 150)
      if copied then copies := copies + 1
      let mut j := none
      if let some c := r then
        let unitJ (p : PortUnit) : MetaM Json := do
          let u := p.u
          return Json.mkObj [("module", toJson p.mod.toString), ("decl", toJson u.decl.toString),
            ("kind", toJson u.kind), ("name", toJson u.name), ("size", toJson u.size),
            ("type", toJson (← ppStr u.type 300)), ("step", toJson u.step),
            ("stepOcc", toJson u.stepOcc),
            ("line", match u.line with | some (i, n) => toJson [i, n] | none => Json.null),
            ("width", toJson u.width), ("ofStep", toJson u.ofStep)]
        -- the modules the lemma's shared module needs: those of the constants of both statements
        let mut needs : Array Name := #[]
        for k in a.consts ++ b.consts do
          if let some n := modOf k then
            unless needs.contains n do needs := needs.push n
        -- the `open`s of both instances: the text may use their notation (`σ`)
        let opens := openLines sc1 ++ (openLines sc2).filter (!(openLines sc1).contains ·)
        j := some (Json.mkObj [
          ("u1", ← unitJ a), ("u2", ← unitJ b), ("route", toJson c.route),
          ("statement", toJson c.statement), ("proof", toJson c.proof),
          ("lemmas", toJson (c.lemmas.map toString)), ("holes", toJson c.holes),
          ("premises", toJson c.premises), ("roundTrip", toJson c.roundTrip),
          ("shallow", toJson c.shallow), ("nontrivial", toJson c.nontrivial),
          ("name", toJson c.name), ("source", match c.source with | some t => toJson t | none => Json.null),
          ("apps", toJson c.apps), ("body", toJson c.body), ("lifted", toJson c.lifted),
          ("needs", toJson (needs.map toString)), ("opens", toJson opens)])
      saved.restore
      if let some jj := j then cands := cands.push jj
    -- modules with the files of the run they depend on (those with some)
    let mut dmap : Array (String × Json) := #[]
    for n in env.allImportedModuleNames do
      let ds := depsOf n
      unless ds.isEmpty do dmap := dmap.push (n.toString, toJson (ds.map toString))
    return Json.mkObj [("module", toJson m.toString), ("decls", declRanges env fr.thms),
      ("imports", toJson (fr.imports.map toString)), ("units", toJson units.size),
      ("portable", toJson fresh.size), ("earlier", toJson old.size), ("pairs", toJson pairs.size),
      ("tried", toJson tried), ("seconds", toJson (((← IO.monoMsNow) - t0) / 1000)),
      ("deps", Json.mkObj dmap.toList), ("candidates", Json.arr cands)]
  let (j, _) ← (x.run' {} {}).toIO coreCtx { env }
  return j

end Paclib.AU
