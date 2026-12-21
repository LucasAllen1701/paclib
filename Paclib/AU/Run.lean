import Paclib.AU.Units

/-!
# A1, the antiunifier: pairs (piece 1)

For each pair of units with the same key (`Paclib.AU.key`), two routes, in order:

* **term**: the proofs and statements are anti-unified together (`ProofAU.runPair`). The
  generalised proof proves the generalised statement, so the lemma is true by construction
  (proof route (d) of SPEC §8, A1). This needs proofs that are terms; a `grind` or `simp` leaf
  hides its proof in an auxiliary theorem, and two of those never match.
* **closure**: the statements are anti-unified, and then each hypothesis in the first unit's
  closure is paired with a hypothesis in the second unit's closure whose statement anti-unifies
  with it *without new holes*. The paired hypotheses become the lemma's premises, so the
  relations the proofs relied on are kept. The lemma is then proved by one call with the lemma
  constants of both proofs (route (b)), and premises it can be proved without are dropped.

Every candidate records its two instances, its route, its statement (and whether the printed
statement elaborates back), its proof, its lemma constants, and two flags: *shallow* (one call
with no lemma proves it) and *nontrivial* (its proof uses at least two lemma constants, so it is not
one existing lemma renamed).
-/

namespace Paclib.AU

open Lean Meta Elab ProofAU

structure Cand where
  u1 : Nat
  u2 : Nat
  route : String
  statement : String
  proof : String
  lemmas : Array Name
  holes : Nat
  premises : Nat
  roundTrip : Bool
  shallow : Bool
  nontrivial : Bool
  values : Array (String × String)
deriving Inhabited

def ppStr (e : Expr) (cap : Nat := 200) : MetaM String := do
  if esize e (3001) > 3000 then return "‹large›"
  try pure (tk (toString (← ppExpr e)) cap) catch _ => pure "?"

/-- Lemma constants that are proof plumbing, not facts a call should be given. -/
def plumbingLemma (n : Name) : Bool :=
  let s := n.toString
  [``congrArg, ``congrFun, ``congr, ``Eq.mpr, ``Eq.mp, ``Eq.symm, ``Eq.trans, ``id, ``of_eq_true,
   ``eq_self, ``Eq.refl, ``rfl, ``propext, ``trivial, ``True.intro].contains n ||
  [`congrFun', `congrArg', `of_eq_false, `eq_false, `eq_true, `not_false_eq_true].contains n ||
  (`Mathlib.Tactic).isPrefixOf n || (`Lean).isPrefixOf n || (s.splitOn ".Grind.").length > 1

/-- Print a closed term in an empty local context (the shared one shadows constant names), with
`ProofAU`'s fallback to showing proofs when some are elided. -/
def ppClosed (e : Expr) : MetaM String := withLCtx {} {} do
  let s := toString (← ppExpr e)
  if (s.splitOn "⋯").length > 1 && esize e 20001 ≤ 20000 then
    return toString (← withPPProofs (ppExpr e))
  return s

/-- Does the printed statement elaborate back (in an empty context)? -/
def printsBack (s : String) (t : Expr) : MetaM Bool :=
  if s.length > 1200 then pure false else
  withLCtx {} {} <| withTheReader Core.Context (fun c => { c with maxHeartbeats := 20000 * 1000 })
    (withCurrHeartbeats (ProofAU.roundTrip s t))

/-- Is `c` a lemma? Imported theorems can appear as axioms in this Lean version (their bodies are
not loaded), so both count, except the three real axioms. -/
def isLemma (env : Environment) (c : Name) : Bool :=
  !Census.isPlumbing c && ![``propext, ``Quot.sound, ``Classical.choice].contains c &&
  !Meta.isInstanceCore env c && !c.isInternalDetail &&
  (match env.find? c with
   | some (.thmInfo _) | some (.axiomInfo _) => true
   | _ => false)

/-- `Census.lemmaConstsDeep` with `isLemma`: the lemmas of a proof, looking inside the auxiliary
theorems where `grind` and `simp` hide their proofs. -/
def lemmasDeep (env : Environment) (e : Expr) (cap : Nat := 40) : Array Name := Id.run do
  let mut todo := #[e]
  let mut seen : Std.HashSet Name := {}
  let mut out : Array Name := #[]
  let mut fuel := 50
  while !todo.isEmpty && fuel > 0 do
    fuel := fuel - 1
    let x := todo.back!
    todo := todo.pop
    for c in x.getUsedConstants do
      let s := c.toString
      if (s.splitOn "_proof_").length > 1 || (s.splitOn "_auxLemma").length > 1 then
        unless seen.contains c do
          seen := seen.insert c
          if let some v := (env.find? c).bind Census.valueOf then todo := todo.push v
      else if isLemma env c && (s.splitOn "Grind").length == 1 && !out.contains c then
        out := out.push c
  return out.extract 0 cap

/-- The lemma constants of two instances' proofs (looking inside `grind`'s auxiliary theorems),
less plumbing. -/
def instanceLemmas (env : Environment) (a b : Expr) : Array Name :=
  (lemmasDeep env a ++ lemmasDeep env b).foldl
    (fun acc l => if acc.contains l || plumbingLemma l then acc else acc.push l) #[]

/-- `p₁ → … → pₙ → t` -/
def arrows (ps : Array Expr) (t : Expr) : Expr :=
  ps.foldr (fun p acc => .forallE `h p acc .default) t

/-- The Prop-typed free variables of a unit's closure. -/
def closureHyps (u : AUnit) : MetaM (Array Expr) := do
  let cl ← closureFVars #[u.e, u.type] #[]
  cl.filterM fun x => do
    try isProp (← inferType x) catch _ => pure false

/-- Does the tactic text `s` prove `t`? (as `ProofAU.tryTacStr`, tracing the error) -/
def tryTac (t : Expr) (s : String) (hb : Nat := 100000) : MetaM Bool := do
  -- `t₁; t₂` is a tactic sequence, not a tactic: parse it in parentheses
  let .ok stx := Parser.runParserCategory (← getEnv) `tactic s!"({s})"
    | trace s!"tactic does not parse: {s}"; return false
  let saved ← saveState
  -- a closed statement is proved in an empty context: the shared one holds every binder of the file
  let ctx {α} (k : MetaM α) : MetaM α := if t.hasFVar then k else withLCtx {} {} k
  let r ← ctx <| tryCatchRuntimeEx
    (withTheReader Core.Context (fun c => { c with maxHeartbeats := hb * 1000 }) <| withCurrHeartbeats do
      let mv ← mkFreshExprMVar t
      let gs ← (Term.withoutErrToSorry do
        Tactic.run mv.mvarId! (Tactic.evalTactic stx)).run'
      pure (gs.isEmpty && !(← instantiateMVars mv).hasSyntheticSorry))
    (fun e => do
      trace s!"  {tk s 120}: {tk (← e.toMessageData.toString) 300}"
      pure false)
  saved.restore
  return r

/-- Prove `t` by one call: `grind [L]`, `simp [L]`, then the lemma-free `grind`, `simp`, `omega`,
`norm_num [L]`; the lemma list of a call that works is pruned. Returns the tactic text. -/
def proveOneCall (t : Expr) (ls : Array Name) : MetaM (Option String) := do
  let ls := ls.filter (!plumbingLemma ·)
  let mk (tac : String) (ls : Array Name) : String :=
    let items := ls.toList.map (fun n => "_root_." ++ n.toString)
    s!"intros; {tac}{if items.isEmpty then "" else " [" ++ ", ".intercalate items ++ "]"}"
  for (tac, withL) in [("grind", true), ("simp", true), ("grind", false), ("simp", false),
                       ("omega", false), ("norm_num", true)] do
    let l := if withL then ls else #[]
    if withL && ls.isEmpty then continue
    if ← tryTac t (mk tac l) then
      let mut keep := l
      for x in l do
        let fewer := keep.filter (· != x)
        if ← tryTac t (mk tac fewer) then keep := fewer
      return some (mk tac keep)
  return none

/-- The closure route for one pair. -/
def closurePair (env : Environment) (c1 c2 : AUnit) : MetaM (Option Cand) := do
  let h1s ← closureHyps c1
  let h2s ← closureHyps c2
  let ((gt, prem), st) ← (do
    let gt ← au #[] c1.type c2.type
    let mut prem : Array Expr := #[]
    let mut used : Array Expr := #[]
    for h1 in h1s do
      if h2s.contains h1 then continue
      for h2 in h2s do
        if used.contains h2 || h1s.contains h2 then continue
        let saved ← get
        let n0 := saved.holes.size
        try
          let t ← au #[] (← inferType h1) (← inferType h2)
          if (← get).holes.size == n0 then
            prem := prem.push t
            used := used.push h2
            break
          else set saved
        catch _ => set saved
    return (gt, prem)).run {}
  if st.holes.isEmpty then return none
  -- the conclusion itself must not be a bare hole
  if let .fvar f := gt.getAppFn then
    if st.holes.any (·.fv == f) then return none
  let mut lctx ← getLCtx
  for h in st.holes do lctx := lctx.mkLocalDecl h.fv h.name h.type .default
  withLCtx lctx (← getLocalInstances) do
    let holesE := st.holes.map (mkFVar ·.fv)
    let outer ← closureFVars (#[gt] ++ prem ++ st.holes.map (·.type)) (st.holes.map (·.fv))
    let mk (ps : Array Expr) : MetaM Expr := mkForallFVars (outer ++ holesE) (arrows ps gt) (usedLetOnly := false)
    let stmt ← mk prem
    trace s!"closure: {st.holes.size} holes, {prem.size} premises: {← ppStr stmt 300}"
    check stmt
    unless ← isProp stmt do return none
    let ls := instanceLemmas env c1.e c2.e
    let some pf ← proveOneCall stmt ls
      | trace s!"closure: no one-call proof with {ls}"; return none
    -- drop the premises the lemma can be proved without (same call)
    let mut keep := prem
    let mut pf := pf
    for p in prem do
      let fewer := keep.filter (· != p)
      let t ← mk fewer
      if let some pf' ← proveOneCall t ls then
        keep := fewer
        pf := pf'
    let stmt ← mk keep
    let shallow := (← tryTac stmt "intros; grind") || (← tryTac stmt "intros; simp")
    let used := ls.filter fun l => (pf.splitOn ("_root_." ++ l.toString)).length > 1
    let s ← ppClosed stmt
    let rt ← printsBack s stmt
    let mut vals := #[]
    for h in st.holes do
      vals := vals.push (← ppStr h.v1, ← ppStr h.v2)
    return some { u1 := c1.id, u2 := c2.id, route := "closure", statement := tk s 3000, proof := pf,
                  lemmas := used, holes := st.holes.size, premises := keep.size, roundTrip := rt,
                  shallow, nontrivial := used.size ≥ 2, values := vals }

/-- The term route for one pair. -/
def termPair (c1 c2 : AUnit) : MetaM (Option Cand) := do
  let k1 : ProofAU.Cand := { decl := c1.decl, e := c1.e, type := c1.type, size := c1.size, key := "" }
  let k2 : ProofAU.Cand := { decl := c2.decl, e := c2.e, type := c2.type, size := c2.size, key := "" }
  let some r ← runPair k1 k2 | return none
  unless r.ok && r.siblingsOk do return none
  if r.holes.isEmpty then return none
  let stmt ← ppClosed r.lt
  let rt ← printsBack stmt r.lt
  let ls := instanceLemmas (← getEnv) c1.e c2.e
  let shallow := (← tryTac r.lt "intros; grind") || (← tryTac r.lt "intros; simp")
  return some { u1 := c1.id, u2 := c2.id, route := "term", statement := tk stmt 3000,
                proof := "(generalised proof term)", lemmas := ls, holes := r.holes.size,
                premises := (r.holes.filter (·.isProp)).size, roundTrip := rt, shallow,
                nontrivial := ls.size ≥ 2,
                values := r.values.map fun (a, b, _, _) => (a, b) }

def pairKindRank (a b : AUnit) : Nat :=
  match a.kind, b.kind with
  | "theorem", "theorem" => 0
  | "step", "step" => 0
  | "core", "core" => 0
  | "chain", "chain" => 0
  | "step", "sub" | "sub", "step" => 1
  | _, _ => 2

def runAll (env : Environment) (decls : Array Name) (cfg : CollectCfg) (maxPairs : Nat) :
    MetaM Json := do
  let (units, lctx) ← collect env decls cfg
  withLCtx lctx {} do
    let mut byKey : Std.HashMap String (Array Nat) := {}
    for u in units do
      byKey := byKey.insert (key env u) ((byKey.getD (key env u) #[]).push u.id)
    let mut pairs : Array (Nat × Nat × Nat × Nat) := #[]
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
          pairs := pairs.push (pairKindRank c1 c2, min c1.size c2.size, ids[a]!, ids[b]!)
    pairs := pairs.qsort fun x y => x.1 < y.1 || (x.1 == y.1 && x.2.1 > y.2.1)
    let mut out : Array Cand := #[]
    let mut seen : Std.HashSet String := {}
    let mut tried := 0
    let mut byRoute : Std.HashMap String Nat := {}
    -- every structured pair (rank 0: theorems, steps, cores, chains) first, then sub-terms
    let mut perRank : Std.HashMap Nat Nat := {}
    for (rk, _, _, _) in pairs do perRank := perRank.insert rk (perRank.getD rk 0 + 1)
    for (rk, _, ia, ib) in pairs do
      if tried ≥ maxPairs && rk > 0 then break
      tried := tried + 1
      let c1 := units[ia]!
      let c2 := units[ib]!
      if (← IO.getEnv "PACLIB_AU_TRACE").isSome then
        IO.eprintln s!"pair {tried}: {c1.decl} {c1.kind} {c1.name} {c1.size} / {c2.decl} {c2.kind} {c2.name} {c2.size}"
      let saved ← saveState
      let lim {α} (x : MetaM (Option α)) : MetaM (Option α) :=
        withTheReader Core.Context (fun c => { c with maxHeartbeats := 200000 * 1000 }) (withCurrHeartbeats do
          let saved ← saveState
          tryCatchRuntimeEx x (fun e => do
            trace s!"failed: {tk (← e.toMessageData.toString) 300}"
            saved.restore; pure none))
      let mut r ← if c1.kind == "core" || c2.kind == "core" then pure none else lim (termPair c1 c2)
      if r.isNone then r ← lim (closurePair env c1 c2)
      saved.restore
      if let some c := r then
        byRoute := byRoute.insert c.route (byRoute.getD c.route 0 + 1)
        unless seen.contains c.statement do
          seen := seen.insert c.statement
          out := out.push c
    let unitJ (u : AUnit) : MetaM Json := do
      return Json.mkObj [("decl", toJson u.decl.toString), ("kind", toJson u.kind),
        ("name", toJson u.name), ("size", toJson u.size), ("type", toJson (← ppStr u.type 300))]
    let mut cj := #[]
    for c in out do
      cj := cj.push (Json.mkObj [
        ("u1", ← unitJ units[c.u1]!), ("u2", ← unitJ units[c.u2]!), ("route", toJson c.route),
        ("statement", toJson c.statement), ("proof", toJson c.proof),
        ("lemmas", toJson (c.lemmas.map toString)), ("holes", toJson c.holes),
        ("premises", toJson c.premises), ("roundTrip", toJson c.roundTrip),
        ("shallow", toJson c.shallow), ("nontrivial", toJson c.nontrivial),
        ("values", Json.arr (c.values.map fun (a, b) => Json.arr #[toJson a, toJson b]))])
    let count (k : String) := (units.filter (·.kind == k)).size
    return Json.mkObj [
      ("units", Json.mkObj [("theorem", toJson (count "theorem")), ("step", toJson (count "step")),
                            ("sub", toJson (count "sub")), ("core", toJson (count "core")), ("chain", toJson (count "chain"))]),
      ("pairs", toJson pairs.size), ("tried", toJson tried),
      ("pairsByRank", toJson (perRank.toList.map fun (k, v) => (k, v))),
      ("found", toJson (byRoute.toList.map fun (k, v) => (k, v))),
      ("candidates", Json.arr cj)]

/-- Elaborate the file, then compare the units of the given theorems (all of the file's own
theorems when none are given). -/
def run (path : System.FilePath) (module : Name) (opts : Options) (decls : Array Name)
    (cfg : CollectCfg) (maxPairs : Nat) : IO Json := do
  let src ← IO.FS.readFile path
  let opts := opts.set `Elab.async false |>.set `maxHeartbeats (400000 : Nat) |>.set `pp.maxSteps (4000 : Nat) |>.set `maxRecDepth (20000 : Nat)
  let inputCtx := Parser.mkInputContext src path.toString
  let (header, parserState, messages) ← Parser.parseHeader inputCtx
  let (env, messages) ← processHeader header opts messages inputCtx (trustLevel := 1024)
    (mainModule := module)
  if messages.hasErrors then throw (IO.userError s!"failed to import the header of {path}")
  let cmdState := Command.mkState env messages opts
  let mut st : Frontend.State := { commandState := cmdState, parserState, cmdPos := parserState.pos }
  repeat
    let (done, st') ← (Frontend.processCommand { inputCtx }).run st
    st := { st' with commandState := { st'.commandState with messages := {} } }
    if done then break
  let env := st.commandState.env
  let decls := if !decls.isEmpty then decls else
    env.constants.map₂.foldl (init := #[]) fun acc n ci =>
      if ci matches .thmInfo _ && !n.isInternal && (declRangeExt.find? env n).isSome then acc.push n else acc
  let full := decls.map fun d =>
    if env.contains d then d else
      (env.constants.map₂.foldl (init := none) fun acc n _ =>
        if acc.isNone && n.toString.endsWith ("." ++ d.toString) then some n else acc).getD d
  let coreCtx : Core.Context := { fileName := path.toString, fileMap := default, options := opts,
                                  maxHeartbeats := 400000 * 1000, maxRecDepth := 20000 }
  let (j, _) ← ((runAll env full cfg maxPairs).run' {} {}).toIO coreCtx { env }
  return j

end Paclib.AU
