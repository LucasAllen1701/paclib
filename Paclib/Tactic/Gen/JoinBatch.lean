import Paclib.Tactic.Gen.Join
import Paclib.Tactic.Gen.Batch
import Paclib.Tactic.Gen.Search
import Paclib.Tactic.Review

/-!
# `paclib join`: look for lemmas that cover several statements of a library

The statements are the theorems of some modules and, unless `--no-steps` is given, the steps of their proofs, each as a closed statement (as in
`paclib same`). Two are compared if their conclusions have the same shape: the same tree of applications, quantifiers and
connectives, whatever the constants in it are. They are a *near-miss* if they differ in one or two parts and more than half of the first one stays.
`paclib same` finds the statements that differ in nothing, so those are left out here.

For each near-miss, `joinFacts` looks for a common lemma, and other statements of the same shape join it if they are cases of it. One JSON line for each:

* `joined`: the kernel accepts the common lemma and each statement as a case of it, and the rules of SPEC §9.4 keep it;
* `case`: one of the two statements is a case of the other as it stands, so no new lemma is needed;
* `known`: the same, and the proofs of the statements that are covered use the other one already;
* `shallow`: there is one, but one call proves it (`call`: a tactic, or a lemma that exists), so it would add nothing;
* `weak`: the kernel accepts it, but a rule of SPEC §9.4 does not keep it;
* `none`: no common lemma was found, with the reason for each way that was tried.
-/

namespace Paclib.Gen

open Lean Meta

/-- The shape of a conclusion: `shape`, with equations and `≠` as relations like any other, and with the arguments in their order. -/
partial def joinShape (e : Expr) : MetaM String := do
  match e with
  | .mdata _ e => joinShape e
  | .lam n t b bi => withLocalDecl n bi t fun x => return s!"λ{← joinShape (b.instantiate1 x)}"
  | .forallE n t b bi =>
    let d ← if ← isProp t then joinShape t else pure ""
    withLocalDecl n bi t fun x => return s!"∀{d}.{← joinShape (b.instantiate1 x)}"
  | .sort _ => return "S"
  | .proj _ _ e => return s!"•({← joinShape e})"
  | .app .. | .const .. =>
    if e.isAppOfArity ``OfNat.ofNat 3 then return "•"
    let f := e.getAppFn
    let args := e.getAppArgs.extract (← prefixLength e) e.getAppNumArgs
    let ss ← args.mapM joinShape
    let h := match f with
      | .const n _ => if [``And, ``Or, ``Not, ``Iff, ``Exists].contains n then toString n else "•"
      | _ => "•"
    if ss.isEmpty then return h
    return s!"{h}({",".intercalate ss.toList})"
  | _ => return "•"

/-- A statement to compare. -/
structure Item' where
  fact : Fact
  decl : Name
  module : Name
  step : String := ""
  /-- which of the steps of this name it is -/
  occ : Nat := 0
  /-- how many variables and hypotheses a step takes from around it: the first ones of its statement -/
  arity : Nat := 0
  type : Expr
  value : Expr
  levels : List Name
  shape : String
  key : String
deriving Inhabited

structure JoinConfig where
  /-- what to add to the line of a lemma that covers its statements -/
  onKept : Joined → Std.HashMap Name Item' → MetaM (List (String × Json)) := fun _ _ => return []
  steps : Bool := true
  /-- compare only statements of the same module -/
  within : Bool := false
  maxDiffer : Nat := 2
  heartbeats : Nat := 100000
  /-- the most pairs that are tried for one shape -/
  maxPairs : Nat := 400
  /-- pairs that `to_additive` made from each other -/
  twins : Std.HashMap Name Name := {}
  /-- `(i, n)`: only every `n`-th shape, starting with the `i`-th, so that `n` processes can share the work -/
  shard : Nat × Nat := (0, 1)
  /-- stop after this many seconds -/
  seconds : Nat := 1000000

/-- Does the statement of a step assume something of its own shape, as the step of an induction or one branch of a distinction of cases does? -/
def assumesItsKind (t : Expr) (shape : String) : MetaM Bool := forallTelescope t fun xs _ => xs.anyM fun x => do
  let d ← inferType x
  unless ← isProp d do return false
  forallTelescope d fun _ b => return (← joinShape b) == shape

/-- The statements of the theorems `decls`, with the steps of their proofs. -/
def itemsOf (env : Environment) (decls : Array (Name × Name)) (steps : Bool) : MetaM (Array Item') := do
  let mut out := #[]
  for (n, m) in decls do
    let some ci := env.find? n | continue
    let some v := ci.value? (allowOpaque := true) | continue
    -- an unfinished proof proves anything, and a deprecated theorem is on its way out
    if v.getUsedConstants.contains ``sorryAx || Linter.isDeprecated env n then continue
    let r ← bounded 100000 do
      let s ← forallTelescope ci.type fun xs body => do return (← AU.canonical xs body).2.2.2
      let sh ← forallTelescope ci.type fun _ body => joinShape body
      return (sh, ← AU.canonKey s)
    let some (sh, key) := r | continue
    out := out.push { fact := { name := n }, decl := n, module := m, type := ci.type, value := v, levels := ci.levelParams, shape := sh, key }
    unless steps do continue
    let (units, lctx) ← AU.collect env #[n] { minSub := 1000000000, maxSub := 0 }
    let more ← withLCtx lctx {} do
      let mut more := #[]
      for u in units do
        unless u.kind == "step" && u.name == u.step do continue
        let r ← bounded 100000 do
          let t ← instantiateMVars u.type
          let fvs ← ProofAU.closureFVars #[u.e, t] #[]
          for x in fvs do
            if (← instantiateMVars (← inferType x)) == t then throwError "an alias"
          let (order, perm, _, s) ← AU.canonical fvs t
          if s.hasMVar || s.hasFVar then throwError "open"
          let e ← instantiateMVars u.e
          let e := e.replaceFVars fvs (perm.map (order[·]!))
          let v ← instantiateMVars (← mkLambdaFVars order e)
          -- local definitions are filled in
          let s ← Core.betaReduce (← zetaReduce s)
          let v ← zetaReduce v
          let arity ← order.foldlM (fun n x => return if x.isFVar && (← x.fvarId!.getDecl).isLet then n else n + 1) 0
          let sh ← forallTelescope s fun _ body => joinShape body
          if ← assumesItsKind s sh then throwError "a step of an induction or of cases"
          return (s, v, sh, ← AU.canonKey s, arity)
        let some (s, v, sh, key, arity) := r | continue
        let ls := (collectLevelParams (collectLevelParams {} s) v).params.toList
        let nm := Name.num (`Paclib.Join.step ++ n) u.id
        more := more.push { fact := { name := nm, label := s!"{n} / {u.step}" }, decl := n, module := m, step := u.step, occ := u.stepOcc, arity,
                            type := s, value := v, levels := ls, shape := sh, key : Item' }
      return more
    out := out ++ more
  return out

/-- Can the hypotheses of `t` not all hold? Looked at quickly. -/
def isVacuous (t : Expr) : MetaM Bool := do
  let f ← forallTelescope t fun xs _ => do
    let hs ← xs.filterM fun x => do isProp (← inferType x)
    if hs.isEmpty then return mkConst ``True
    mkForallFVars xs (mkConst ``False)
  if f.isConstOf ``True then return false
  for s in ["intros; omega", "intros; simp_all; done"] do
    if (← byTactic f s 5000).isSome then return true
  return false

/-- Does a pair differ only as `to_additive` would have it: each part and its additive form, `1` and `0`? -/
def isAdditivePair (twins : Std.HashMap Name Name) (ps : Array Part) : Bool :=
  let head (e : Expr) : Name :=
    let e := e.getLambdaBody.eta
    if e.isAppOfArity ``OfNat.ofNat 3 then (if e.appFn!.appArg! == mkRawNatLit 1 then `one else if e.appFn!.appArg! == mkRawNatLit 0 then `zero else .anonymous)
    else e.getAppFn.constName?.getD .anonymous
  !ps.isEmpty && ps.all fun p =>
    let (a, b) := (head p.left, head p.right)
    twins[a]? == some b || twins[b]? == some a || (a == `one && b == `zero) || (a == `zero && b == `one)

/-- Is there a comma or a bracket in the shape: is it more than one relation between two variables? -/
def shapeSize (s : String) : Nat := s.foldl (fun n c => if c == '•' then n + 1 else n) 0

/-- Constants of a conclusion, to see quickly how alike two are. -/
def constsOf (t : Expr) : Std.HashSet Name :=
  t.getForallBody.getUsedConstants.foldl (·.insert ·) {}

def joinJson (j : Joined) (items : Std.HashMap Name Item') (outcome : String) : MetaM (List (String × Json)) := do
  let r := j.result
  let text ← withOptions (fun o => o.set `pp.proofs true) do return toString (← ppExpr r.type)
  let hyps ← forallTelescope r.type fun xs _ => xs.filterMapM fun x => do
    let d ← x.fvarId!.getDecl
    let some b := r.new.find? (·.name == d.userName) | return none
    if b.kind == .inst then return none
    return some (Json.mkObj [("name", toJson (toString d.userName)), ("type", toJson (toString (← ppExpr d.type))),
      ("kind", toJson (if b.kind.isProof then "hypothesis" else "data"))])
  return [("outcome", toJson outcome), ("way", toJson j.way), ("reason", toJson (j.weak.getD "")), ("statement", toJson text), ("new", Json.arr hyps),
    ("members", Json.arr (← j.cases.mapM fun (f, _) => do
      let it := items[f.name]!
      return Json.mkObj [("label", toJson f.label), ("module", toJson (toString it.module)), ("statement", toJson (toString (← ppExpr it.type)))]))]

/-- One call that proves the statement of `r`, if there is one: a tactic without lemmas, or one theorem of the environment (the exact? rule of
SPEC §9.1). `own` are the statements that `r` is to cover. -/
def oneCall (r : Result) (own : Array Name) : MetaM (Option String) := do
  let .thmDecl v ← r.decl | return none
  for s in ["intros; simp", "intros; omega", "intros; grind"] do
    if let some p ← withLCtx {} {} (byTactic v.type s 20000) then
      unless p.getUsedConstants.any own.contains do return some s
  match ← Review.search (fun c => !own.contains c && !(`Paclib.Join).isPrefixOf c) (fun _ => false) (.thmInfo v) 150000 with
  | .proved _ n => return some s!"exact {n}"
  | _ => return none

/-- The declarations among `decls` that the proof of `n` rests on. -/
partial def restsOn (env : Environment) (decls : Std.HashSet Name) (n : Name) : Std.HashSet Name := Id.run do
  let mut seen : Std.HashSet Name := {}
  let mut todo := #[n]
  while h : todo.size > 0 do
    let m := todo[todo.size - 1]
    todo := todo.pop
    let some v := (env.find? m).bind (·.value? (allowOpaque := true)) | continue
    for c in v.getUsedConstants do
      if (decls.contains c || c.isInternal) && !seen.contains c then
        seen := seen.insert c
        todo := todo.push c
  return seen

/-- Is this error the kernel's? -/
def fromKernel (e : String) : Bool := e.startsWith "(kernel)"

/-- Look for common lemmas among `items` and write one line for each near-miss. -/
def joinItems (items : Array Item') (cfg : JoinConfig) (emit : Json → IO Unit) : MetaM Unit := do
  let t0 ← IO.monoMsNow
  let byName : Std.HashMap Name Item' := items.foldl (fun m i => m.insert i.fact.name i) {}
  let twin (a b : Name) : Bool := cfg.twins[a]? == some b || cfg.twins[b]? == some a
  let mut buckets : Std.HashMap String (Array Nat) := {}
  for (it, i) in items.zipIdx do
    let k := if cfg.within then s!"{it.module} {it.shape}" else it.shape
    if shapeSize it.shape ≥ 4 then buckets := buckets.insert k ((buckets.getD k #[]).push i)
  let mut compared := 0
  let mut near := 0
  let mut rejected := 0
  let base ← getEnv
  let decls : Std.HashSet Name := items.foldl (·.insert ·.decl) {}
  -- the buckets in a fixed order
  for ((_, ids), at_) in (buckets.toArray.qsort fun a b => a.1 < b.1).zipIdx do
    unless at_ % cfg.shard.2 == cfg.shard.1 do continue
    -- one statement for each key: equal ones are for `paclib same`
    let mut seen : Std.HashSet String := {}
    let mut reps := #[]
    for i in ids do
      unless seen.contains items[i]!.key do
        seen := seen.insert items[i]!.key
        reps := reps.push i
    if reps.size < 2 then continue
    let cs := reps.map fun i => constsOf items[i]!.type
    let mut pairs : Array (Nat × Nat × Nat) := #[]
    for x in [0:reps.size] do
      for y in [x + 1:reps.size] do
        let a := items[reps[x]!]!
        let b := items[reps[y]!]!
        if twin a.decl b.decl then continue
        -- a theorem and a step of its own proof are usually an induction and its first case
        if a.decl == b.decl && (a.step.isEmpty || b.step.isEmpty) then continue
        let common := cs[x]!.fold (init := 0) fun n c => if cs[y]!.contains c then n + 1 else n
        let all := cs[x]!.size + cs[y]!.size - common
        if 3 * common ≥ all then pairs := pairs.push (100 * common / max 1 all, reps[x]!, reps[y]!)
    pairs := (pairs.qsort fun a b => a.1 > b.1 || a.1 == b.1 && (a.2.1 < b.2.1 || a.2.1 == b.2.1 && a.2.2 < b.2.2)).extract 0 cfg.maxPairs
    -- the lemmas that were found, each with the statements that it covers
    let mut found : Array (Joined × Bool × List (String × Json)) := #[]
    let mut stopped := false
    for (_, i, k) in pairs do
      if (← IO.monoMsNow) - t0 > cfg.seconds * 1000 then
        stopped := true
        break
      let a := items[i]!
      let b := items[k]!
      -- a lemma that covers both is there already
      if found.any fun (j, _, _) => [a, b].all fun x => j.cases.any (·.1.name == x.fact.name) then continue
      compared := compared + 1
      let .ok al ← attemptWith 20000 (align a.type b.type) | continue
      unless al.differ.size ≤ cfg.maxDiffer && al.kept ≥ 2 && 2 * al.kept ≥ al.total do continue
      if isAdditivePair cfg.twins al.differ then continue
      -- a branch that cannot occur is a case of anything
      if !a.step.isEmpty && (← isVacuous a.type) || !b.step.isEmpty && (← isVacuous b.type) then continue
      near := near + 1
      let t1 ← IO.monoMsNow
      let add (it : Item') : MetaM Unit := do
        unless it.step.isEmpty || (← getEnv).contains it.fact.name do
          addDecl <| .thmDecl { name := it.fact.name, levelParams := it.levels, type := it.type, value := it.value }
      let ok ← attemptWith 200000 do add a; add b
      let shown := Json.arr (al.shown.map fun (x, y) => Json.arr #[toJson x, toJson y])
      let pairInfo : List (String × Json) := [("differ", shown), ("pair", toJson [a.fact.label, b.fact.label])]
      match ok with
      | .error e =>
        let more : List (String × Json) := [("outcome", "none"), ("why", toJson [["the step", e]])]
        emit (Json.mkObj (pairInfo ++ more))
      | .ok _ =>
        let (js, why) ← joinFacts a.fact b.fact al `Paclib.Join.common cfg.heartbeats
        let best := js[0]?
        rejected := rejected + (why.filter fun (_, e) => fromKernel e).size
        -- a statement that the lemma in question rests on is no case of it
        let source? := best.bind fun j => if j.way == "case" then byName[j.result.source]? else none
        let below := (source?.map fun it => restsOn base decls it.decl).getD {}
        let circular (it : Item') : Bool := source?.any fun s => s.fact.name != it.fact.name && (below.contains it.decl || s.decl == it.decl && s.step.isEmpty)
        let (best, why) := if best.isSome && [a, b].any circular then (none, why.push ("the one covers the other", "its proof rests on it")) else (best, why)
        let whyJ := toJson (why.map fun (w, e) => [w, (e.take 600).toString])
        match best with
        | none =>
          let sts : List (String × Json) := [("statements", toJson [toString (← ppExpr a.type), toString (← ppExpr b.type)]), ("outcome", "none"), ("why", whyJ),
            ("ms", toJson ((← IO.monoMsNow) - t1))]
          emit (Json.mkObj (pairInfo ++ sts))
        | some _ => for j in js do
          let mut j := j
          if j.weak.isNone then
            -- others of the shape
            let mut tried := 0
            for c in reps do
              if c == i || c == k || tried ≥ 30 then continue
              let it := items[c]!
              if circular it then continue
              if j.cases.any fun (f, _) => twin byName[f.name]!.decl it.decl then continue
              tried := tried + 1
              if let .ok _ ← attemptWith 200000 (add it) then
                match ← j.extend it.fact with
                | .ok j' => j := j'
                | .error e => if fromKernel e then rejected := rejected + 1
          let info : List (String × Json) := pairInfo ++ [("why", whyJ), ("ms", toJson ((← IO.monoMsNow) - t1))]
          -- a step that is one call of a lemma needs no lemma of its own
          let shallow ← if j.way != "case" then isShallow j.result.value else
            match source? with
            | some it => pure !it.step.isEmpty <&&> isShallow it.value
            | none => pure false
          let mut call : Option String := if shallow then some "one lemma" else none
          if call.isNone && j.weak.isNone && !source?.any (·.step.isEmpty) then
            call ← oneCall j.result (j.cases.map (·.1.name))
          let info := info ++ [("call", toJson (call.getD "")), ("second", toJson (js.size == 2))]
          if j.weak.isSome then emit (Json.mkObj (info ++ (← joinJson j byName "weak")))
          else found := found.push (j, call.isSome, info)
    -- first the lemma that covers the most; one that covers nothing further is left out
    let mut covered : Std.HashSet Name := {}
    let ranked ← found.mapM fun (j, shallow, info) => return (← j.cost, j, shallow, info)
    for (_, j, shallow, info) in ranked.qsort fun a b => a.2.1.cases.size > b.2.1.cases.size || a.2.1.cases.size == b.2.1.cases.size && a.1 < b.1 do
      -- of two lemmas for one pair, neither follows from the other
      let second := info.any fun (k, v) => k == "second" && v == toJson true
      if !second && j.cases.all fun (f, _) => covered.contains f.name then continue
      covered := j.cases.foldl (fun s (f, _) => s.insert f.name) covered
      -- do the proofs of the others use the theorem that covers them already?
      let known := j.way == "case" && match byName[j.result.source]? with
        | some s => s.step.isEmpty && j.cases.all fun (f, _) => f.name == s.fact.name ||
            byName[f.name]!.value.getUsedConstants.any fun c => c == s.decl || decls.contains c && (restsOn base decls c).contains s.decl
        | none => false
      let outcome := if shallow then "shallow" else if known then "known" else if j.way == "case" then "case" else "joined"
      let more ← if outcome == "joined" || outcome == "case" then cfg.onKept j byName else pure []
      emit (Json.mkObj (info ++ (← joinJson j byName outcome) ++ more))
    if stopped then
      emit (Json.mkObj [("outcome", "stopped"), ("compared", toJson compared), ("near", toJson near), ("rejected", toJson rejected)])
      return
    setEnv base
  emit (Json.mkObj [("outcome", "summary"), ("statements", toJson items.size), ("compared", toJson compared), ("near", toJson near), ("rejected", toJson rejected),
    ("ms", toJson ((← IO.monoMsNow) - t0))])

/-- Run on built modules. -/
def runJoin (roots mods : Array Name) (out : System.FilePath) (cfg : JoinConfig) : IO Unit := do
  let env ← importModules ((roots ++ mods).map fun m => { module := m }) {} (trustLevel := 1024) (loadExts := true)
  let mut decls := #[]
  for m in mods do
    let some i := env.getModuleIdx? m | throw (IO.userError s!"{m} is not in the build")
    for n in env.header.moduleData[i.toNat]!.constNames do
      let some ci := env.find? n | continue
      if ci.isTheorem && !AU.auxTheorem env n && !isPrivateName n && (declRangeExt.find? env n).isSome then decls := decls.push (n, m)
  let h ← IO.FS.Handle.mk out .write
  let emit (j : Json) : IO Unit := do h.putStrLn j.compress; h.flush
  let act : MetaM Unit := do joinItems (← itemsOf env decls cfg.steps) cfg emit
  let opts := ({} : Options).set `Elab.async false
  let ctx : Core.Context := { fileName := "<join>", fileMap := default, maxHeartbeats := 0, maxRecDepth := 20000, options := opts }
  discard <| (act.run' {} {}).toIO ctx { env }

/-- Run on a file that is not built: it is elaborated first. -/
def runJoinSource (path : System.FilePath) (module : Name) (out : System.FilePath) (opts : Options) (cfg : JoinConfig) : IO Unit := do
  let opts := AU.auOpts opts
  let fr ← AU.elabFile path module opts
  let h ← IO.FS.Handle.mk out .write
  let emit (j : Json) : IO Unit := do h.putStrLn j.compress; h.flush
  let act : MetaM Unit := do joinItems (← itemsOf fr.env (fr.thms.map (·, module)) cfg.steps) cfg emit
  let ctx : Core.Context := { fileName := path.toString, fileMap := default, maxHeartbeats := 0, maxRecDepth := 20000, options := opts }
  discard <| (act.run' {} {}).toIO ctx { env := fr.env }

end Paclib.Gen
