import Paclib.Tactic.Gen.Join
import Paclib.Tactic.Gen.Variant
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
  /-- for a copy that is written in another way (`Paclib.Tactic.Gen.Variant`): the statement as it was, the way back to it, and its key -/
  copyOf : Option (Expr × Expr × String) := none
deriving Inhabited

/-- Has the statement to be added to the environment before it can be compared? -/
def Item'.isNew (it : Item') : Bool := !it.step.isEmpty || it.copyOf.isSome

/-- The statement as it was written. -/
def Item'.original (it : Item') : Expr := match it.copyOf with | some (t, _) => t | none => it.type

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
  /-- compare the standard forms of the statements (docs/join.md §9) -/
  standard : Bool := false
  /-- where two statements do not match as written, unfold definitions, at most so many times -/
  unfold : Nat := 0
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
      return Json.mkObj [("label", toJson f.label), ("module", toJson (toString it.module)), ("statement", toJson (toString (← ppExpr it.original)))]))]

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

/-- What the search for common lemmas keeps between the groups of statements. -/
structure Search where
  cfg : JoinConfig
  emit : Json → IO Unit
  base : Environment
  decls : Std.HashSet Name
  /-- every statement that was compared, copies too -/
  byName : IO.Ref (Std.HashMap Name Item')
  compared : IO.Ref Nat
  near : IO.Ref Nat
  rejected : IO.Ref Nat
  /-- pairs that a lemma covers, by their labels -/
  together : IO.Ref (Std.HashSet (String × String))
  /-- near-misses for which no lemma was kept -/
  failed : IO.Ref (Array (Item' × Item'))

def Search.twin (s : Search) (a b : Name) : Bool := s.cfg.twins[a]? == some b || s.cfg.twins[b]? == some a

/-- Is a pair worth comparing? -/
def Search.comparable (s : Search) (a b : Item') : Bool :=
  -- a theorem and a step of its own proof are usually an induction and its first case
  !(s.twin a.decl b.decl) && !(a.decl == b.decl && (a.step.isEmpty || b.step.isEmpty))

/-- Look for lemmas that cover the `pairs`, and for others among `reps` that they cover. The answer says whether the time was over. `loose`
counts the hypotheses in, where one asks how much two statements share. -/
def Search.run (s : Search) (pairs : Array (Item' × Item')) (reps : Array Item') (deadline : Nat) (loose : Bool := false)
    (tryAsIs : Bool := true) (extra : List (String × Json) := []) : MetaM Bool := do
  let cfg := s.cfg
  let base := s.base
  for it in reps do s.byName.modify (·.insert it.fact.name it)
  for (a, b) in pairs do s.byName.modify fun m => (m.insert a.fact.name a).insert b.fact.name b
  let byName ← s.byName.get
  let emit (info : List (String × Json)) : IO Unit := s.emit (Json.mkObj (extra ++ info))
  -- the lemmas that were found, each with the statements that it covers
  let mut found : Array (Joined × Bool × List (String × Json)) := #[]
  let mut stopped := false
  for (a, b) in pairs do
    if (← IO.monoMsNow) > deadline then
      stopped := true
      break
    -- a lemma that covers both is there already
    if found.any fun (j, _, _) => [a, b].all fun x => j.cases.any (·.1.name == x.fact.name) then continue
    s.compared.modify (· + 1)
    let .ok al ← attemptWith 20000 (align a.type b.type) | continue
    unless al.differ.size ≤ cfg.maxDiffer && (al.kept ≥ 2 && 2 * al.kept ≥ al.total || loose && al.keptAll ≥ 2 && 2 * al.keptAll ≥ al.totalAll) do continue
    if isAdditivePair cfg.twins al.differ then continue
    -- a branch that cannot occur is a case of anything
    if !a.step.isEmpty && (← isVacuous a.type) || !b.step.isEmpty && (← isVacuous b.type) then continue
    s.near.modify (· + 1)
    let t1 ← IO.monoMsNow
    let add (it : Item') : MetaM Unit := do
      unless !it.isNew || (← getEnv).contains it.fact.name do
        addDecl <| .thmDecl { name := it.fact.name, levelParams := it.levels, type := it.type, value := it.value }
    let ok ← attemptWith 200000 do add a; add b
    let shown := Json.arr (al.shown.map fun (x, y) => Json.arr #[toJson x, toJson y])
    let pairInfo : List (String × Json) := [("differ", shown), ("pair", toJson [a.fact.label, b.fact.label])]
    match ok with
    | .error e =>
      let more : List (String × Json) := [("outcome", "none"), ("why", toJson [["the step", e]])]
      emit (pairInfo ++ more)
    | .ok _ =>
      let (js, why) ← joinFacts a.fact b.fact al `Paclib.Join.common cfg.heartbeats tryAsIs
      let best := js[0]?
      s.rejected.modify (· + (why.filter fun (_, e) => fromKernel e).size)
      -- a statement that the lemma in question rests on is no case of it
      let source? := best.bind fun j => if j.way == "case" then byName[j.result.source]? else none
      let below := (source?.map fun it => restsOn base s.decls it.decl).getD {}
      let circular (it : Item') : Bool := source?.any fun c => c.fact.name != it.fact.name && (below.contains it.decl || c.decl == it.decl && c.step.isEmpty)
      let (best, why) := if best.isSome && [a, b].any circular then (none, why.push ("the one covers the other", "its proof rests on it")) else (best, why)
      let whyJ := toJson (why.map fun (w, e) => [w, (e.take 600).toString])
      match best with
      | none =>
        let sts : List (String × Json) := [("statements", toJson [toString (← ppExpr a.type), toString (← ppExpr b.type)]), ("outcome", "none"), ("why", whyJ),
          ("ms", toJson ((← IO.monoMsNow) - t1))]
        s.failed.modify (·.push (a, b))
        emit (pairInfo ++ sts)
      | some _ => for j in js do
        let mut j := j
        if j.weak.isNone then
          -- others of the shape
          let mut tried := 0
          for it in reps do
            if it.fact.name == a.fact.name || it.fact.name == b.fact.name || tried ≥ 30 then continue
            if circular it then continue
            if j.cases.any fun (f, _) => s.twin byName[f.name]!.decl it.decl || f.label == it.fact.label then continue
            tried := tried + 1
            if let .ok _ ← attemptWith 200000 (add it) then
              match ← j.extend it.fact with
              | .ok j' => j := j'
              | .error e => if fromKernel e then s.rejected.modify (· + 1)
        let info : List (String × Json) := pairInfo ++ [("why", whyJ), ("ms", toJson ((← IO.monoMsNow) - t1))]
        -- a step that is one call of a lemma needs no lemma of its own
        let shallow ← if j.way != "case" then isShallow j.result.value else
          match source? with
          | some it => pure !it.step.isEmpty <&&> isShallow it.value
          | none => pure false
        let mut call : Option String := if shallow then some "one lemma" else none
        if call.isNone && j.weak.isNone && !source?.any (·.step.isEmpty) then
          call ← oneCall j.result (j.cases.flatMap fun (f, _) => #[f.name] ++ f.also)
        let info := info ++ [("call", toJson (call.getD "")), ("second", toJson (js.size == 2))]
        if j.weak.isSome then
          s.failed.modify (·.push (a, b))
          emit (info ++ (← joinJson j byName "weak"))
        else found := found.push (j, call.isSome, info)
  -- first the lemma that covers the most; one that covers nothing further is left out
  let mut covered : Std.HashSet Name := {}
  let ranked ← found.mapM fun (j, shallow, info) => return (← j.cost, j, shallow, info)
  for (_, j, shallow, info) in ranked.qsort fun a b => a.2.1.cases.size > b.2.1.cases.size || a.2.1.cases.size == b.2.1.cases.size && a.1 < b.1 do
    -- of two lemmas for one pair, neither follows from the other
    let second := info.any fun (k, v) => k == "second" && v == toJson true
    if !second && j.cases.all fun (f, _) => covered.contains f.name then continue
    -- a copy has to give the statement as it was written
    if let .error e ← attemptWith 200000 (comesBack j byName) then
      s.rejected.modify (· + 1)
      let more : List (String × Json) := [("outcome", "none"), ("why", toJson [["the way back", e]])]
      emit (info ++ more)
      continue
    covered := j.cases.foldl (fun s (f, _) => s.insert f.name) covered
    for (f, _) in j.cases do
      for (g, _) in j.cases do
        s.together.modify (·.insert (f.label, g.label))
    -- do the proofs of the others use the theorem that covers them already?
    let known := j.way == "case" && match byName[j.result.source]? with
      | some c => c.step.isEmpty && j.cases.all fun (f, _) => f.name == c.fact.name ||
          byName[f.name]!.value.getUsedConstants.any fun k => k == c.decl || s.decls.contains k && (restsOn base s.decls k).contains c.decl
      | none => false
    let outcome := if shallow then "shallow" else if known then "known" else if j.way == "case" then "case" else "joined"
    let more ← if outcome == "joined" || outcome == "case" then cfg.onKept j byName else pure []
    emit (info ++ (← joinJson j byName outcome) ++ more)
  return stopped
where
  comesBack (j : Joined) (items : Std.HashMap Name Item') : MetaM Unit := do
    if j.cases.all fun (f, _) => items[f.name]!.copyOf.isNone then return
    let env ← getEnv
    try withOptions (Elab.async.set · false) do
      addDecl (← j.result.decl)
      for ((f, p), i) in j.cases.zipIdx do
        let it := items[f.name]!
        if let some (t, back, _) := it.copyOf then
          addDecl <| .thmDecl { name := j.result.name ++ Name.mkSimple s!"back_{i}", levelParams := (← getConstInfo f.name).levelParams, type := t, value := back.beta #[p] }
    finally setEnv env

/-- The copy of `it` with the statement `type`, if it has another one than `it`. -/
def copyItem (it : Item') (pre : Name) (type value back : Expr) : MetaM Item' := do
  let sh ← forallTelescope type fun _ b => joinShape b
  let t := it.original
  let key0 := match it.copyOf with | some (_, _, k) => k | none => it.key
  let also := if it.step.isEmpty then #[it.decl] else #[]
  return { it with fact := { name := pre ++ it.fact.name, label := it.fact.label, also }, type, value, shape := sh, copyOf := some (t, back, key0) }

/-- The standard form of `it`, or `it` if that is the same, or if it took too long (the second answer). -/
def standardItem (it : Item') : MetaM (Item' × Bool) := do
  let some r ← bounded 50000 do
      let w ← standardForm it.type it.value
      if w.type == it.type then return it
      let c ← copyItem it `Paclib.Join.std w.type w.value w.back
      let s ← forallTelescope w.type fun xs b => do return (← AU.canonical xs b).2.2.2
      return { c with key := ← AU.canonKey s }
    | return (it, true)
  return (r, false)

/-- `it` with the statement `t`, to which its own unfolds. -/
def unfoldedItem (it : Item') (pre : Name) (t : Expr) : MetaM Item' := do
  copyItem it pre t (← expandTo t it.value) (← proofFun t pure)

/-- The second look at statements that do not match as written. Where definitions at the heads of two conclusions differ, they are unfolded until the
conclusions have the same shape. Then the definitions that differ in the hypotheses and in the other places are unfolded, layer by layer. -/
def Search.unfolding (s : Search) (items : Array Item') (deadline : Nat) : MetaM Bool := do
  let most := s.cfg.unfold
  let mut seen : Std.HashSet String := {}
  -- each statement with its conclusion unfolded 0, 1, … times, and the definition that was unfolded last
  let mut layers : Array (Item' × Array (Expr × String × Name)) := #[]
  for it in items do
    if seen.contains it.key then continue
    seen := seen.insert it.key
    let mut ls := #[(it.type, it.shape, Name.anonymous)]
    for _ in [0:most] do
      let some (some (t, c)) ← bounded 20000 (unfoldConclusion ls.back!.1) | break
      let some sh ← bounded 20000 (forallTelescope t fun _ b => joinShape b) | break
      ls := ls.push (t, sh, c)
    layers := layers.push (it, ls)
  let mut buckets : Std.HashMap String (Array (Nat × Nat)) := {}
  for ((_, ls), i) in layers.zipIdx do
    for ((_, sh, _), l) in ls.zipIdx do
      buckets := buckets.insert sh ((buckets.getD sh #[]).push (i, l))
  -- for each pair the fewest layers that make the conclusions alike
  let mut best : Std.HashMap (Nat × Nat) (Nat × Nat) := {}
  for (_, es) in buckets.toArray.qsort fun a b => a.1 < b.1 do
    unless es.any (·.2 > 0) do continue
    for x in [0:es.size] do
      for y in [x + 1:es.size] do
        let ((i, li), (k, lk)) := (es[x]!, es[y]!)
        if i == k || li + lk == 0 then continue
        let (c, d) := (layers[i]!.2[li]!.2.2, layers[k]!.2[lk]!.2.2)
        -- the same definition on both sides: they were alike before
        if li > 0 && lk > 0 && c == d then continue
        let ((i, li), (k, lk)) := if i < k then ((i, li), (k, lk)) else ((k, lk), (i, li))
        if (best[(i, k)]?).all fun (a, b) => li + lk < a + b then best := best.insert (i, k) (li, lk)
  let asWritten : Std.HashMap String Nat := layers.zipIdx.foldl (fun m ((it, _), i) => m.insert it.fact.label i) {}
  let mut todo : Array (Nat × Nat × Nat × Nat) := #[]
  for ((i, k), (li, lk)) in best.toArray do
    -- with the same shape they were compared as written
    if layers[i]!.1.shape == layers[k]!.1.shape && li == lk then continue
    todo := todo.push (i, k, li, lk)
  for (a, b) in ← s.failed.get do
    if let (some i, some k) := (asWritten[a.fact.label]?, asWritten[b.fact.label]?) then todo := todo.push (i, k, 0, 0)
  let order := todo.qsort fun (i, k, a, b) (i', k', a', b') => a + b < a' + b' || a + b == a' + b' && (i < i' || i == i' && (k < k' || k == k' && a < a'))
  for (i, k, li, lk) in order do
    if (← IO.monoMsNow) > deadline then return true
    let (a, las) := layers[i]!
    let (b, lbs) := layers[k]!
    unless s.comparable a b do continue
    if (← s.together.get).contains (a.fact.label, b.fact.label) then continue
    -- alike enough in the constants of the conclusions, with the hypotheses that unfolding makes
    let mut ta := las[li]!.1
    let mut tb := lbs[lk]!.1
    let mut used := max li lk
    let mut first := decide (li + lk > 0)
    for round in [0:most + 1] do
      if first then first := false else
        if used ≥ most then break
        let some (ua, ub) ← bounded 50000 (next ta tb) | break
        if ua == ta && ub == tb then break
        ta := ua; tb := ub; used := used + 1
      let pre (x : String) := Name.mkSimple s!"{x}{i}_{k}_{round}"
      let some (a', b') ← bounded 50000 do
          return (← if ta == a.type then pure a else unfoldedItem a (`Paclib.Join.unf ++ pre "a") ta, ← if tb == b.type then pure b else unfoldedItem b (`Paclib.Join.unf ++ pre "b") tb)
        | break
      let n ← s.failed.get
      if ← s.run #[(a', b')] #[] deadline (loose := true) (tryAsIs := li + lk == 0) [("unfolded", toJson used), ("layers", toJson [li, lk]),
          ("copies", toJson [toString (← ppExpr ta), toString (← ppExpr tb)])] then return true
      setEnv s.base
      s.failed.set n
      if (← s.together.get).contains (a.fact.label, b.fact.label) then break
  return false
where
  /-- One more layer: the definitions at the heads of hypotheses that only one of the two has, and those at the places where the two differ. -/
  next (ta tb : Expr) : MetaM (Expr × Expr) := do
    let ha ← hypHeads ta
    let hb ← hypHeads tb
    let mut ca := ha.filter (!hb.contains ·)
    let mut cb := hb.filter (!ha.contains ·)
    if let .ok al ← attemptWith 20000 (align ta tb) then
      for p in al.differ do
        let (c, d) := (p.left.getLambdaBody.eta.getAppFn.constName?, p.right.getLambdaBody.eta.getAppFn.constName?)
        if c == d then continue
        if let some c := c then ca := ca.push c
        if let some d := d then cb := cb.push d
    return (← unfoldAll ta (← ca.filterM (mayUnfold ·)), ← unfoldAll tb (← cb.filterM (mayUnfold ·)))

/-- Look for common lemmas among `items` and write one line for each near-miss. -/
def joinItems (items : Array Item') (cfg : JoinConfig) (emit : Json → IO Unit) : MetaM Unit := do
  let t0 ← IO.monoMsNow
  let std ← if cfg.standard then items.mapM (fun it => standardItem it) else pure (items.map (·, false))
  let items := std.map (·.1)
  if cfg.standard then
    emit (Json.mkObj [("outcome", "standard"), ("statements", toJson items.size), ("changed", toJson (items.filter (·.copyOf.isSome)).size),
      ("gaveUp", toJson (std.filter (·.2)).size)])
  let deadline := t0 + cfg.seconds * 1000
  let mut buckets : Std.HashMap String (Array Nat) := {}
  for (it, i) in items.zipIdx do
    let k := if cfg.within then s!"{it.module} {it.shape}" else it.shape
    if shapeSize it.shape ≥ 4 then buckets := buckets.insert k ((buckets.getD k #[]).push i)
  let base ← getEnv
  let decls : Std.HashSet Name := items.foldl (·.insert ·.decl) {}
  let s : Search := { cfg, emit, base, decls, byName := ← IO.mkRef {}, compared := ← IO.mkRef 0, near := ← IO.mkRef 0, rejected := ← IO.mkRef 0
                      together := ← IO.mkRef {}, failed := ← IO.mkRef #[] }
  let counts : MetaM (List (String × Json)) := do
    let (c, n, r) := (← s.compared.get, ← s.near.get, ← s.rejected.get)
    return [("compared", toJson c), ("near", toJson n), ("rejected", toJson r)]
  let mut stopped := false
  -- the buckets in a fixed order
  for ((_, ids), at_) in (buckets.toArray.qsort fun a b => a.1 < b.1).zipIdx do
    unless at_ % cfg.shard.2 == cfg.shard.1 do continue
    -- one statement for each key: equal ones are for `paclib same`
    let mut seen : Std.HashMap String Nat := {}
    let mut reps := #[]
    for i in ids do
      let it := items[i]!
      if let some k := seen[it.key]? then
        -- unless they are equal only in the standard form
        let was (it : Item') : String := match it.copyOf with | some (_, _, k) => k | none => it.key
        if was it != was items[k]! then
          emit (Json.mkObj [("outcome", "same"), ("pair", toJson [items[k]!.fact.label, it.fact.label]), ("statement", toJson (toString (← ppExpr it.type))),
            ("statements", toJson [toString (← ppExpr items[k]!.original), toString (← ppExpr it.original)])])
      else
        seen := seen.insert it.key i
        reps := reps.push i
    if reps.size < 2 then continue
    let cs := reps.map fun i => constsOf items[i]!.type
    let mut pairs : Array (Nat × Nat × Nat) := #[]
    for x in [0:reps.size] do
      for y in [x + 1:reps.size] do
        unless s.comparable items[reps[x]!]! items[reps[y]!]! do continue
        let common := cs[x]!.fold (init := 0) fun n c => if cs[y]!.contains c then n + 1 else n
        let all := cs[x]!.size + cs[y]!.size - common
        if 3 * common ≥ all then pairs := pairs.push (100 * common / max 1 all, reps[x]!, reps[y]!)
    pairs := (pairs.qsort fun a b => a.1 > b.1 || a.1 == b.1 && (a.2.1 < b.2.1 || a.2.1 == b.2.1 && a.2.2 < b.2.2)).extract 0 cfg.maxPairs
    if ← s.run (pairs.map fun (_, i, k) => (items[i]!, items[k]!)) (reps.map (items[·]!)) deadline then
      stopped := true
      break
    setEnv base
  setEnv base
  if stopped then emit (Json.mkObj (("outcome", Json.str "stopped") :: (← counts)))
  if cfg.unfold > 0 then
    -- with as much time again
    if ← s.unfolding items ((← IO.monoMsNow) + cfg.seconds * 1000) then emit (Json.mkObj (("outcome", Json.str "stopped") :: (← counts)))
    setEnv base
  unless stopped do
    let more : List (String × Json) := [("statements", toJson items.size), ("ms", toJson ((← IO.monoMsNow) - t0))]
    emit (Json.mkObj (("outcome", Json.str "summary") :: (← counts) ++ more))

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
