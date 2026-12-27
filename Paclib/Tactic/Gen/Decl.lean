import Paclib.Tactic.Gen.Core

/-!
# Generalizing a whole declaration

`generalizeDecl` opens a theorem or a definition on its parameters, runs the walk of
`Paclib.Tactic.Gen.Core` on them, on the statement and on the proof (or value), and closes the
result again: parameters and new binders in an order in which each comes after what it mentions,
and only the ones that are used.

It returns the general declaration and the term that gives the old one back from it. `Result.verify`
has the kernel check both.
-/

namespace Paclib.Gen

open Lean Meta

/-- What was made of a new binder, for reports. -/
structure NewBinder where
  name : Name
  kind : Kind
  type : Expr
  /-- the term it stands for in the old declaration, closed over the old parameters -/
  orig : Expr
deriving Inhabited

structure Result where
  /-- the old declaration -/
  source : Name
  /-- the general one -/
  name : Name
  isTheorem : Bool
  levelParams : List Name
  /-- the general statement, closed -/
  type : Expr
  /-- its proof, or the value of the general definition -/
  value : Expr
  /-- the new binders, in order -/
  new : Array NewBinder
  /-- the general declaration applied to the old constants and lemmas, over the old parameters.
  For a theorem it proves the old statement, for a definition it is the old value. -/
  link : Expr
  /-- the proof is one of the hypotheses, applied: nothing was generalized -/
  trivial : Bool
deriving Inhabited

/-- How a target is given: a term with holes, over no parameters, or an exact term over the
declaration's parameters. -/
structure Target where
  /-- metavariables in it are holes -/
  pattern : AbstractMVarsResult
  name? : Option Name := none

/-- A pattern with its holes open, as a constant applied to arguments. In `fun x y => x - y`, a hole made
under the binders (the instance, while the type is unknown) depends on them; it is replaced by a new
hole. -/
def openPattern (pat : AbstractMVarsResult) : MetaM Expr := do
  let (_, _, p) ← openAbstractMVarsResult pat
  let p := p.eta
  if p.getAppFn.isConst then return p
  lambdaTelescope p fun xs b => do
    let f := b.getAppFn
    let args := b.getAppArgs
    let k := args.size - xs.size
    unless f.isConst && xs.size ≤ args.size && args.extract k args.size == xs do
      throwError "the target must be a constant applied to arguments:{indentExpr p}"
    let mut r := f
    for a in args.extract 0 k do
      if xs.any fun x => a.containsFVar x.fvarId! || (a.find? (·.isMVar)).isSome && a.getAppFn.isMVar then
        let .forallE _ d _ _ ← whnf (← inferType r) | throwError "the target must be a constant applied to arguments"
        r := mkApp r (← mkFreshExprMVar d)
      else r := mkApp r a
    return r

/-- The application prefixes in `es` that fit the pattern and use only `params`, each once. -/
def findTargets (pat : AbstractMVarsResult) (es : Array Expr) (params : Array Expr) : MetaM (Array Expr) := do
  let p ← openPattern pat
  let .const c _ := p.getAppFn | throwError "the target must be a constant applied to arguments:{indentExpr p}"
  let n := p.getAppNumArgs
  let seen ← IO.mkRef ({} : Std.HashSet Expr)
  let found ← IO.mkRef (#[] : Array Expr)
  let rec visit (e : Expr) : MetaM Unit := do
    if (← seen.get).contains e then return
    seen.modify (·.insert e)
    if e.isAppOf c && e.getAppNumArgs ≥ n then
      let q := mkAppN e.getAppFn (e.getAppArgs.extract 0 n)
      if !q.hasLooseBVars then
        let ok ← withoutModifyingState do
          let p ← openPattern pat
          withTransparency .instances (isDefEq p q)
        if ok then
          let old ← (← found.get).anyM fun r => withoutModifyingState <| withTransparency .instances (isDefEq r q)
          unless old do found.modify (·.push q)
    match e with
    | .app f a => visit f; visit a
    | .lam _ t b _ | .forallE _ t b _ => visit t; visit b
    | .letE _ t v b _ => visit t; visit v; visit b
    | .mdata _ b | .proj _ _ b => visit b
    | _ => return
  for x in params do visit (← inferType x)
  for e in es do visit e
  found.get

/-- A universe name that is not taken. -/
def freshName (taken : List Name) : Name := Id.run do
  let mut w := `w
  let mut i := 1
  while taken.contains w do
    w := (`w).appendAfter s!"_{i}"
    i := i + 1
  return w

/-- Write `e` with the general versions of the declarations in `links`. -/
def useLinks (links : NameMap Link) (e : Expr) : MetaM Expr := do
  if links.isEmpty then return e
  Core.transform e (pre := fun e => do
    let .const n us := e.getAppFn | return .continue
    let some l := links.find? n | return .continue
    return .visit ((l.term.instantiateLevelParams l.levelParams us).beta e.getAppArgs))

/-- The generalized declarations that are about one of the constants `heads`, or all of them. -/
def relevantLinks (heads : Array Name) (skip : Name) (every : Bool := false) : MetaM (NameMap Link) := do
  let all := linkExt.getState (← getEnv)
  if every then return all.erase skip
  return all.foldl (init := {}) fun m n l =>
    if n != skip && l.term.getUsedConstants.any heads.contains then m.insert n l else m

/-- Replace a level that only occurs as a whole by a new parameter (`Type (max u v)` becomes
`Type w` once nothing mentions `u` and `v` alone). -/
def relevel (types : Array Expr) (params : List Name) : Option (Name × Level × Array Expr × List Name) := do
  -- the first compound level (up to successors) in a sort
  let strip (l : Level) : Level := l.getLevelOffset
  let mut cand : Option Level := none
  for t in types do
    if cand.isSome then break
    if let some (.sort l) := t.find? fun
        | .sort l => match l.normalize.getLevelOffset with | .max .. | .imax .. => true | _ => false
        | _ => false then
      cand := some (strip l.normalize)
  let l0 ← cand
  let w := freshName params
  let repl (l : Level) : Level :=
    let l := l.normalize
    if l.getLevelOffset == l0 then Level.addOffset (.param w) l.getOffset else l
  let types' := types.map fun t => t.replace fun
    | .sort l => some (.sort (repl l))
    | .const n us => some (.const n (us.map repl))
    | _ => none
  let ps := types'.foldl (init := ({} : CollectLevelParams.State)) fun s t => collectLevelParams s t
  -- only worth it when the parts are gone
  let gone := (collectLevelParams {} (.sort l0)).params.all fun p => !ps.params.contains p
  guard gone
  return (w, l0, types', (params.filter ps.params.contains) ++ [w])

/-- Fresh universe levels for every use of a constant in `e`. Equal applications share theirs, equal
constants applied to different arguments do not. -/
partial def freshLevels (e : Expr) : MetaM Expr := (go e).run
where
  go (e : Expr) : MonadCacheT Expr Expr MetaM Expr := do
    match e with
    | .const n us => return .const n (← us.mapM fun _ => mkFreshLevelMVar)
    | .bvar _ | .fvar _ | .mvar _ | .sort _ | .lit _ => return e
    | _ => checkCache e fun _ => do
      match e with
      | .app .. => return mkAppN (← go e.getAppFn) (← e.getAppArgs.mapM go)
      | .lam n t b bi => return .lam n (← go t) (← go b) bi
      | .forallE n t b bi => return .forallE n (← go t) (← go b) bi
      | .letE n t v b nd => return .letE n (← go t) (← go v) (← go b) nd
      | .mdata d b => return .mdata d (← go b)
      | .proj s i b => return .proj s i (← go b)
      | _ => return e

/-- An item of the general declaration's telescope: a parameter or a new binder. -/
structure Item where
  /-- the variable that stands for it -/
  var : Expr
  /-- what it is in the old declaration -/
  orig : Expr
  name : Name
  bi : BinderInfo
  type : Expr
  entry? : Option Kind
deriving Inhabited

def Item.occursIn (it : Item) (e : Expr) : Bool :=
  (e.find? (· == it.var)).isSome

/-- The items that `es` need, in an order in which each comes after what its type mentions. New
binders come as early as they can, data before hypotheses. -/
def orderItems (items : Array Item) (es : Array Expr) : MetaM (Array Item) := do
  let mut used : Array Bool := items.map fun it => es.any it.occursIn
  let mut again := true
  while again do
    again := false
    for i in [0:items.size] do
      if used[i]! then
        for j in [0:items.size] do
          if !used[j]! && items[j]!.occursIn items[i]!.type then
            used := used.set! j true
            again := true
  let mut rest := (Array.range items.size).filter (used[·]!)
  let deps := items.map fun it => (Array.range items.size).filter fun j => items[j]!.occursIn it.type
  let mut out : Array Item := #[]
  let rank (it : Item) : Nat := match it.entry? with
    | some .inst => 0
    | some .target | some .data => 1
    | some .lemma | some .step => 2
    | none => if it.bi.isInstImplicit then 0 else 3
  while !rest.isEmpty do
    let ready := rest.filter fun i => deps[i]!.all fun j => !rest.contains j
    if ready.isEmpty then throwError "the new binders depend on each other in a circle"
    let best := ready.foldl (init := ready[0]!) fun b i => if rank items[i]! < rank items[b]! then i else b
    out := out.push items[best]!
    rest := rest.erase best
  return out

/-- Is the proof only a hypothesis applied to arguments? -/
def isBareHyp (items : Array Item) (proof : Expr) : Bool :=
  let h := proof.consumeMData.getLambdaBody.getAppFn
  items.any fun it => it.var == h && it.entry?.any (·.isProof)

/-- Close the result. -/
def finish (ci : ConstantInfo) (newName : Name) (isThm : Bool) (params : Array Expr) (items : Array Item)
    (body val : Expr) : MetaM Result := do
  let items ← items.mapM fun it => return { it with type := ← instantiateMVars it.type }
  let its ← orderItems items #[body, val]
  let bare := isThm && isBareHyp its val
  let rec close (lift : List Name) (i : Nat) (olds fvs : Array Expr) : MetaM (Expr × Expr) := do
    let sub (e : Expr) : Expr := e.replace fun e =>
      if e.isFVar then (olds.idxOf? e).map (fvs[·]!) else none
    if h : i < its.size then
      let it := its[i]
      let ty := sub it.type
      let (ty, lift) := match lift, it.entry?, ty with
        | w :: ws, some .target, .sort _ => (.sort (.succ (.param w)), ws)
        | _, _, _ => (ty, lift)
      withLocalDecl it.name it.bi ty fun x => close lift (i + 1) (olds.push it.var) (fvs.push x)
    else
      let b := sub body
      let t ← mkForallFVars fvs b
      let v ← mkLambdaFVars fvs (sub val)
      return (t, v)
  termination_by its.size - i
  let (type, value) ← close [] 0 #[] #[]
  let origs := its.map (·.orig)
  let lparams (es : Array Expr) : List Name :=
    let s := es.foldl (init := ({} : CollectLevelParams.State)) fun s t => collectLevelParams s t
    ci.levelParams.filter s.params.contains
  let ps := lparams #[type, value]
  -- a replaced type gets a universe of its own, if every constant can follow
  let sorts := its.filterMap fun it => match it.entry?, it.type with
    | some .target, .sort l => if l.isZero then none else some l
    | _, _ => none
  let lifted : Option (Expr × Expr × List Name × List Level) ← do
    if sorts.isEmpty then pure none else
    let ws := sorts.foldl (fun ws _ => ws ++ [freshName (ps ++ ws)]) []
    try
      withNewMCtxDepth (allowLevelAssignments := true) do
        let (t, v) ← close ws 0 #[] #[]
        let t ← freshLevels t
        let v ← freshLevels v
        check t; check v
        unless ← isDefEq (← inferType v) t do throwError "levels"
        let t ← instantiateMVars t
        let v ← instantiateMVars v
        if t.hasLevelMVar || v.hasLevelMVar then throwError "levels"
        let ls ← sorts.toList.mapM fun l => do
          let some l ← decLevel? l | throwError "levels"
          return l
        let ps := lparams #[t, v]
        return some (t, v, ps ++ ws, ps.map Level.param ++ ls)
    catch ex =>
      trace[paclib.gen] "universes: {ex.toMessageData}"
      pure none
  let (type, value, ps, ls) ← match lifted with
    | some r => pure r
    | none => match relevel #[type, value] ps with
      | some (w, l0, ts, ps') =>
        -- keep it only if it still typechecks
        let ok ← try check ts[0]!; check ts[1]!; isDefEq (← inferType ts[1]!) ts[0]! catch _ => pure false
        if ok then pure (ts[0]!, ts[1]!, ps', ps'.map fun p => if p == w then l0 else .param p)
        else pure (type, value, ps, ps.map Level.param)
      | none => pure (type, value, ps, ps.map Level.param)
  let link ← mkLambdaFVars params (mkAppN (mkConst newName ls) origs)
  let new ← its.filterMapM fun it => do
    let some k := it.entry? | return none
    return some { name := it.name, kind := k, type := it.type, orig := ← mkLambdaFVars params it.orig }
  return { source := ci.name, name := newName, isTheorem := isThm, levelParams := ps, type, value, new, link,
           trivial := bare }

/-- The class `c` applied to the type `T`, with the instances it needs. -/
def mkClass (c : Name) (T : Expr) : MetaM Expr := do
  let f ← mkConstWithFreshMVarLevels c
  let (ms, bis, _) ← forallMetaTelescope (← inferType f)
  let some m0 := ms[0]? | throwError "{c} is not a class on a type"
  unless ← isDefEq m0 T do throwError "{c} is not a class on{indentExpr T}"
  for m in ms.toList.drop 1, bi in bis.toList.drop 1 do
    if bi.isInstImplicit then
      unless ← isDefEq m (← synthInstance (← instantiateMVars (← inferType m))) do throwError "instances of {c}"
  let r ← instantiateMVars (mkAppN f ms)
  if r.hasExprMVar then throwError "{c} has other arguments"
  return r

/-- `c` on `T` and its instance, if there is one. -/
def classAt? (c : Name) (T : Expr) : MetaM (Option (Expr × Expr)) := do
  unless (← getEnv).contains c do return none
  try
    let t ← mkClass c T
    let some i ← synthInstance? t | return none
    return some (← instantiateMVars t, ← instantiateMVars i)
  catch _ => return none

/-- Assume the classes on the variable `v` that replaces the type `T`. -/
partial def withBundle {α : Type} (T v : Expr) (cs : List Name) (k : Unit → GenM α) : GenM α := do
  match cs with
  | [] => k ()
  | c :: cs =>
    let some (_, i) ← classAt? c T | throwError "no {c} on {T}"
    let ty ← withBundleInsts (mkClass c v)
    let w ← addEntry i ty .inst
    modify fun s => { s with instCache := {} }
    withReader (fun c => { c with bundle := c.bundle.push w }) (withBundle T v cs k)

/-- The classes tried on a replaced type, a list for each slot, weakest first. A slot can stay empty. -/
def ladders : Array (Array Name) := #[
  #[`CharZero], #[`Archimedean], #[`FloorSemiring, `FloorRing],
  #[`AddSemigroup, `AddCommSemigroup, `AddMonoid, `AddCommMonoid, `AddGroup, `AddCommGroup,
    `Semigroup, `CommSemigroup, `Monoid, `CommMonoid,
    `NonUnitalNonAssocSemiring, `NonAssocSemiring, `Semiring, `CommSemiring, `Ring, `CommRing,
    `DivisionSemiring, `Semifield, `DivisionRing, `Field],
  #[`Preorder, `PartialOrder, `LinearOrder],
  #[`IsOrderedAddMonoid, `IsOrderedRing, `IsStrictOrderedRing]]

/-- The head constants of the targets. -/
def headsOf (ci : ConstantInfo) (targets : Array Target)
    (exact : Array Expr → MetaM (Array (Expr × Option Name))) : MetaM (Array Name) := do
  let es ← forallTelescope ci.type fun params _ => return (← exact params).map (·.1.getAppFn)
  let ps := targets.map fun t => t.pattern.expr.getLambdaBody.getAppFn
  return (es ++ ps).filterMap Expr.constName?

/-- Generalize `n` over the targets, with the given classes on a replaced type. `exact` gives targets as terms over the parameters. -/
partial def generalizeWith (n newName : Name) (targets : Array Target) (cfg : Config) (classes : Array Name)
    (exact : Array Expr → MetaM (Array (Expr × Option Name)) := fun _ => return #[]) : MetaM Result := do
  let ci ← getConstInfo n
  let some value := ci.value? (allowOpaque := true) | throwError "{n} has no proof or value to start from"
  let isThm ← isProp ci.type
  let links ← relevantLinks (← headsOf ci targets exact) n cfg.inline
  forallTelescope ci.type fun params body => do
    let val ← instantiateMVars (value.beta params)
    let bodyL ← useLinks links body
    let valL ← useLinks links val
    let mut ts ← exact params
    let typesL ← if links.isEmpty then pure #[] else params.mapM fun x => do useLinks links (← inferType x)
    for t in targets do
      let es ← findTargets t.pattern (#[body, bodyL, val, valL] ++ typesL) params
      if es.isEmpty then
        throwError "no occurrence of{indentExpr t.pattern.expr}\nin {n} that uses only its parameters"
      ts := ts ++ es.map (·, t.name?)
    if ts.isEmpty && !cfg.inline then throwError "nothing to generalize over"
    let rec go (i : Nat) (todo : Array (Expr × Option Name)) (acc : Array Item) (bundled : Bool) : GenM Result := do
      -- each target is added once the parameters it uses are there
      let mut later := #[]
      for (t, nm) in todo do
        if (params.extract i params.size).any fun x => t.containsFVar x.fvarId! then
          later := later.push (t, nm)
        else if (← matchPrefix t).isNone then
          let ty ← Core.betaReduce (← instantiateMVars (← inferType t))
          let v ← addEntry t (← instantiateMVars (← conv ty)) .target nm
          if !bundled && ty.isSort then
            return ← withBundle t v classes.toList fun _ => go i (later ++ todo.filter (·.1 != t)) acc true
      if h : i < params.size then
        let x := params[i]
        let d ← x.fvarId!.getDecl
        let t' ← conv d.type
        let item (v : Expr) : Item :=
          { var := v, orig := x, name := d.userName, bi := d.binderInfo, type := t', entry? := none }
        if t' == d.type then
          withReader (fun c => { c with params := c.params.push x, map := c.map.insert x.fvarId! x }) do
            go (i + 1) later (acc.push (item x)) bundled
        else
          withEntries <| withLocalDecl d.userName d.binderInfo t' fun x' => do
            modify fun s => { s with changed := s.changed.insert x.fvarId!, needsCache := {} }
            let lctx ← getLCtx
            let insts ← getLocalInstances
            withReader (fun c => { c with
                params := c.params.push x, map := c.map.insert x.fvarId! x', baseLCtx := lctx, baseInsts := insts }) do
              go (i + 1) later (acc.push (item x')) bundled
      else
        let body' ← conv body
        let val' ← convAt val body'
        let mut items := acc
        for e in (← get).entries do
          items := items.push {
            var := e.var, orig := e.orig, name := e.name, entry? := some e.kind, type := e.type
            bi := if e.kind == .inst then .instImplicit else .default }
        finish ci newName isThm params items (← instantiateMVars body') (← instantiateMVars val')
    let ctx : Context := { cfg, links, baseLCtx := ← getLCtx, baseInsts := ← getLocalInstances }
    let (r, _) ← ((go 0 ts #[] classes.isEmpty).run ctx).run {}
    return r

/-- How far a result is from needing nothing: first whether anything was generalized, then the number
of hypotheses and of instances outside the ladders. -/
def Result.cost (r : Result) (classes : Array Name) : Nat :=
  let others := r.new.filter fun b => b.kind.isProof || b.kind == .data ||
    (b.kind == .inst && !classes.any fun c => b.type.isAppOf c)
  others.size + if r.trivial then 1000 else 0

/-- Generalize `n` over the targets. If one of them is a type, the classes on it are looked for on
the ladders: first the strongest ones that the type has, then, slot by slot, the weakest that ask for no
more hypotheses. -/
def generalizeDecl (n newName : Name) (targets : Array Target) (cfg : Config := {})
    (exact : Array Expr → MetaM (Array (Expr × Option Name)) := fun _ => return #[]) : MetaM Result := do
  let run (cs : Array Name) := generalizeWith n newName targets cfg cs exact
  if cfg.ops then return ← run #[]
  -- the type among the targets, if there is one
  let ci ← getConstInfo n
  let some value := ci.value? (allowOpaque := true) | throwError "{n} has no proof or value to start from"
  let links ← relevantLinks (← headsOf ci targets exact) n cfg.inline
  let (top, withOps) ← forallTelescope ci.type fun params body => do
    let val := value.beta params
    let mut ts := (← exact params).map (·.1)
    for t in targets do
      ts := ts ++ (← findTargets t.pattern #[body, ← useLinks links body, val, ← useLinks links val] params)
    let some T ← ts.findM? fun t => return (← inferType t).isSort | return (none, false)
    -- with an operation on the type among the targets, the others become variables too
    if ← ts.anyM fun t => return t != T && ((← inferType t).find? (· == T)).isSome then return (none, true)
    return (some (← ladders.mapM fun l => l.reverse.findM? fun c => return (← classAt? c T).isSome), false)
  if withOps then return ← generalizeWith n newName targets { cfg with ops := true } #[] exact
  let some top := top | run #[]
  -- the algebra and the order come before the classes that relate them
  let order (slots : Array (Option Name)) : Array Name := (#[3, 4, 5, 2, 1, 0].filterMap (slots[·]!))
  let attempt (slots : Array (Option Name)) : MetaM (Option (Result × Nat)) := do
    try
      let r ← run (order slots)
      return some (r, r.cost (order slots))
    catch ex =>
      trace[paclib.gen] "{order slots}: {ex.toMessageData}"
      if ex.isRuntime then throw ex else return none
  let some (r0, c0) ← attempt top | run #[]
  if r0.trivial then return r0
  let mut slots := top
  let mut best := r0
  for i in [0:ladders.size] do
    let some cur := slots[i]! | continue
    let weaker := #[none] ++ (ladders[i]!.takeWhile (· != cur)).map some
    for w in weaker do
      if let some (r, c) ← attempt (slots.set! i w) then
        if c ≤ c0 then
          slots := slots.set! i w
          best := r
          break
  return best

/-- The constants and variables of a term with how often each occurs, instances left out. -/
def contents (e : Expr) : MetaM (Std.HashMap Expr Nat) := do
  let out ← IO.mkRef ({} : Std.HashMap Expr Nat)
  let rec visit (fuel : Nat) (e : Expr) : MetaM Unit := do
    let fuel + 1 := fuel | return
    match e with
    | .app .. =>
      visit fuel e.getAppFn
      for a in e.getAppArgs do
        unless ← (try return (← isClass? (← inferType a)).isSome catch _ => return true) do visit fuel a
    | .const n _ => out.modify fun m => m.alter (.const n []) fun k => some (k.getD 0 + 1)
    | .fvar _ => out.modify fun m => m.alter e fun k => some (k.getD 0 + 1)
    | .lam n t b bi | .forallE n t b bi =>
      visit fuel t
      withLocalDecl n bi t fun x => visit fuel (b.instantiate1 x)
    | .letE _ _ v b _ => visit fuel (b.instantiate1 v)
    | .mdata _ e | .proj _ _ e => visit fuel e
    | _ => return
  visit 10000 e
  out.get

/-- How much the conclusion of a hypothesis has in common with the conclusion of the theorem, in percent.
Bound variables count as one thing, since the two bind their own. -/
def nearness (newVars : Array Expr) (hyp concl : Expr) : MetaM Nat := do
  let cs (e : Expr) : MetaM (Std.HashMap Expr Nat) := do
    forallTelescope e fun _ b => do
      let m ← contents b
      return m.fold (init := {}) fun m k n =>
        let k := if k.isFVar && !newVars.contains k then .const `x [] else k
        m.alter k fun o => some (o.getD 0 + n)
  let a ← cs hyp
  let b ← cs concl
  let total (m : Std.HashMap Expr Nat) := m.fold (init := 0) fun s _ n => s + n
  let common := a.fold (init := 0) fun s k n => s + min n (b.getD k 0)
  return 200 * common / max 1 (total a + total b)

/-- For each new hypothesis that is a lemma, how near it is to the theorem; and the largest one. -/
def Result.nearest (r : Result) : MetaM Nat :=
  let plain : List Name := [``Eq, ``Iff, ``And, ``Or, ``Not, ``Ne, ``Exists, ``True, ``False]
  forallTelescope r.type fun xs concl => do
    let new ← xs.filterM fun x => return r.new.any (·.name == (← x.fvarId!.getUserName))
    let mut out := 0
    for x in new do
      let t ← inferType x
      if ← isProp t then
        -- a law of the variables alone, such as `∀ a b, op a b = op b a`, is a plain property
        let law ← forallTelescope t fun _ b => do
          (← contents b).toList.allM fun (k, _) => do
            let .const n _ := k | return true
            if plain.contains n then return true
            let .sort u := (← getConstInfo n).type.getForallBody | return false
            return !u.isZero
        unless law do out := max out (← nearness new t concl)
    return out

/-- Above this, a hypothesis counts as nearly the theorem (chosen on the 30 results of docs/generalize-sample.md). -/
def nearLimit : Nat := 75

/-- Why a general lemma is not worth stating, if a rule of SPEC §9.4 says so. -/
def Result.weakness (r : Result) : MetaM (Option String) := do
  if r.trivial then return some "the proof is one of the new hypotheses"
  if r.new.any (·.kind == .step) then return some "a new hypothesis is a step of the proof"
  if (← r.nearest) ≥ nearLimit then return some "a new hypothesis is nearly the theorem"
  return none

/-- The general declaration. -/
def Result.decl (r : Result) : MetaM Declaration := do
  if r.isTheorem then
    return .thmDecl { name := r.name, levelParams := r.levelParams, type := r.type, value := r.value }
  else
    return .defnDecl { name := r.name, levelParams := r.levelParams, type := r.type, value := r.value,
                       hints := .regular (getMaxHeight (← getEnv) r.value + 1), safety := .safe }

/-- The old declaration from the general one: its statement, or the equation between the two
definitions; and the proof. -/
def Result.linkDecl (r : Result) (name : Name) : MetaM Declaration := do
  let ci ← getConstInfo r.source
  if r.isTheorem then
    return .thmDecl { name, levelParams := ci.levelParams, type := ci.type, value := r.link }
  else
    let old := mkConst r.source (ci.levelParams.map .param)
    let (t, v) ← lambdaTelescope r.link fun xs b => do
      let l := mkAppN old xs
      return (← mkForallFVars xs (← mkEq l b), ← mkLambdaFVars xs (← mkEqRefl l))
    return .thmDecl { name, levelParams := ci.levelParams, type := t, value := v }

/-- What the walk needs to go on with the general declaration where the old one is used. -/
def Result.toLink (r : Result) : MetaM Link := do
  return { source := r.source, levelParams := (← getConstInfo r.source).levelParams, term := r.link }

/-- Have the kernel check the general declaration, and the old one as an instance of it. The
environment is left as it was. -/
def Result.verify (r : Result) : MetaM Unit := withOptions (Elab.async.set · false) do
  let env ← getEnv
  try
    addDecl (← r.decl)
    addDecl (← r.linkDecl (r.name ++ `link))
  finally setEnv env

end Paclib.Gen
