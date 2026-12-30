import Paclib.Tactic.Gen.Decl

/-!
# One definition that covers several

A general definition is worth stating when it covers at least two definitions (project owner,
2026-12-26, SPEC §9.4). `commonDef #[d₁, d₂, …]` looks for one. It walks through the bodies side by side:

* where they agree, the term stays;
* where they differ, a new variable stands for the two different parts. If the parts use variables that are
  bound further out, the new variable is a function of those (`fun a b => a ≤ b` against
  `fun a b => b ≤ a`);
* a parameter of a definition is a part like any other, so the originals need not have the same
  parameters.

The same pair of parts gets the same variable. The result is the least general definition of this kind, and
each original is the case of it at its own parts, by `rfl`. A structure that is a proposition counts as the
conjunction of its fields.

The walk compares terms as they are written. When two heads differ, it unfolds a definition from the same file
as the original, and nothing else. Two definitions that say the same thing in another way are not
recognized.
-/

namespace Paclib.Gen

open Lean Meta

/-- A definition on its way into a common one: a closed function of its parameters. -/
structure Source where
  /-- the term, `fun params => body` -/
  term : Expr
  /-- unfold these when heads differ -/
  unfold : Name → Bool := fun _ => false
deriving Inhabited

/-- A variable of the common definition. -/
structure Hole where
  /-- the metavariable that stands for it during the walk -/
  mvar : Expr
  type : Expr
  /-- what it is on each side, over the parameters of that side -/
  left : Expr
  right : Expr
  name : Name
deriving Inhabited

structure AUState where
  holes : Array Hole := #[]
  failed : Std.HashSet (Expr × Expr) := {}
  /-- definitions that were unfolded on the way -/
  unfolded : NameSet := {}

structure AUContext where
  /-- bound variables in scope: left, right, new -/
  locals : Array (Expr × Expr × Expr) := #[]
  unfoldL : Name → Bool
  unfoldR : Name → Bool
  /-- descend into instances with the same head instead of making the whole a variable -/
  deep : Bool := false
  /-- unfold before trying different heads on the same arguments, not after -/
  unfoldFirst : Bool := false
  /-- try one variable for two different functions, such as the rules `Infers Φ` of two proof systems -/
  whole : Bool := false
  /-- For theorems (`Paclib.Tactic.Gen.Join`): go down as far as the two agree, whatever number of variables that takes, and give two
  different numerals one variable, not one for the literal in them. -/
  descend : Bool := false
  baseLCtx : LocalContext
  baseInsts : LocalInstances

/-- The number of new variables; one that is a function of bound variables counts double when it is not a
constant or a parameter. -/
def AUState.cost (s : AUState) : Nat :=
  s.holes.foldl (init := 0) fun n h => n + if h.left.isLambda && h.right.isLambda then 2 else 1

/-- Is `e` a connective or a quantifier? -/
def _root_.Lean.Expr.isLogicalConst (e : Expr) : Bool :=
  [``And, ``Or, ``Not, ``Iff, ``Exists, ``Eq, ``Ne].any e.isConstOf

/-- `fun x y => e y x` -/
def flipFun (e : Expr) : MetaM Expr :=
  lambdaBoundedTelescope e 2 fun xs b => do
    if xs.size == 2 then return (← mkLambdaFVars #[xs[1]!, xs[0]!] b).eta
    -- `e` is not written as a function of both
    let .forallE n d s _ ← whnf (← inferType e) | throwError "not a relation"
    let .forallE m d' _ _ := s | throwError "not a relation"
    if d'.hasLooseBVars then throwError "not a relation"
    withLocalDeclD m d' fun y => withLocalDeclD n d fun x => mkLambdaFVars #[y, x] (mkApp2 e x y).headBeta

/-- All binders explicit. -/
partial def explicitBinders : Expr → Expr
  | .lam n t b _ => .lam n t (explicitBinders b) .default
  | .forallE n t b _ => .forallE n t (explicitBinders b) .default
  | e => e

abbrev AUM := ReaderT AUContext (StateRefT AUState MetaM)

/-- Definitional equality that may choose universe levels, and nothing else. -/
def rigidDefEq (a b : Expr) : MetaM Bool := do
  if a == b then return true
  withNewMCtxDepth (allowLevelAssignments := true) <| withTransparency .instances <| isDefEq a b

def isProjPath (e : Expr) : MetaM Bool := do
  let mut e := e
  repeat
    if e.isFVar then return true
    let .const f _ := e.getAppFn | return false
    let some info ← getProjectionFnInfo? f | return false
    if e.getAppNumArgs != info.numParams + 1 then return false
    e := e.appArg!
  return false

/-- The number of leading arguments of a constant that are types or instances. -/
def prefixLength (e : Expr) : MetaM Nat := do
  let .const n us := e.getAppFn | return 0
  let args := e.getAppArgs
  let mut ty ← instantiateTypeLevelParams (← getConstInfo n).toConstantVal us
  let mut k := 0
  while k < args.size do
    let .forallE _ d b bi := ty | break
    -- the third type of `HAdd.hAdd` is an `outParam`
    let d := d.cleanupAnnotations
    let isType := d.isSort || (d.isForall && d.getForallBody.isSort)
    unless bi.isInstImplicit || isType || (← isClass? d).isSome do break
    ty := b.instantiate1 args[k]!
    k := k + 1
  return k

/-- Is there anything in `e` besides bound variables? -/
def hasContent (locals : Array Expr) (e : Expr) : Bool :=
  (e.find? fun
    | .const .. | .lit _ | .sort _ => true
    | .fvar f => !locals.any (·.fvarId! == f)
    | _ => false).isSome

def failAU {α : Type} (msg : MessageData) : MetaM α := throwError m!"no common form: {msg}"

mutual

/-- The common form of `a` and `b`. -/
partial def au (a b : Expr) : AUM Expr := do
  let a := a.consumeMData
  let b := b.consumeMData
  if a == b && !a.hasFVar && !a.hasLevelParam then return a
  if (← get).failed.contains (a, b) then failAU "tried before"
  try auCore a b
  catch ex =>
    if ex.isRuntime then throw ex
    modify fun s => { s with failed := s.failed.insert (a, b) }
    throw ex

partial def auCore (a b : Expr) : AUM Expr := do
  match a, b with
  | .fvar _, .fvar _ =>
    for (x, y, z) in (← read).locals do
      if x == a && y == b then return z
    mkHole a b
  | .sort u, .sort v =>
    if u.isZero && v.isZero then return a
    if u.isZero != v.isZero then failAU "Prop and Type"
    if u.isNeverZero && v.isNeverZero then return .sort (.succ (← mkFreshLevelMVar))
    return .sort (← mkFreshLevelMVar)
  | .forallE n t s bi, .forallE _ t' s' _ =>
    auBinder n bi t t' (fun x y => (s.instantiate1 x, s'.instantiate1 y)) fun z e => mkForallFVars #[z] e
  | .lam n t s bi, .lam _ t' s' _ =>
    auBinder n bi t t' (fun x y => (s.instantiate1 x, s'.instantiate1 y)) fun z e => mkLambdaFVars #[z] e
  | .lam n t s bi, _ =>
    let .forallE _ t' _ _ ← whnf (← inferType b) | failAU "a function and something else"
    auBinder n bi t t' (fun x y => (s.instantiate1 x, (mkApp b y).headBeta)) fun z e => mkLambdaFVars #[z] e
  | _, .lam n t s bi =>
    let .forallE _ t' _ _ ← whnf (← inferType a) | failAU "a function and something else"
    auBinder n bi t' t (fun x y => ((mkApp a x).headBeta, s.instantiate1 y)) fun z e => mkLambdaFVars #[z] e
  | .letE n t v s nd, .letE _ t' v' s' _ =>
    -- a `have` in a proof
    let T ← au t t'
    let V ← au v v'
    unless ← rigidDefEq (← inferType V) T do failAU "types"
    withLetDecl n t v (nondep := nd) fun x => withLetDecl n t' v' (nondep := nd) fun y => withLetDecl n T V (nondep := nd) fun z => do
      let r ← withReader (fun c => { c with locals := c.locals.push (x, y, z) }) (au (s.instantiate1 x) (s'.instantiate1 y))
      mkLetFVars #[z] r (usedLetOnly := false) (generalizeNondepLet := false)
  | .lit _, .lit _ => if a == b then return a else mkHole a b
  | .proj s i e, .proj s' i' e' =>
    if s == s' && i == i' then return .proj s i (← au e e') else mkHole a b
  | _, _ => auApp a b

partial def auBinder (n : Name) (bi : BinderInfo) (t t' : Expr) (body : Expr → Expr → Expr × Expr)
    (close : Expr → Expr → MetaM Expr) : AUM Expr := do
  let T ← au t t'
  withLocalDecl n bi t fun x => withLocalDecl n bi t' fun y => withLocalDecl n bi T fun z => do
    let (e, e') := body x y
    let r ← withReader (fun c => { c with locals := c.locals.push (x, y, z) }) (au e e')
    close z r

/-- Apply `f'` to the common forms of the arguments, checking each type. -/
partial def auArgs (f' : Expr) (as bs : Array Expr) : AUM Expr := do
  let mut r := f'
  let mut ty ← inferType f'
  for a in as, b in bs do
    unless ty.isForall do ty ← whnf ty
    let .forallE _ d s _ := ty | failAU "not a function"
    let c ← if ← isInstPath a b then mkHole a b else au a b
    unless ← rigidDefEq (← inferType c) d do failAU "types"
    r := mkApp r c
    ty := s.instantiate1 c
  return r.headBeta
where
  /-- instances read off the parameters are taken whole, so that the class asked for is the smallest -/
  isInstPath (a b : Expr) : AUM Bool := do
    if (← read).deep then return false
    unless (← isClass? (← inferType a)).isSome do return false
    return (← isProjPath a) && (← isProjPath b)

partial def auApp (a b : Expr) : AUM Expr := do
  if (← read).descend && a.isAppOfArity ``OfNat.ofNat 3 && b.isAppOfArity ``OfNat.ofNat 3 &&
      a.appFn!.appArg! != b.appFn!.appArg! then return ← mkHole a b
  let f := a.getAppFn
  let g := b.getAppFn
  let as := a.getAppArgs
  let bs := b.getAppArgs
  let sameConst := match f, g with | .const c _, .const d _ => c == d | _, _ => false
  let same : AUM (Option Expr) := do
    -- a `have` that elaborated to `(fun h => b) v`
    if f.isLambda && g.isLambda && as.size == bs.size then return some (← auArgs (← au f g) as bs)
    unless sameConst && as.size == bs.size do return none
    return some (← auArgs (← mkConstWithFreshMVarLevels f.constName!) as bs)
  let heads : AUM (Option Expr) := do
    let k ← prefixLength a
    let l ← prefixLength b
    unless as.size - k == bs.size - l && as.size > k do return none
    let as' := as.extract k as.size
    let bs' := bs.extract l bs.size
    return some (← auArgs (← auHead (mkAppN f (as.extract 0 k)) (mkAppN g (bs.extract 0 l)) false) as' bs')
  let ways : List (AUM (Option Expr)) :=
    let unfolded := do
      if sameConst then return none
      let ctx ← read
      if let some a' ← unf ctx.unfoldL a f then return some (← au a' b)
      if let some b' ← unf ctx.unfoldR b g then return some (← au a b')
      return none
    -- a relation with its arguments the other way around
    let swapped := do
      let k ← prefixLength a
      let l ← prefixLength b
      unless as.size - k == 2 && bs.size - l == 2 do return none
      let p := mkAppN f (as.extract 0 k)
      let q := mkAppN g (bs.extract 0 l)
      let h ← auHead p q true
      let x ← au as[k]! bs[l + 1]!
      let y ← au as[k + 1]! bs[l]!
      return some (← applyChecked h #[x, y])
    if (f.isLogicalConst || g.isLogicalConst) then [same, unfolded, heads] else
      [same, unfolded, heads, swapped]
  let ways := if (← read).unfoldFirst then ways else match ways with
    | s :: u :: h :: rest => s :: h :: rest ++ [u]
    | ws => ws
  let ways := if (← read).whole then ways ++ [do
    unless !as.isEmpty && !bs.isEmpty && (← whnfR (← inferType a)).isForall do return none
    return some (← mkHole a b)] else ways
  if (← read).descend then
    let s0 ← get
    for w in ([same, heads] : List _) do
      try
        if let some e ← w then return e
      catch ex => if ex.isRuntime then throw ex
      modify fun t => { s0 with failed := t.failed }
    return ← mkHole a b
  -- the first way that makes no function of bound variables; otherwise the one with the fewest variables
  let s0 ← get
  let mut best : Option (Expr × AUState × Nat) := none
  for w in ways do
    modify fun t => { s0 with failed := t.failed }
    try
      if let some e ← w then
        let s ← get
        let c := s.cost
        if c == s0.cost then return e
        if best.all fun (_, _, c') => c < c' then best := some (e, s, c)
    catch ex => if ex.isRuntime then throw ex
  if let some (e, s, _) := best then
    modify fun t => { s with failed := t.failed }
    return e
  modify fun t => { s0 with failed := t.failed }
  mkHole a b
where
  unf (keep : Name → Bool) (e h : Expr) : AUM (Option Expr) := do
    let .const c _ := h | return none
    if keep c then
      if let some e' ← delta? e (· == c) then
        modify fun s => { s with unfolded := s.unfolded.insert c }
        return some e'.headBeta
    return none
  /-- the common form of two heads; `flip` turns the second one around -/
  auHead (p q : Expr) (flip : Bool) : AUM Expr := do
    let ls := (← read).locals
    if let some (_, _, z) := ls.find? fun (x, y, _) => x == p && y == q then
      if flip then failAU "bound variables" else return z
    if ls.any fun (x, y, _) => p.containsFVar x.fvarId! || q.containsFVar y.fvarId! then failAU "bound variables"
    if flip then
      let .forallE n d s _ ← whnf (← inferType q) | failAU "not a relation"
      let .forallE m e _ _ := s | failAU "not a relation"
      if e.hasLooseBVars then failAU "not a relation"
      unless ← isDefEq d e do failAU "not a relation on one type"
      let q' ← withLocalDeclD m e fun y => withLocalDeclD n d fun x => mkLambdaFVars #[y, x] (mkApp2 q x y)
      mkHole p q'
    else mkHole p q
  applyChecked (h : Expr) (as : Array Expr) : AUM Expr := do
    let mut r := h
    let mut ty ← inferType h
    for a in as do
      unless ty.isForall do ty ← whnf ty
      let .forallE _ d s _ := ty | failAU "not a function"
      unless ← rigidDefEq (← inferType a) d do failAU "types"
      r := mkApp r a
      ty := s.instantiate1 a
    return r

/-- A variable for the two different parts `a` and `b`, applied to the bound variables they use. -/
partial def mkHole (a b : Expr) : AUM Expr := do
  let ls := (← read).locals
  -- the bound variables used, with those their types use
  let mut used : Array Bool := ls.map fun (x, y, _) => a.containsFVar x.fvarId! || b.containsFVar y.fvarId!
  for i in (List.range ls.size).reverse do
    if used[i]! then
      let t ← inferType ls[i]!.1
      let t' ← inferType ls[i]!.2.1
      for j in [0:i] do
        if t.containsFVar ls[j]!.1.fvarId! || t'.containsFVar ls[j]!.2.1.fvarId! then used := used.set! j true
  let us := (ls.zip used).filterMap fun (l, u) => if u then some l else none
  if !us.isEmpty then
    unless hasContent (us.map (·.1)) a && hasContent (us.map (·.2.1)) b do failAU "bound variables in another order"
  let left := (explicitBinders (← mkLambdaFVars (us.map (·.1)) a)).eta
  let right := (explicitBinders (← mkLambdaFVars (us.map (·.2.1)) b)).eta
  let news := us.map (·.2.2)
  for h in (← get).holes do
    if h.left == left && h.right == right then return mkAppN h.mvar news
  -- one type can be written in two ways, such as `Clause V` and `List (Literal V)`
  if (← isType left) && (← isType right) then
    for h in (← get).holes do
      if h.type.isSort then
        if (← rigidDefEq h.left left) && (← rigidDefEq h.right right) then return mkAppN h.mvar news
  if us.size == 2 || us.isEmpty then
    -- the same two relations, both the other way around
    let turned ← try pure (some (← flipFun left, ← flipFun right)) catch _ => pure none
    if let some (l, r) := turned then
      for h in (← get).holes do
        if h.left == l && h.right == r then
          if us.size == 2 then return mkAppN h.mvar #[news[1]!, news[0]!]
  let t ← instantiateMVars (← inferType left)
  let t' ← instantiateMVars (← inferType right)
  if (← isProp t) != (← isProp t') then failAU "a proof and something else"
  let T ← withReader (fun c => { c with locals := #[] }) (au t t')
  -- two proofs of one thing are one hypothesis
  if ← isProp t then
    let T' ← instantiateMVars T
    for h in (← get).holes do
      if (← instantiateMVars h.type) == T' then return mkAppN h.mvar news
  let ctx ← read
  let m ← mkFreshExprMVarAt ctx.baseLCtx ctx.baseInsts T .syntheticOpaque
  let r := mkAppN m news
  check' r
  let name ← if left.isFVar then left.fvarId!.getUserName else
    if right.isFVar then right.fvarId!.getUserName else holeName left
  modify fun s => { s with holes := s.holes.push { mvar := m, type := T, left, right, name } }
  return r
where
  check' (e : Expr) : MetaM Unit := do
    let mut ty ← inferType e.getAppFn
    for x in e.getAppArgs do
      unless ty.isForall do ty ← whnf ty
      let .forallE _ d s _ := ty | failAU "not a function of the bound variables"
      unless ← rigidDefEq (← inferType x) d do failAU "types of bound variables"
      ty := s.instantiate1 x
  holeName (e : Expr) : MetaM Name := do
    let t ← inferType e
    if (← isClass? t).isSome then return `inst
    let n ← lambdaTelescope e fun _ b => entryName b .data
    return if n == `A && !t.isSort || t.isProp then `p else n

end

/-- A definition that covers several. -/
structure Common where
  /-- the general definition, closed -/
  value : Expr
  type : Expr
  levelParams : List Name
  /-- for each original, `fun params => ` its parts, as an application of the general definition with the
  bound variable `0` below the parameters in its place -/
  cases : Array Expr
  /-- definitions that were unfolded on the way -/
  unfolded : NameSet := {}
deriving Inhabited

/-- The number of new variables, instances aside. -/
def Common.numVars (c : Common) : MetaM Nat :=
  lambdaTelescope c.value fun xs _ => do
    return (← xs.filterM fun x => return !(← x.fvarId!.getDecl).binderInfo.isInstImplicit).size

/-- Give the level metavariables of `es` names that start with `pre`. -/
def nameLevels (pre : String) (es : Array Expr) : MetaM (Array Expr × List Name) := do
  let es ← es.mapM (instantiateMVars ·)
  let seen ← IO.mkRef (#[] : Array LMVarId)
  let rec visitL (l : Level) : IO Unit := do
    match l with
    | .mvar m => unless (← seen.get).contains m do seen.modify (·.push m)
    | .succ l => visitL l
    | .max a b | .imax a b => visitL a; visitL b
    | _ => return
  for e in es do
    discard <| Core.transform e (pre := fun e => do
      match e with
      | .sort l => visitL l
      | .const _ us => us.forM (visitL ·)
      | _ => pure ()
      return .continue)
  let ms ← seen.get
  let names := (List.range ms.size).map fun i => Name.mkSimple s!"{pre}{i + 1}"
  for m in ms, n in names do
    assignLevelMVar m (.param n)
  return (← es.mapM (instantiateMVars ·), names)

/-- One step: a common definition of two terms, and for each the arguments that give it back. -/
def commonOf (l r : Source) (deep unfoldFirst whole : Bool) : MetaM (Expr × Expr × Expr × NameSet) :=
  lambdaTelescope l.term fun xs a => lambdaTelescope r.term fun ys b => do
    let act : AUM Expr := do
      let e ← au a b
      -- the type has to agree too
      discard <| au (← inferType a) (← inferType b)
      return e
    let ctx : AUContext := {
      unfoldL := l.unfold, unfoldR := r.unfold, deep, unfoldFirst, whole
      baseLCtx := ← getLCtx, baseInsts := ← getLocalInstances }
    let (body, s) ← (act.run ctx).run {}
    let body ← instantiateMVars body
    -- the holes that are used, each after the ones its type mentions
    let mut order : Array Hole := #[]
    let mut todo := (body.collectMVars {}).result.toList
    let rec visit (fuel : Nat) (m : MVarId) (acc : Array Hole) : MetaM (Array Hole) := do
      let fuel + 1 := fuel | throwError "circular types"
      if acc.any (·.mvar.mvarId! == m) then return acc
      let some h := s.holes.find? (·.mvar.mvarId! == m) | throwError "an unknown variable"
      let mut acc := acc
      for m' in ((← instantiateMVars h.type).collectMVars {}).result do acc ← visit fuel m' acc
      return acc.push h
    for m in todo do order ← visit 1000 m order
    -- types and data first, in the order they are used
    let rec close (i : Nat) (news : Array Expr) (names : List Name) : MetaM Expr := do
      let sub (e : Expr) : Expr := e.replace fun e =>
        if e.isMVar then (order.findIdx? (·.mvar == e)).bind (news[·]?) else none
      if h : i < order.size then
        let o := order[i]
        let t := sub (← instantiateMVars o.type)
        let isInst := (← isClass? t).isSome
        let mut n := o.name.eraseMacroScopes
        let mut k := 1
        while names.contains n && !isInst do
          k := k + 1
          n := o.name.eraseMacroScopes.appendAfter s!"{k}"
        withLocalDecl n (if isInst then .instImplicit else .default) t fun x => close (i + 1) (news.push x) (n :: names)
      else
        mkLambdaFVars news (sub body)
    termination_by order.size - i
    let g ← close 0 #[] []
    return (g, ← mkLambdaFVars xs (mkAppN (.bvar xs.size) (order.map (·.left))),
      ← mkLambdaFVars ys (mkAppN (.bvar ys.size) (order.map (·.right))), s.unfolded)

/-- The definition as a term: its value, or for a structure that is a proposition the conjunction of its
fields. -/
def sourceOf (n : Name) (suffix : String) : MetaM Source := do
  let env ← getEnv
  let ci ← getConstInfo n
  let us := ci.levelParams.map fun u => Level.param (u.appendAfter suffix)
  let mod := env.getModuleIdxFor? n
  -- the definitions of the same file, and abbreviations of types from anywhere
  let unfold (c : Name) : Bool := match env.find? c with
    | some (.defnInfo v) => !Meta.isInstanceCore env c && !env.isProjectionFn c &&
      (env.getModuleIdxFor? c == mod || v.type.getForallBody.isSort && getReducibilityStatusCore env c matches .reducible)
    | _ => false
  let term ← match ci with
    | .defnInfo v => pure (v.value.instantiateLevelParams ci.levelParams us)
    | .inductInfo v =>
      unless isStructure env n && !v.isRec do throwError "{n} is not a definition or a structure"
      let t := ci.type.instantiateLevelParams ci.levelParams us
      forallTelescope t fun ps s => do
        unless s.isProp do throwError "{n} is a structure with data"
        let c := mkAppN (mkConst v.ctors.head! us) ps
        forallTelescope (← inferType c) fun fs _ => do
          if fs.isEmpty then throwError "{n} has no fields"
          let ts ← fs.mapM (inferType ·)
          if ts.any fun t => fs.any fun f => t.containsFVar f.fvarId! then throwError "the fields of {n} depend on each other"
          mkLambdaFVars ps (← ts.pop.foldrM (fun t r => mkAppM ``And #[t, r]) ts.back!)
    | _ => throwError "{n} is not a definition or a structure"
  -- `let`s are filled in, functions are written out in full
  let term ← zetaReduce term
  let term ← lambdaTelescope term fun xs b => do
    forallTelescopeReducing (← inferType b) fun ys _ => mkLambdaFVars (xs ++ ys) (mkAppN b ys).headBeta
  return { term := ← Core.betaReduce term, unfold }

/-- `fun params => #n args` applied to a term. -/
def fillCase (c : Expr) (g : Expr) : MetaM Expr :=
  lambdaTelescope c fun xs _ => do
    let mut b := c
    for _ in xs do b := b.bindingBody!
    -- the outermost variable is the definition
    mkLambdaFVars xs ((b.instantiateRevRange 0 0 #[]).instantiateRev (#[g] ++ xs))

/-- The universe parameters of the `i`-th original are renamed, to keep them apart. -/
def srcSuffix (i : Nat) : String := s!"_src{i}"

/-- The common definition of all of `ns`, folded from the left. -/
def commonDef (ns : Array Name) : MetaM Common := do
  if ns.size < 2 then throwError "a common definition needs at least two definitions"
  if ns.toList.eraseDups.length != ns.size then throwError "the same definition twice"
  let srcs ← ns.mapIdxM fun i n => sourceOf n (srcSuffix i)
  let run (deep unfoldFirst whole : Bool) : MetaM Common := do
    let mut g := srcs[0]!.term
    let mut unfold := srcs[0]!.unfold
    -- each original as a function of its parameters that applies the general definition
    let mut cases : Array (Expr → MetaM Expr) := #[]
    let mut lps : List Name := []
    let mut unfolded : NameSet := {}
    for i in [1:srcs.size] do
      let s := srcs[i]!
      let (g', cl, cr, us) ← commonOf { term := g, unfold } s deep unfoldFirst whole
      check g'
      let (es, names) ← nameLevels (if i + 1 == srcs.size then "u_" else s!"stage{i}_u_") #[g']
      let old := cases
      unfolded := us.foldl (·.insert ·) unfolded
      cases := if i == 1 then #[fun h => fillCase cl h, fun h => fillCase cr h] else
        (old.map fun f => fun h => do Core.betaReduce (← f (← fillCase cl h))).push fun h => fillCase cr h
      g := es[0]!
      lps := names
      unfold := fun n => srcs.any fun s => s.unfold n
    let type ← instantiateMVars (← inferType g)
    let hole := mkConst `_general (← lps.mapM fun _ => mkFreshLevelMVar)
    return { value := g, type, levelParams := lps, cases := ← cases.mapM (· hole), unfolded }
  -- of the ways to walk, the one that needs the fewest variables; then the one that keeps the most
  let mut best : Option (Common × Nat × Nat) := none
  let mut err : Option Exception := none
  for (deep, unfoldFirst, whole) in [(false, false, false), (true, false, false), (false, true, false),
      (true, true, false), (false, false, true)] do
    try
      let c ← run deep unfoldFirst whole
      let k ← c.numVars
      let kept := c.value.getUsedConstants.size
      if best.all fun (_, k', kept') => k < k' || k == k' && kept > kept' then best := some (c, k, kept)
    catch ex => if ex.isRuntime then throw ex else err := some ex
  match best, err with
  | some (c, _), _ => return c
  | none, some ex => throw ex
  | none, none => throwError "no common form"

/-- The general definition as a declaration. -/
def Common.decl (c : Common) (name : Name) : MetaM Declaration := do
  return .defnDecl { name, levelParams := c.levelParams, type := c.type, value := c.value
                     hints := .regular (getMaxHeight (← getEnv) c.value + 1), safety := .safe }

/-- Is `n` a structure that is a proposition? -/
def isPropStructure (n : Name) : MetaM Bool := do
  return isStructure (← getEnv) n && (← getConstInfo n).type.getForallBody.isProp

/-- The link for the `i`-th original `n`: `∀ params, n params = general parts`, or `↔` for propositions.
The general definition has to be in the environment. Also the old value written with the general one. -/
def Common.link (c : Common) (name n linkName : Name) (i : Nat) : MetaM (Declaration × Link) := do
  let ci ← getConstInfo n
  let us := ci.levelParams.map Level.param
  let old := mkConst n us
  let src := c.cases[i]!
  let src := src.replace fun e => match e with
    | .const `_general _ => some (.const name (c.levelParams.map fun _ => .zero))
    | _ => none
  -- its levels are those of the original, renamed; levels from steps in between are solved for
  let mine := ci.levelParams.map (·.appendAfter (srcSuffix i))
  let others := (collectLevelParams {} src).params.toList.filter fun u => !mine.contains u
  let src := src.instantiateLevelParams (mine ++ others) (us ++ (← others.mapM fun _ => mkFreshLevelMVar))
  let ls ← c.levelParams.mapM fun _ => mkFreshLevelMVar
  let src := src.replace fun e => match e with
    | .const m _ => if m == name then some (.const name ls) else none
    | _ => none
  let isStr ← isPropStructure n
  let (t, v, term) ← lambdaTelescope src fun xs b => do
    check b
    let l := mkAppN old xs
    unless ← isDefEq (← inferType l) (← inferType b) do throwError "the types of {n} and the general definition differ"
    let term ← mkLambdaFVars xs b
    if isStr then
      let t := mkIff l b
      let body ← whnfD b
      let nf := (getStructureFields (← getEnv) n).size
      let mp ← withLocalDeclD `h l fun h => do
        let ps ← (getStructureFields (← getEnv) n).toList.mapM fun f => mkProjection h f
        mkLambdaFVars #[h] (← conj ps)
      let mpr ← withLocalDeclD `h body fun h => do
        let mut ps := #[]
        let mut r := h
        for j in [0:nf] do
          if j + 1 == nf then ps := ps.push r
          else
            ps := ps.push (← mkAppM ``And.left #[r])
            r ← mkAppM ``And.right #[r]
        let ctor := (getStructureCtor (← getEnv) n).name
        mkLambdaFVars #[h] (mkAppN (mkConst ctor us) (xs ++ ps))
      return (← mkForallFVars xs t, ← mkLambdaFVars xs (mkApp4 (mkConst ``Iff.intro) l b mp mpr), term)
    else if (← inferType l).isProp then
      return (← mkForallFVars xs (mkIff l b), ← mkLambdaFVars xs (mkApp (mkConst ``Iff.refl) l), term)
    else
      return (← mkForallFVars xs (← mkEq l b), ← mkLambdaFVars xs (← mkEqRefl l), term)
  let t ← instantiateMVars t
  let v ← instantiateMVars v
  let term ← instantiateMVars term
  if t.hasMVar || v.hasMVar then throwError "universe levels of {n}"
  return (.thmDecl { name := linkName, levelParams := ci.levelParams, type := t, value := v },
    { source := n, levelParams := ci.levelParams, term })
where
  conj : List Expr → MetaM Expr
    | [] => throwError "no fields"
    | [p] => pure p
    | p :: ps => do mkAppM ``And.intro #[p, ← conj ps]

/-- How much the originals have in common: the constants that stay, apart from logic and instances, and
the repeated uses of the new variables. `fun p q => ∀ x, p x → q x` scores 0, `Preserves` (SPEC §9.2)
scores 2. -/
def Common.score (c : Common) (isLogical : Name → Bool) : MetaM Nat :=
  lambdaTelescope c.value fun xs b => do
    let kept ← IO.mkRef 0
    let uses ← IO.mkRef (Array.replicate xs.size 0)
    let rec visit (fuel : Nat) (e : Expr) : MetaM Unit := do
      let fuel + 1 := fuel | return
      match e with
      | .app .. =>
        visit fuel e.getAppFn
        for a in e.getAppArgs do
          unless ← (try return (← isClass? (← inferType a)).isSome catch _ => return true) do visit fuel a
      | .const n _ => unless isLogical n do kept.modify (· + 1)
      | .fvar _ => if let some i := xs.idxOf? e then uses.modify (·.modify i (· + 1))
      | .lam n t b bi | .forallE n t b bi =>
        visit fuel t
        withLocalDecl n bi t fun x => visit fuel (b.instantiate1 x)
      | .mdata _ e | .proj _ _ e => visit fuel e
      | _ => return
    visit 10000 b
    return (← kept.get) + (← uses.get).foldl (fun n u => n + (u - 1)) 0

end Paclib.Gen
