import Lean

/-!
# Generalizing a declaration from its proof

The two kinds of generalization the project owner described on 2026-12-26 (SPEC §11):

* **Definitions.** Constants become variables. The old definition is the new one, evaluated at the
  constants.
* **Lemmas.** Constants become variables, and each property of those constants that the *proof* uses
  becomes a hypothesis. The old lemma is the new one, applied to the constants and to the lemmas
  that prove the properties.

Both are one walk over a term. A *target* is a constant applied to its leading type and instance
arguments, such as `@Set.Icc α inst`, over the declaration's own parameters. The walk rebuilds the
statement and the proof term with a variable in place of each target:

1. An occurrence of a target becomes its variable.
2. A constant whose own statement mentions a target cannot stay, because it is about the old
   constant. If it is a theorem (`Set.mem_Icc`), its statement, with the targets replaced, becomes a
   **hypothesis**. If it is data, it becomes a variable too (`Real.sqrt`, when `ℝ` is replaced). The
   statement is taken with its type, instance and function arguments filled in and the others under
   `∀`, so a proof that uses `map_add f` for one `f` asks for it for that `f` only.
3. Every application on the way is checked again. A proof can rely on what a constant unfolds to,
   and then the rebuilt term does not typecheck. The smallest sub-proof that fails becomes a
   hypothesis, with the variables it uses under `∀`. Sub-proofs made by decision procedures are not
   split: `2 ≤ 7` proved by `decide` gives the hypothesis `2 ≤ p`, not one about `Nat.ble`.
4. A hypothesis that holds by `rfl` after the replacement is not asked for.

Reading the hypotheses off the lemmas that a proof term uses is due to O. Pons, and to A. Gandhi,
A. R. Tadipatri and T. Gowers, *Automatically Generalizing Proofs and Statements* (ITP 2025), whose
Lean tactic works on one constant inside a proof. This is a separate implementation, for whole
declarations.

Nothing here is trusted: the caller has the kernel check the general declaration, and the old one
as an instance of it.
-/

initialize Lean.registerTraceClass `paclib.gen

namespace Paclib.Gen

open Lean Meta

/-- What a new binder is. -/
inductive Kind where
  /-- a constant the user asked to replace -/
  | target
  /-- other data that is about a target -/
  | data
  /-- an instance on a replaced type -/
  | inst
  /-- a lemma about a target that the proof uses -/
  | lemma
  /-- a sub-proof that relies on what a target unfolds to -/
  | step
deriving BEq, Inhabited, Repr

def Kind.isProof : Kind → Bool
  | .lemma | .step => true
  | _ => false

/-- A new binder of the general declaration. -/
structure Entry where
  /-- what it stands for, over the original parameters -/
  orig : Expr
  /-- the free variable that stands for the binder -/
  var : Expr
  name : Name
  type : Expr
  kind : Kind
deriving Inhabited

structure Config where
  /-- Replaced types get their operations as variables of their own, not as instances. -/
  ops : Bool := false
  /-- heartbeats (in thousands) for one definitional equality check -/
  checkHeartbeats : Nat := 20000
  /-- Go into the proof of a lemma about a definition that has a general version, instead of asking for the
  lemma. -/
  inline : Bool := false

/-- A declaration that has been generalized: `term` is the old one written with the general one,
over the universe parameters `levelParams`. -/
structure Link where
  source : Name
  levelParams : List Name
  term : Expr
deriving Inhabited

/-- The declarations generalized so far. When a proof uses one of them, the walk goes on with the
general one. -/
initialize linkExt : SimplePersistentEnvExtension Link (NameMap Link) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun m l => m.insert l.source l
    addImportedFn := fun ls => ls.foldl (init := {}) fun m a => a.foldl (init := m) fun m l => m.insert l.source l }

structure State where
  entries : Array Entry := #[]
  /-- entries that are compared with every subterm: (head constant, number of arguments, index) -/
  heads : Std.HashMap Name (Array (Nat × Nat)) := {}
  /-- does an application prefix match an entry? -/
  prefixCache : Std.HashMap Expr (Option Nat) := {}
  /-- entries by what they stand for -/
  byOrig : Std.HashMap Expr Expr := {}
  /-- instances found from the bundle, by their type -/
  instCache : Std.HashMap Expr (Option Expr) := {}
  needsCache : Std.HashMap Expr Bool := {}
  touchCache : Std.HashMap Name Bool := {}
  /-- original local variables whose type changed -/
  changed : Std.HashSet FVarId := {}

structure Context where
  cfg : Config := {}
  /-- the original parameters of the declaration -/
  params : Array Expr := #[]
  /-- new counterparts of the original variables -/
  map : Std.HashMap FVarId Expr := {}
  /-- where the new binders live: the new parameters -/
  baseLCtx : LocalContext := {}
  baseInsts : LocalInstances := #[]
  /-- generalized declarations to go through -/
  links : NameMap Link := {}
  /-- the instances assumed on a replaced type, as variables -/
  bundle : Array Expr := #[]
  /-- original locals in scope below the parameters -/
  locals : Array Expr := #[]

abbrev GenM := ReaderT Context (StateRefT State MetaM)

/-- A theorem Lean or a tactic made on the side; it is unfolded rather than turned into a
hypothesis. -/
def isAuxTheorem (env : Environment) (n : Name) : Bool :=
  let u := (privateToUserName? n).getD n
  (u.isInternal || u.hasMacroScopes || match u with
    | .str _ s => ["_proof_", "proof_", "_simp_", "_aux_"].any fun p => (s.splitOn p).length > 1
    | _ => false) &&
  match env.find? n with
  | some (.thmInfo _) => true
  | _ => false

/-- Lemmas that only carry a computation. A sub-proof under one of these is not split. -/
def isPlumbing (n : Name) : Bool :=
  [``of_decide_eq_true, ``of_decide_eq_false, ``Nat.le_of_ble_eq_true, ``of_eq_true, ``eq_true,
   ``eq_false, ``eq_false', ``Eq.mpr, ``Eq.mp, ``id, ``congrArg, ``congrFun, ``congrFun', ``congr, ``Eq.trans,
   ``of_eq_false, ``Eq.symm, ``eq_self, ``eq_true_of_decide, ``eq_false_of_decide, ``iff_of_eq, ``propext].contains n ||
  [`Lean.Omega, `Lean.Grind, `Mathlib.Meta, `Mathlib.Tactic, `Linarith, `Nat.Linear, `Int.Linear, `Lean.RArith,
   `Lean.Meta, `Int.OfNat].any (·.isPrefixOf n)

def constMentions (e : Expr) (p : Name → Bool) : Bool :=
  e.getUsedConstants.any p

/-- Run `k` with the new binders in the local context. They are made deep inside the walk and used
everywhere, so they are kept in the state and put into the context when it is needed. -/
def withEntries {α : Type} (k : GenM α) : GenM α := do
  let lctx := (← get).entries.foldl (init := ← getLCtx) fun l e =>
    if l.contains e.var.fvarId! then l else l.mkLocalDecl e.var.fvarId! e.name e.type
  withLCtx lctx (← getLocalInstances) k

def inferT (e : Expr) : GenM Expr := do withEntries (do instantiateMVars (← inferType e))
def whnfT (e : Expr) : GenM Expr := withEntries (whnf e)

/-- Does the type of a constant mention the head of an entry? -/
def touches (n : Name) : GenM Bool := do
  if let some b := (← get).touchCache[n]? then return b
  let env ← getEnv
  let some ci := env.find? n | return false
  let heads := (← get).heads
  let links := (← read).links
  let hit (c : Name) : Bool := heads.contains c || links.contains c
  let mut b := links.contains n || constMentions ci.type hit
  if !b && isAuxTheorem env n then
    if let some v := ci.value? (allowOpaque := true) then
      -- made on the side: what matters is what it is made of
      for c in v.getUsedConstants do
        if hit c then b := true; break
        if c == n then continue
        if ← touches' c hit then b := true; break
  modify fun s => { s with touchCache := s.touchCache.insert n b }
  return b
where
  touches' (c : Name) (hit : Name → Bool) : GenM Bool := do
    if let some b := (← get).touchCache[c]? then return b
    let some ci := (← getEnv).find? c | return false
    return constMentions ci.type hit

/-- Does the walk have anything to do in `e`? -/
partial def needs (e : Expr) : GenM Bool := do
  match e with
  | .bvar _ | .sort _ | .lit _ | .mvar _ => return false
  | .fvar f => return (← get).changed.contains f
  | .const n _ => return (← get).heads.contains n || (← touches n)
  | _ =>
    if let some b := (← get).needsCache[e]? then return b
    let b ← match e with
      | .app f a => needs f <||> needs a
      | .lam _ t b _ | .forallE _ t b _ => needs t <||> needs b
      | .letE _ t v b _ => needs t <||> needs v <||> needs b
      | .mdata _ b | .proj _ _ b => needs b
      | _ => pure false
    modify fun s => { s with needsCache := s.needsCache.insert e b }
    return b

/-- Definitional equality on a small budget of its own; running out counts as "no". -/
def cheapDefEq (a b : Expr) (t : TransparencyMode := .default) : GenM Bool := do
  if a == b then return true
  let hb := (← read).cfg.checkHeartbeats
  let act : MetaM Bool := withCurrHeartbeats <|
    withTheReader Core.Context (fun c => { c with maxHeartbeats := hb * 1000 }) <|
      withTransparency t <| withNewMCtxDepth (isDefEq a b)
  tryCatchRuntimeEx (withEntries act) fun _ => pure false

/-- Is `p` (an application of a constant, without local variables below the parameters) one of the
entries, up to instances? -/
def matchPrefix (p : Expr) : GenM (Option Expr) := do
  let .const c _ := p.getAppFn | return none
  let s ← get
  let some cands := s.heads[c]? | return none
  let n := p.getAppNumArgs
  unless cands.any (·.1 == n) do return none
  if let some r := s.prefixCache[p]? then return r.map (s.entries[·]!.var)
  let mut found : Option Nat := none
  for (k, i) in cands do
    if k != n then continue
    if ← cheapDefEq s.entries[i]!.orig p .instances then found := some i; break
  modify fun s => { s with prefixCache := s.prefixCache.insert p found }
  return found.map (s.entries[·]!.var)

/-- Types, functions and bundled maps: what a statement is about, rather than its elements. -/
def isMapType (t : Expr) : MetaM Bool := do
  let t ← whnfR t
  if t.isSort || t.isForall then return true
  unless (← getEnv).contains `DFunLike do return false
  try
    let u ← mkFreshLevelMVar
    let v ← mkFreshLevelMVar
    let α ← mkFreshExprMVar (mkSort u)
    let β ← mkFreshExprMVar (← mkArrow α (mkSort v))
    return (← synthInstance? (mkAppN (mkConst `DFunLike [← getLevel t, u, v]) #[t, α, β])).isSome
  catch _ => return false

/-- The variables a sub-proof's hypothesis is stated for: the locals below the parameters, and the
parameters that are elements or hypotheses. Types, instances and functions stay fixed, and so does
what a replaced constant depends on. -/
def stepVars : GenM (Array Expr) := do
  let ctx ← read
  let origs := (← get).entries.filterMap fun e => if e.kind.isProof then none else some e.orig
  let ps ← ctx.params.filterM fun x => do
    let d ← x.fvarId!.getDecl
    if origs.any (·.containsFVar x.fvarId!) then return false
    if d.binderInfo.isInstImplicit then return false
    if ← isProp d.type then return true
    let t ← whnfR d.type
    if (← isClass? t).isSome || (← isMapType t) then return false
    -- a parameter that a fixed parameter depends on stays fixed too
    return !(← ctx.params.anyM fun y => do
      let dy ← y.fvarId!.getDecl
      if !dy.type.containsFVar x.fvarId! then return false
      if dy.binderInfo.isInstImplicit then return true
      if ← isProp dy.type then return false
      isMapType dy.type)
  return ps ++ ctx.locals

/-- The variables of `e` among `stepVars`, with those their types use, in context order. -/
def localsOf (e : Expr) : GenM (Array Expr) := do
  let ls ← stepVars
  let mut need : Std.HashSet FVarId := {}
  let mut todo := #[e]
  while !todo.isEmpty do
    let x := todo.back!
    todo := todo.pop
    for f in (collectFVars {} (← instantiateMVars x)).fvarIds do
      if need.contains f then continue
      if ls.any (·.fvarId! == f) then
        need := need.insert f
        let d ← f.getDecl
        todo := todo.push d.type
        if let some v := d.value? then todo := todo.push v
  return ls.filter fun x => need.contains x.fvarId!

def lookupLocal (x : Expr) : GenM Expr := do
  return (← read).map.getD x.fvarId! x

def mismatch {α : Type} (msg : MessageData) : GenM α := withEntries do
  throwError m!"generalization stuck: {msg}"

/-- A readable name for a binder that stands for a constant. -/
def baseName (n : Name) : String :=
  match (privateToUserName? n).getD n with
  | .str _ s => if s.startsWith "_" then "step" else s
  | _ => "x"

def opNames : List (Name × String) :=
  [(``HAdd.hAdd, "add"), (``HMul.hMul, "mul"), (``HSub.hSub, "sub"), (``HDiv.hDiv, "div"),
   (``HPow.hPow, "pow"), (``HSMul.hSMul, "smul"), (``Neg.neg, "neg"), (``LE.le, "le"), (``LT.lt, "lt"),
   (``Membership.mem, "mem"), (``HMod.hMod, "mod"), (``Dvd.dvd, "dvd")]

/-- A name for what stands for `e`. -/
partial def entryName (e : Expr) (kind : Kind) : MetaM Name := do
  let e := e.eta
  let head := e.getAppFn
  let s ← match head with
    | .const n _ =>
      if let some s := opNames.lookup n then pure s
      else if n == ``OfNat.ofNat then
        pure <| match e.getAppArgs[1]?.bind Expr.rawNatLit? with
          | some 0 => "zero"
          | some 1 => "one"
          | _ => "n"
      else if n == `DFunLike.coe then
        match e.getAppArgs.back? with
        | some a => if a.getAppFn.isConst then return ← entryName a kind else pure "f"
        | none => pure "f"
      else pure (baseName n)
    | .lam .. => match e.getLambdaBody.getAppFn with
      | .const n _ => pure (baseName n)
      | _ => pure "h"
    | _ => pure "f"
  let isType := (← inferType e).isSort
  let s := if kind.isProof then "h_" ++ s
    else if kind == .inst then "inst"
    else if isType then "A" else s.decapitalize
  return Name.mkSimple s

/-- Register a new binder of type `type` (over the new parameters). -/
def addEntry (orig type : Expr) (kind : Kind) (name? : Option Name := none) : GenM Expr := do
  let type ← instantiateMVars type
  let ctx ← read
  -- a new binder can mention the new parameters and the other new binders, nothing else
  let known := (← get).entries.map (·.var.fvarId!) ++ ctx.params.map fun x => (ctx.map.getD x.fvarId! x).fvarId!
  if type.hasAnyFVar fun f => !known.contains f then
    mismatch m!"{type} depends on a local variable"
  let base ← match name? with
    | some n => pure n
    | none => entryName orig kind
  -- a hypothesis that is already there
  if kind.isProof then
    for e in (← get).entries do
      if e.kind.isProof && e.type == type then
        return e.var
  let used := (← get).entries.map (·.name) ++ ctx.baseLCtx.foldl (init := #[]) fun a d => a.push d.userName
  let mut name := base
  let mut i := 1
  while kind != .inst && used.contains name do
    i := i + 1
    name := base.appendAfter (if kind.isProof then s!"_{i}" else s!"{i}")
  let var := Expr.fvar (← mkFreshFVarId)
  let idx := (← get).entries.size
  modify fun s => { s with
    entries := s.entries.push { orig, var, name, type, kind }
    byOrig := if kind == .step then s.byOrig else s.byOrig.insert orig var }
  -- data entries are looked for from now on
  unless kind.isProof do
    if let .const c _ := orig.getAppFn then
      modify fun s => { s with
        heads := s.heads.insert c ((s.heads.getD c #[]).push (orig.getAppNumArgs, idx))
        prefixCache := {}, needsCache := {}, touchCache := {} }
  return var

/-- `∀ xs, a = b` (or `↔`, `HEq`) that holds by unfolding. -/
def provedByRfl (type : Expr) : GenM (Option Expr) := do
  let ctx ← read
  let act : GenM (Option Expr) := forallTelescope type fun xs t => do
    match t.getAppFnArgs with
    | (``Eq, #[_, a, b]) =>
      if ← cheapDefEq a b then return some (← mkLambdaFVars xs (← mkEqRefl a)) else return none
    | (``Iff, #[a, b]) =>
      if ← cheapDefEq a b then return some (← mkLambdaFVars xs (mkApp (mkConst ``Iff.refl) a)) else return none
    | _ => return none
  try withLCtx ctx.baseLCtx ctx.baseInsts (withEntries act) catch _ => return none

/-- Which arguments of a constant are filled in when its statement becomes a hypothesis: types,
instances and functions that use only the declaration's parameters. -/
def fillMask (n : Name) (args : Array Expr) : GenM (Array Bool) := do
  let locals := (← read).locals
  let ci ← getConstInfo n
  let mut ty := ci.type
  let mut mask := #[]
  -- an argument is filled in only if the arguments its type depends on are too
  let mut free : Std.HashSet Nat := {}
  for i in [0:args.size] do
    let .forallE _ d b bi := ty | break
    let a := args[i]!
    let closed := !a.hasLooseBVars && !locals.any fun x => a.containsFVar x.fvarId!
    let dependsOnFree := (List.range i).any fun j => free.contains j && d.hasLooseBVar (i - 1 - j)
    let fill ← if !closed || dependsOnFree then pure false
      else if bi.isInstImplicit then pure true
      else do
        let t ← whnfR (← inferType a)
        if (← isClass? t).isSome then pure true
        else if ← isProp t then pure false else isMapType t
    unless fill do free := free.insert i
    mask := mask.push fill
    ty := b
  return mask

/-- Does the statement of `n` mention an entry by itself, not only through its filled arguments? -/
def intrinsic (n : Name) (us : List Level) (args : Array Expr) (mask : Array Bool) : GenM Bool := do
  let heads := (← get).heads
  let ci ← getConstInfo n
  let ty := ci.instantiateTypeLevelParams us
  let links := (← read).links
  if constMentions ty links.contains then return true
  unless constMentions ty heads.contains do return false
  go 0 ty #[] #[]
where
  go (i : Nat) (ty : Expr) (olds news : Array Expr) : GenM Bool := do
    if h : i < mask.size then
      let .forallE nm d b bi := ty | visitAll ty olds news
      if ← visitAll d olds news then return true
      withLocalDecl nm bi d fun x =>
        if mask[i] then go (i + 1) (b.instantiate1 x) (olds.push x) (news.push args[i]!)
        else go (i + 1) (b.instantiate1 x) olds news
    else visitAll ty olds news
  termination_by mask.size - i
  visitAll (e : Expr) (olds news : Array Expr) : GenM Bool := do
    let heads := (← get).heads
    let hits := collect heads e #[]
    for h in hits do
      if (← matchPrefix (h.replaceFVars olds news)).isSome then return true
    return false
  /-- closed prefixes of applications whose head is an entry's -/
  collect (heads : Std.HashMap Name (Array (Nat × Nat))) (e : Expr) (acc : Array Expr) : Array Expr :=
    let acc := match e.getAppFn with
      | .const c _ => match heads[c]? with
        | some cs => cs.foldl (init := acc) fun acc (k, _) =>
          if e.getAppNumArgs == k && !e.hasLooseBVars && !acc.contains e then acc.push e else acc
        | none => acc
      | _ => acc
    match e with
    | .app f a => collect heads a (collect heads f acc)
    | .lam _ t b _ | .forallE _ t b _ => collect heads b (collect heads t acc)
    | .letE _ t v b _ => collect heads b (collect heads v (collect heads t acc))
    | .mdata _ b | .proj _ _ b => collect heads b acc
    | _ => acc

def withMap {α : Type} (x x' : Expr) (k : GenM α) : GenM α := do
  if x != x' then modify fun s => { s with changed := s.changed.insert x.fvarId! }
  withReader (fun c => { c with map := c.map.insert x.fvarId! x', locals := c.locals.push x }) k

def isProofTerm (e : Expr) : GenM Bool := do
  try isProof e catch _ => return false

/-- Run `k` with the instances assumed on the replaced types, and no others on them. -/
def withBundleInsts {α : Type} (k : GenM α) : GenM α := do
  let ctx ← read
  let vars := (← get).entries.map (·.var)
  -- instances among the parameters that are about a replaced type are left out
  let base ← ctx.baseInsts.filterM fun i => do
    let t ← withLCtx ctx.baseLCtx ctx.baseInsts (inferT i.fvar)
    return !vars.any fun v => t.containsFVar v.fvarId!
  withLCtx ctx.baseLCtx base <| withEntries do
    let insts ← ctx.bundle.mapM fun v => do
      let some c ← isClass? (← inferType v) | throwError "not an instance"
      return ({ className := c, fvar := v } : LocalInstance)
    withLCtx (← getLCtx) (base ++ insts) k

/-- An instance of the class `ty` from the ones assumed on the replaced type. -/
def fromBundle (ty : Expr) : GenM (Option Expr) := do
  if (← read).bundle.isEmpty then return none
  if let some r := (← get).instCache[ty]? then return r
  let r ← tryCatchRuntimeEx (withBundleInsts do (← synthInstance? ty).mapM (instantiateMVars ·)) fun _ => pure none
  modify fun s => { s with instCache := s.instCache.insert ty r }
  return r

/-- Does `e` use only the declaration's parameters? -/
def closedOverParams (e : Expr) : GenM Bool := do
  return !e.hasLooseBVars && !(← read).locals.any fun x => e.containsFVar x.fvarId!

mutual

/-- Rebuild `e`. -/
partial def conv (e : Expr) : GenM Expr := do
  unless ← needs e do return e
  if !(← read).bundle.isEmpty && (e.isApp || e.isConst) then
    if ← closedOverParams e then
      let t ← inferType e
      if (← isClass? t).isSome then
        if let some i ← fromBundle (← instantiateMVars (← conv t)) then return i
  match e with
  | .fvar _ => lookupLocal e
  | .mdata _ b => conv b
  | .forallE n t b bi =>
    let t' ← conv t
    withLocalDecl n bi t fun x => do
      if t' == t then withMap x x do mkForallFVars #[x] (← conv (b.instantiate1 x))
      else withEntries <| withLocalDecl n bi t' fun x' => withMap x x' do mkForallFVars #[x'] (← conv (b.instantiate1 x))
  | .lam n t b bi =>
    let t' ← conv t
    withLocalDecl n bi t fun x => do
      if t' == t then withMap x x do mkLambdaFVars #[x] (← conv (b.instantiate1 x))
      else withEntries <| withLocalDecl n bi t' fun x' => withMap x x' do mkLambdaFVars #[x'] (← conv (b.instantiate1 x))
  | .letE n t v b nd =>
    let t' ← conv t
    let v' ← convAt v t'
    withLetDecl n t v (nondep := nd) fun x => do
      if t' == t && v' == v then withMap x x do mkLetFVars #[x] (← conv (b.instantiate1 x)) (usedLetOnly := false) (generalizeNondepLet := false)
      else withEntries <| withLetDecl n t' v' (nondep := nd) fun x' => withMap x x' do
        mkLetFVars #[x'] (← conv (b.instantiate1 x)) (usedLetOnly := false) (generalizeNondepLet := false)
  | .proj s i b =>
    -- a structure that has a general version: go on with the function for the field
    if let some f := (getStructureFields (← getEnv) s)[i]? then
      if let some p := getProjFnForField? (← getEnv) s f then
        if (← read).links.contains p then
          let t ← whnf (← inferType b)
          return ← conv (mkApp (mkAppN (.const p t.getAppFn.constLevels!) t.getAppArgs) b)
    let b' ← conv b
    let t ← whnfT (← inferT b')
    unless t.getAppFn.isConstOf s do mismatch m!"a field of {s}"
    return .proj s i b'
  | .const .. | .app .. => convApp e
  | _ => return e

/-- Rebuild a term that must have type `ty` (a new type). For a proof that does not fit, the proof
becomes a hypothesis, unless `whole` asks to report the misfit to the caller. -/
partial def convAt (e ty : Expr) (whole : Bool := false) : GenM Expr := do
  let isP ← isProofTerm e
  -- below binders, the hypothesis is about the body
  if isP && !whole then
    if let .mdata _ b := e then return ← convAt b ty whole
    if let .lam n t b bi := e then
      if ← needs e then
        let ty' ← if ty.isForall then pure ty else whnfT ty
        if let .forallE _ d r _ := ty' then
          return ← withLocalDecl n bi t fun x => do
            if d == t then withMap x x do mkLambdaFVars #[x] (← convAt (b.instantiate1 x) (r.instantiate1 x))
            else withEntries <| withLocalDecl n bi d fun x' => withMap x x' do
              mkLambdaFVars #[x'] (← convAt (b.instantiate1 x) (r.instantiate1 x'))
    if let .letE n t v b nd := e then
      if ← needs e then
        let r? ← try
            let t' ← conv t
            let v' ← convAt v t'
            some <$> withLetDecl n t v (nondep := nd) fun x =>
              withEntries <| withLetDecl n t' v' (nondep := nd) fun x' => withMap x x' do
                mkLetFVars #[x'] (← convAt (b.instantiate1 x) ty) (usedLetOnly := false) (generalizeNondepLet := false)
          catch ex => if ex.isRuntime then throw ex else pure none
        if let some r := r? then return r
  try
    let e' ← conv e
    unless ← cheapDefEq (← inferT e') ty do mismatch m!"{indentExpr (← inferT e')}\nis not{indentExpr ty}"
    return e'
  catch ex =>
    if ex.isRuntime then throw ex
    -- an instance whose type is written in another way than the target
    if ← closedOverParams e then
      if ← withEntries (return (← isClass? ty).isSome) then
        return ← instHyp e ty
    if whole || !isP then throw ex
    trace[paclib.gen] "step {ty}\nbecause {ex.toMessageData}"
    stepHyp e ty

/-- An instance `e` over the parameters that does not fit its place, which wants the class `ty`: one from
the bundle, or a new one. -/
partial def instHyp (e ty : Expr) : GenM Expr := do
  let ty ← instantiateMVars ty
  if let some i ← fromBundle ty then return i
  for x in (← get).entries do
    if x.kind == .inst && x.type == ty then return x.var
  addEntry e ty .inst

/-- The sub-proof `e` of `ty` becomes a hypothesis, over the locals it uses. -/
partial def stepHyp (e ty : Expr) : GenM Expr := do
  let ty ← instantiateMVars ty
  let ctx ← read
  if ← closedOverParams e then
    if ← withEntries (return (← isClass? (← whnfR ty)).isSome) then return ← instHyp e ty
  -- locals of the proof, and those of the new type
  let mut xs ← localsOf e
  let vars ← stepVars
  let back := vars.filter fun x => !xs.contains x && ty.containsFVar (ctx.map.getD x.fvarId! x).fvarId!
  if !back.isEmpty then
    let mut all := xs
    for b in back do
      for y in (← localsOf b) do unless all.contains y do all := all.push y
    xs := vars.filter all.contains
  -- hypotheses among them that the type does not need stay: the proof uses them
  let xs' ← xs.mapM lookupLocal
  let tyC ← instantiateMVars (← withEntries (mkForallFVars xs' ty (usedLetOnly := false)))
  let origC ← mkLambdaFVars xs e (usedLetOnly := false)
  let isLet ← xs.mapM fun x => return (← x.fvarId!.getDecl).isLet
  let args := (xs'.zip isLet).filterMap fun (x, l) => if l then none else some x
  let entries := (← get).entries
  if !tyC.hasAnyFVar (fun f => entries.any (·.var.fvarId! == f) || ctx.params.any fun x =>
      (ctx.map.getD x.fvarId! x).fvarId! == f && !(ctx.map.getD x.fvarId! x) == x) then
    -- it is not about anything new: the old proof will do
    return (origC.replaceFVars ctx.params (ctx.params.map fun x => ctx.map.getD x.fvarId! x)).beta args
  let v ← if let some p ← provedByRfl tyC then pure p else addEntry origC tyC .step
  -- `let`s among the locals are part of the type; they are not arguments
  return mkAppN v args

partial def convApp (e : Expr) : GenM Expr := do
  let f := e.getAppFn
  let args := e.getAppArgs
  match f with
  | .const n us =>
    let env ← getEnv
    -- an entry
    if let some cs := (← get).heads[n]? then
      for (k, _) in cs do
        if k ≤ args.size then
          let p := mkAppN f (args.extract 0 k)
          let ls := (← read).locals
          if !p.hasLooseBVars && !ls.any fun x => p.containsFVar x.fvarId! then
            if let some v ← matchPrefix p then return ← convArgs v (args.extract k args.size) false
    if let some l := (← read).links.find? n then
      return ← conv ((l.term.instantiateLevelParams l.levelParams us).beta args)
    let ctx ← read
    let inline := ctx.cfg.inline && match env.find? n with
      | some (.thmInfo v) => constMentions v.type ctx.links.contains
      | _ => false
    if inline || isAuxTheorem env n then
      let ci ← getConstInfo n
      return ← conv ((ci.instantiateValueLevelParams! us (allowOpaque := true)).beta args)
    -- a constant about an entry
    if ← (touches n <||> pure (← read).cfg.ops) then
      let mask ← fillMask n args
      let isInstArg (a : Expr) : GenM Bool := do
        unless ← needs a do return false
        -- an instance that belongs to a replaced type: its class changes
        let t ← inferType a
        unless (← isClass? t).isSome do return false
        try return (← conv t) != t catch ex => if ex.isRuntime then throw ex else return true
      let opsHit ← if (← read).cfg.ops && !(← isInstance n) then
          (Array.range mask.size).anyM fun i => pure mask[i]! <&&> isInstArg args[i]!
        else pure false
      if opsHit || (← intrinsic n us args mask) then
        return ← unitEntry n us args mask
    convArgs f args (isPlumbing n)
  | .lam .. =>
    if args.isEmpty then conv f else
      -- `(fun h => b) v` is a `have`
      convArgs (← conv f) args false
  | .mdata _ b => conv (mkAppN b args)
  | _ => convArgs (← conv f) args false

/-- Apply a rebuilt function to rebuilt arguments, checking each one. -/
partial def convArgs (f' : Expr) (args : Array Expr) (plumbing : Bool) : GenM Expr := do
  let mut r := f'
  let mut ty ← inferT f'
  let mut unchanged := f'.isConst
  for a in args do
    unless ty.isForall do ty ← whnfT ty
    let .forallE _ d b _ := ty | mismatch m!"{r} is no longer a function"
    let a' ← if unchanged && !(← needs a) then pure a else convAt a d.headBeta plumbing
    if a' != a then unchanged := false
    r := mkApp r a'
    ty := b.instantiate1 a'
  return r.headBeta

/-- The constant `n`, with the arguments in `mask` filled in, becomes a new binder. -/
partial def unitEntry (n : Name) (us : List Level) (args : Array Expr) (mask : Array Bool) : GenM Expr := do
  let ci ← getConstInfo n
  let f := mkConst n us
  -- trailing arguments after the last filled one stay as arguments; the ones between go under `∀`
  let last := (List.range mask.size).foldl (fun l i => if mask[i]! then i + 1 else l) 0
  let mk : GenM (Expr × Expr) := do
    let rec go (i : Nat) (ty : Expr) (xs as : Array Expr) : GenM (Expr × Expr) := do
      if i < last then
        let ty ← if ty.isForall then pure ty else whnf ty
        let .forallE nm d b bi := ty | throwError "arity"
        if mask[i]! then go (i + 1) (b.instantiate1 args[i]!) xs (as.push args[i]!)
        else withLocalDecl nm bi d.headBeta fun x => go (i + 1) (b.instantiate1 x) (xs.push x) (as.push x)
      else
        let o ← mkLambdaFVars xs (mkAppN f as)
        let t ← mkForallFVars xs ty
        return (o, t)
    go 0 (ci.instantiateTypeLevelParams us) #[] #[]
  let (orig, ty) ← mk
  let rest := (Array.range args.size).filterMap fun i =>
    if i < last && mask[i]! then none else some args[i]!
  if let some v := (← get).byOrig[orig]? then return ← convArgs v rest false
  let ty ← Core.betaReduce (← instantiateMVars ty)
  let isP := ci.isTheorem || (← isProp ty)
  let ctx ← read
  -- the type is over the parameters only
  let ty' ← withReader (fun c => { c with locals := #[] }) (conv ty)
  let ty' ← instantiateMVars ty'
  if ctx.locals.any fun x => ty'.containsFVar x.fvarId! then mismatch m!"{n} depends on a local variable"
  let v ← if isP then
      if let some p ← provedByRfl ty' then pure p else addEntry orig ty' .lemma
    else do
      let k := if ← withEntries (return (← isClass? ty').isSome) then Kind.inst else .data
      addEntry orig ty' k
  convArgs v rest false

end

end Paclib.Gen
