import Paclib.Tactic.IR.FromExpr

/-!
# The `have`/`show` normal form (SPEC §5.3, milestone M1a)

Given an elaborated proof term (with tactic-leaf markers already in place), compute

```
fun params =>
  have h₁ : T₁ := P₁
  have h₂ : T₂ := P₂
  …
  show Goal from P
```

1. **Hoist.** Every proof subterm in an explicit argument position is a candidate. Its scope is
   the innermost binder (of a `fun` chain or a `have`/`let`) that it depends on, directly or
   through types; a `have` for it is placed right after that binder, i.e. as far out as possible.
2. **Share.** Candidates are compared up to α-equivalence (`Expr` equality; binders inside the
   proof get content-derived free variables, so equal subterms in different places get equal
   keys). In the default `cse` mode a candidate becomes a `have` when
   `uses × size > size + size(type) + haveCost`, with `size` the IR node count. Uses inside a
   larger shared candidate are counted once.
3. **Flatten.** With `--flatten full`, every candidate that is not an *abstraction* also becomes
   a `have`, so each `have` is one pattern applied to abstractions (SPEC G1). Abstractions are
   hypotheses, constants, tactic leaves, projections of abstractions, and lemmas applied to
   non-proof arguments only. `fun` arguments stay in place (they are pattern holes with binders),
   and so do the pieces of a `rw` chain (`Eq.mpr (congrArg …) _`, printed back as `rw`).
4. **Order.** `have`s of one scope are emitted in post-order of first occurrence, which is a
   topological order; the top-level body becomes `show Goal from …`.

Only proofs are touched (types, motives and data are left alone), so by proof irrelevance the
result proves the same statement. It is still only trusted after the round trip.
-/

namespace Paclib

open Lean Meta

inductive Flatten where
  /-- `have`s only for shared sub-proofs (SPEC §5.3 as written). The default. -/
  | cse
  /-- Also a `have` for every nested proof that is not an abstraction (SPEC G1). -/
  | full
  deriving Repr, BEq, Inhabited

def Flatten.ofString? : String → Option Flatten
  | "cse" => some .cse
  | "full" => some .full
  | _ => none

instance : ToString Flatten := ⟨fun | .cse => "cse" | .full => "full"⟩

structure NFConfig where
  flatten : Flatten := .cse
  /-- Cost of a `have` beyond its value and type (keyword and name), in IR nodes. -/
  haveCost : Nat := 2

structure NFStats where
  haves : Nat := 0
  /-- `have`s introduced because the sub-proof is shared (used more than once). -/
  shared : Nat := 0
  deriving Inhabited

namespace NF

structure Cand where
  e : Expr
  count : Nat := 0
  /-- Post-order index of the first complete visit: children come before parents. -/
  order : Nat := 0
  /-- The scope it belongs to (the last binder of a `fun` chain or a `let`), `none` for the top. -/
  scope : Option FVarId := none
  size : Nat := 0
  type : Expr := default
  typeSize : Nat := 0
  isLam : Bool := false
  atomic : Bool := false
  deriving Inhabited

structure State where
  cands : Std.HashMap Expr Cand := {}
  next : Nat := 0
  /-- For each binder free variable: its scope and the scope's nesting depth. -/
  scopeOf : Std.HashMap FVarId (FVarId × Nat) := {}
  /-- Declarations of all binders opened in pass 1, outermost first. -/
  decls : Array LocalDecl := #[]

abbrev M := StateRefT State MetaM

/-- Content-derived free variable for binder `i` of the binder chain at `node`. Equal subterms get
equal binders, which makes candidate keys comparable across occurrences and across passes. -/
def binderFVarId (node : Expr) (i : Nat) : FVarId :=
  ⟨Name.mkNum (Name.mkNum `_paclib_nf node.hash.toNat) i⟩

section
variable {n : Type → Type} [Monad n] [MonadControlT MetaM n] [MonadLiftT MetaM n]

/-- Open the `fun` chain at `e` with content-derived free variables. -/
def withChain {α : Type} (e : Expr) (k : Array Expr → Expr → n α) : n α := do
  let rec go (i : Nat) (xs : Array Expr) (b : Expr) : n α := do
    match b with
    | .lam nm t body bi =>
      let fv := binderFVarId e i
      let t := t.instantiateRev xs
      let lctx := (← (getLCtx : MetaM _)).mkLocalDecl fv nm t bi
      withLCtx lctx (← (getLocalInstances : MetaM _)) (go (i + 1) (xs.push (.fvar fv)) body)
    | _ => k xs (b.instantiateRev xs)
  go 0 #[] e

/-- Open the `let`/`have` at `e` with a content-derived free variable. -/
def withLet {α : Type} (e : Expr) (k : Expr → Expr → n α) : n α := do
  let .letE nm t v b nondep := e | (throwError "paclib: withLet on a non-let" : MetaM α)
  let fv := binderFVarId e 0
  let lctx := (← (getLCtx : MetaM _)).mkLetDecl fv nm t v nondep
  withLCtx lctx (← (getLocalInstances : MetaM _)) (k (.fvar fv) (b.instantiate1 (.fvar fv)))

end

def enterScope (xs : Array Expr) (depth : Nat) : M Unit := do
  let some last := xs.back? | return
  let mut ds := #[]
  for x in xs do ds := ds.push (← x.fvarId!.getDecl)
  let s ← get
  let mut m := s.scopeOf
  for x in xs do m := m.insert x.fvarId! (last.fvarId!, depth)
  set { s with scopeOf := m, decls := s.decls ++ ds }

/-- The current local context extended with every binder opened in pass 1. -/
def globalLCtx : M LocalContext := do
  let mut lctx ← getLCtx
  for d in (← get).decls do
    if !lctx.contains d.fvarId then
      lctx := match d with
        | .cdecl _ fv n t bi k => lctx.mkLocalDecl fv n t bi k
        | .ldecl _ fv n t v nd k => lctx.mkLetDecl fv n t v nd k
  return lctx

/-- Explicit argument positions of `f args` (all positions for eliminators). -/
def explicitMask (f : Expr) (args : Array Expr) : MetaM (Array Bool) := do
  if let .const n _ := f then
    if keepAllArgs (← getEnv) n then return args.map fun _ => true
  let infos ← try pure (← getFunInfoNArgs f args.size).paramInfo catch _ => pure #[]
  return (List.range args.size).toArray.map fun j =>
    (infos[j]?.map (·.binderInfo.isExplicit)).getD true

def isMarker (e : Expr) : Bool :=
  e.getAppFn.isConstOf tacLeafName

/-- `Eq.mpr h rest` where `h` is `id (congrArg motive step)` or `congrArg motive step`. -/
def rwShape? (e : Expr) : Option (Expr × Expr) :=
  if e.isAppOfArity ``Eq.mpr 4 then
    let h := e.getArg! 2
    let h' := if h.isAppOfArity ``id 2 then h.getArg! 1 else h
    if h'.isAppOfArity ``congrArg 6 then some (h, e.getArg! 3) else none
  else none

/-- Position of the rewrite proof inside a `rw` step `[id] (congrArg motive step)`: the path
is (wrapped in `id`?, inner `Eq.symm`/`propext` argument index if any). -/
def rwTarget (h : Expr) : Expr :=
  let h' := if h.isAppOfArity ``id 2 then h.getArg! 1 else h
  let s := h'.getArg! 5
  if s.isAppOfArity ``Eq.symm 4 then s.getArg! 3
  else if s.isAppOfArity ``propext 3 then s.getArg! 2
  else s

def updArg (e : Expr) (i : Nat) (v : Expr) : Expr :=
  mkAppN e.getAppFn (e.getAppArgs.set! i v)

/-- Rebuild a `rw` step with a new rewrite proof. -/
def rwRebuild (h : Expr) (newTarget : Expr) : Expr :=
  let rebuildInner (h' : Expr) : Expr :=
    let s := h'.getArg! 5
    let s' :=
      if s.isAppOfArity ``Eq.symm 4 then updArg s 3 newTarget
      else if s.isAppOfArity ``propext 3 then updArg s 2 newTarget
      else newTarget
    updArg h' 5 s'
  if h.isAppOfArity ``id 2 then updArg h 1 (rebuildInner (h.getArg! 1)) else rebuildInner h

/-- Is `e` an abstraction (SPEC §2): a hypothesis, constant or tactic leaf, a projection of an
abstraction, or a function applied to non-proof arguments only? -/
partial def isAtomic (e : Expr) : MetaM Bool := do
  let e := e.consumeMData
  if e.isFVar || e.isConst || e.isLit || e.isSort || isMarker e then return true
  unless e.isApp do return false
  let f := e.getAppFn
  let args := e.getAppArgs
  if let .const c _ := f then
    if let some info := (← getEnv).getProjectionFnInfo? c then
      if args.size == info.numParams + 1 then return ← isAtomic args[info.numParams]!
  unless f.isConst || f.isFVar do return false
  let mask ← explicitMask f args
  for h : j in [0:args.size] do
    if mask[j]! then
      if ← isProof args[j] then return false
  return true

/-- Free variables `e` depends on, through its own free variables and their types, transitively. -/
partial def deps (e : Expr) : MetaM (Array FVarId) := do
  let ty ← instantiateMVars (← inferType e)
  let mut todo := (collectFVars (collectFVars {} e) ty).fvarIds
  let mut seen : Std.HashSet FVarId := {}
  while !todo.isEmpty do
    let fv := todo.back!
    todo := todo.pop
    if seen.contains fv then continue
    seen := seen.insert fv
    if let some d := (← getLCtx).find? fv then
      todo := todo ++ (collectFVars {} (← instantiateMVars d.type)).fvarIds
  return seen.toArray

def irSize (e : Expr) : MetaM Nat := do
  try return (← exprToIR e).size catch _ => return 1

/-! ### Pass 1: collect candidates -/

mutual

partial def visit (e : Expr) (depth : Nat) : M Unit := do
  match e with
  | .mdata _ b => visit b depth
  | .lam .. => withChain e fun xs body => do
      enterScope xs (depth + 1)
      visit body (depth + 1)
  | .letE _ _ v _ _ =>
    if ← isProof v then visit v depth
    withLet e fun x body => do
      enterScope #[x] (depth + 1)
      visit body (depth + 1)
  | .app .. =>
    if isMarker e then return
    if let some (h, rest) := rwShape? e then
      cand (rwTarget h) depth
      if (rwShape? rest).isSome then visit rest depth else cand rest depth
      return
    let f := e.getAppFn
    let args := e.getAppArgs
    let mask ← explicitMask f args
    for h : j in [0:args.size] do
      if mask[j]! then
        if ← isProof args[j] then cand args[j] depth
  | _ => pure ()

/-- A proof in a hoistable position: visit its children, then record it. -/
partial def cand (a : Expr) (depth : Nat) : M Unit := do
  let a := a.consumeMData
  if a.isFVar || a.isConst || isMarker a then return
  visit a depth
  let s ← get
  if let some c := s.cands[a]? then
    set { s with cands := s.cands.insert a { c with count := c.count + 1 } }
    return
  let ds ← deps a
  let mut scope : Option FVarId := none
  let mut best := 0
  for d in ds do
    if let some (sc, dp) := s.scopeOf[d]? then
      if dp > best then best := dp; scope := some sc
  let type ← instantiateMVars (← inferType a)
  let c : Cand := {
    e := a, count := 1, order := s.next, scope, size := ← irSize a, type,
    typeSize := ← irSize type, isLam := a.isLambda, atomic := ← isAtomic a }
  modify fun s => { s with cands := s.cands.insert a c, next := s.next + 1 }

end

/-! ### Choosing the `have`s -/

/-- Occurrence counts of candidates inside `e` (one visit). -/
def innerCounts (e : Expr) : M (Std.HashMap Expr Nat) := do
  let saved ← get
  set { saved with cands := ({} : Std.HashMap Expr Cand) }
  visit e 0
  let inner := (← get).cands
  set saved
  return inner.fold (init := {}) fun m k c => m.insert k c.count

def choose (cfg : NFConfig) : M (Std.HashSet Expr × Std.HashSet Expr) := do
  withLCtx (← globalLCtx) (← getLocalInstances) (chooseCore cfg)
where chooseCore (cfg : NFConfig) : M (Std.HashSet Expr × Std.HashSet Expr) := do
  let cands := (← get).cands.toArray.map (·.2)
  -- largest first, so that uses inside a shared candidate are discounted before deciding on it
  let sorted := cands.qsort (fun a b => a.size > b.size)
  let mut counts : Std.HashMap Expr Nat := cands.foldl (init := {}) fun m c => m.insert c.e c.count
  let mut shared : Std.HashSet Expr := {}
  for c in sorted do
    let n := counts[c.e]?.getD c.count
    if c.size > 1 && n ≥ 2 && n * c.size > c.size + c.typeSize + cfg.haveCost then
      shared := shared.insert c.e
      let inner ← innerCounts c.e
      for (k, m) in inner do
        if k != c.e then counts := counts.modify k (· - (n - 1) * m)
  let mut flat : Std.HashSet Expr := {}
  if cfg.flatten == .full then
    for c in cands do
      if !c.isLam && !c.atomic && !shared.contains c.e then flat := flat.insert c.e
  return (shared, flat)

/-! ### Pass 2: rebuild with `have`s -/

structure BuildCtx where
  chosen : Std.HashSet Expr
  byScope : Std.HashMap (Option FVarId) (Array Cand)
  /-- Names already used in the proof, so that `have` names stay unambiguous. -/
  taken : Std.HashSet Name

structure BuildState where
  fresh : Nat := 0
  haves : Nat := 0

abbrev BM := ReaderT BuildCtx (StateRefT BuildState M)

def subscript (n : Nat) : String :=
  (toString n).map fun c => Char.ofNat (c.toNat - '0'.toNat + 0x2080)

partial def freshHaveName : BM Name := do
  let s ← get
  set { s with fresh := s.fresh + 1 }
  let n := Name.mkSimple s!"h{subscript (s.fresh + 1)}"
  if (← read).taken.contains n then freshHaveName else return n

mutual

partial def build (e : Expr) (m : Std.HashMap Expr Expr) : BM Expr := do
  match e with
  | .mdata _ b => build b m
  | .lam .. => withChain e fun xs body => do
      let b ← scopeBody (xs.back?.map (·.fvarId!)) body m none
      return (← mkLambdaFVars xs b)
  | .letE n t v _ nondep =>
    let v' ← if ← isProof v then build v m else pure v
    withLet e fun x body => do
      let b ← scopeBody (some x.fvarId!) body m none
      return Expr.letE n t v' (Expr.abstract b #[x]) nondep
  | .app .. =>
    if isMarker e then return e
    if let some (h, rest) := rwShape? e then
      let t' ← replace (rwTarget h) m
      let rest' ← if (rwShape? rest).isSome then build rest m else replace rest m
      return updArg (updArg e 2 (rwRebuild h t')) 3 rest'
    let f := e.getAppFn
    let args := e.getAppArgs
    let mask ← explicitMask f args
    let mut args' := args
    for h : j in [0:args.size] do
      if mask[j]! then
        if ← isProof args[j] then args' := args'.set! j (← replace args[j] m)
    return mkAppN f args'
  | _ => return e

partial def replace (a : Expr) (m : Std.HashMap Expr Expr) : BM Expr := do
  let a := a.consumeMData
  if let some x := m[a]? then return x
  build a m

/-- The body of a scope: its `have`s, then the body (wrapped in `show` at the top level when the
top level has `have`s). -/
partial def scopeBody (scope : Option FVarId) (body : Expr) (m : Std.HashMap Expr Expr)
    (showType : Option Expr) : BM Expr := do
  let cs := ((← read).byScope[scope]?.getD #[]).qsort (·.order < ·.order)
  let rec go (i : Nat) (m : Std.HashMap Expr Expr) : BM Expr := do
    if h : i < cs.size then
      let c := cs[i]
      let v ← build c.e m
      let n ← freshHaveName
      modify fun s => { s with haves := s.haves + 1 }
      withLocalDeclD n c.type fun x => do
        let b ← go (i + 1) (m.insert c.e x)
        return .letE n c.type v (b.abstract #[x]) true
    else
      let b ← build body m
      -- `show Goal from` ends a `have` sequence; with no `have`s it would only repeat the goal
      return match showType with
        | some t => if cs.isEmpty then b else mkShowMarker t b
        | none => b
  go 0 m

end

partial def binderNames (e : Expr) (acc : Std.HashSet Name := {}) : Std.HashSet Name :=
  match e with
  | .lam n t b _ | .forallE n t b _ => binderNames b (binderNames t (acc.insert n))
  | .letE n t v b _ => binderNames b (binderNames v (binderNames t (acc.insert n)))
  | .app f a => binderNames a (binderNames f acc)
  | .mdata _ b => binderNames b acc
  | _ => acc

end NF

/-- Run `x` with the tactic-leaf markers declared as axiom
`Paclib.tacLeaf : (α : Prop) → Nat → α` and `Paclib.tacStep : (α : Prop) → Nat → (β : Prop) → β → α`,
so that terms containing leaves can be type-inferred. The environment change is local to `x`. -/
def withLeafAxiom {α : Type} (x : MetaM α) : MetaM α := do
  let env ← getEnv
  let prop := mkSort .zero
  let nat := mkConst ``Nat
  if !env.contains tacLeafName then
    let type := mkForall `α .default prop (mkForall `i .default nat (.bvar 1))
    addDecl (.axiomDecl { name := tacLeafName, levelParams := [], type, isUnsafe := false })
  if !env.contains tacStepName then
    let type := mkForall `α .default prop (mkForall `i .default nat
      (mkForall `β .default prop (mkForall `r .default (.bvar 0) (.bvar 3))))
    addDecl (.axiomDecl { name := tacStepName, levelParams := [], type, isUnsafe := false })
  try x finally setEnv env

open NF in
/-- The `have`/`show` normal form of the closed proof `value` of `type`, whose first `nParams`
`fun` binders are the theorem's parameters. -/
def normalForm (value type : Expr) (nParams : Nat) (cfg : NFConfig := {}) :
    MetaM (Expr × NFStats) := do
  let run : M (Expr × NFStats) := do
    -- open the parameters by hand: the top scope starts after them
    let rec params (i : Nat) (xs : Array Expr) (b ty : Expr) : M (Expr × NFStats) := do
      match i, b, ty with
      | i + 1, .lam n t body bi, .forallE _ _ tyBody _ =>
        let fv := binderFVarId value (1000000 + xs.size)
        let t := t.instantiateRev xs
        let lctx := (← getLCtx).mkLocalDecl fv n t bi
        withLCtx lctx (← getLocalInstances) (params i (xs.push (.fvar fv)) body tyBody)
      | _, b, ty =>
        let b := b.instantiateRev xs
        let goal := ty.instantiateRev xs
        visit b 0
        let (shared, flat) ← choose cfg
        let chosen := flat.fold (init := shared) fun s e => s.insert e
        let byScope := (← get).cands.fold (init := ({} : Std.HashMap (Option FVarId) (Array Cand)))
          fun m e c => if chosen.contains e then m.alter c.scope (fun a => some ((a.getD #[]).push c)) else m
        let ctx : BuildCtx := { chosen, byScope, taken := binderNames value }
        let (b', st) ← (scopeBody none b {} (some goal)).run ctx |>.run {}
        let sharedUsed := (← get).cands.fold (init := 0) fun n e _ => if shared.contains e then n + 1 else n
        return (← mkLambdaFVars xs b', { haves := st.haves, shared := sharedUsed })
    params nParams #[] value type
  run.run' {}

end Paclib
