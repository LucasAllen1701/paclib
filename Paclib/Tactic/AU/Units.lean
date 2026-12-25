import Paclib.Tactic.ProofAU

/-!
# A1, the antiunifier: units

The units the antiunifier compares (SPEC §8, A1). All of them live in one shared local context, in
which every binder of every proof is opened once:

* **theorem**: a theorem's statement with its proof;
* **step**: an H-form step `have s : T := p`, as the pair `(p, T)`. Its *closure* (the variables
  and hypotheses `p` and `T` use, closed under their types) is read off the local context when it
  is needed (`ProofAU.closureFVars`), so lifting it to `∀ Γ, T` costs nothing here. Earlier steps
  are opened as ordinary hypotheses, so a step that uses one gets it as a premise;
* **sub**: any other proof sub-term of a step or of a final line, of a size in range. These are
  the candidates for a fact that H-form did not give a step of its own (Euclid–Euler's
  `σ 1 (2 ^ k) = 2 ^ (k + 1) - 1` sits inside a rewrite).

A `have` elaborates in three ways in this Lean version, and all three are read as steps: a
non-dependent `let` (`letE … (nonDep := true)`), `letFun v (fun s => b)`, and the beta-redex
`(fun s => b) v`.
-/

namespace Paclib.AU

open Lean Meta Elab

structure AUnit where
  id : Nat
  decl : Name
  /-- `theorem`, `step` or `sub` -/
  kind : String
  /-- the step's name, for steps -/
  name : String := ""
  e : Expr
  type : Expr
  size : Nat
  /-- the free variables in scope at the unit, outermost first (for printing in source form) -/
  scope : Array FVarId := #[]
  /-- the main-chain step the unit sits in (`""`: the theorem's final lines), and which of the
  steps of that name in the theorem it is (0, 1, …) -/
  step : String := ""
  stepOcc : Nat := 0
  /-- a `calc` line: its index and the number of lines of its `calc` block (`chain`: the first
  line, with `width` lines) -/
  line : Option (Nat × Nat) := none
  width : Nat := 0
  /-- a core taken from a step's own statement (not from a sub-term of its proof) -/
  ofStep : Bool := false
deriving Inhabited

structure CollectCfg where
  minSub : Nat := 40
  maxSub : Nat := 4000

structure CollectSt where
  lctx : LocalContext := {}
  units : Array AUnit := #[]
  seen : Std.HashSet UInt64 := {}
  scope : Array FVarId := #[]
  /-- the main-chain step being walked, with its occurrence number -/
  cur : Option (String × Nat) := none
  occ : Std.HashMap String Nat := {}
  /-- the lines of the outermost `calc` blocks seen: line proof ↦ (index, number of lines) -/
  lineOf : Std.HashMap Expr (Nat × Nat) := {}
  /-- where the next pushed unit sits, when it is a `calc` line or a run of them -/
  here : Option (Nat × Nat) := none
  width : Nat := 0
  ofStep : Bool := false

abbrev CollectM := StateRefT CollectSt MetaM

def inLCtx {α : Type} (k : MetaM α) : CollectM α := do
  let lctx := (← get).lctx
  withLCtx lctx {} k

def push (decl : Name) (kind name : String) (e type : Expr) : CollectM Unit := do
  let type ← inLCtx (instantiateMVars type)
  let size := ProofAU.esize e
  -- the same fact with the same proof, twice in one theorem (a rewrite repeats its motive)
  let h := mixHash (hash decl) (mixHash (hash kind) (mixHash (hash type) (hash e)))
  if (← get).seen.contains h then return
  modify fun s => { s with seen := s.seen.insert h }
  let st ← get
  let (step, stepOcc) := st.cur.getD ("", 0)
  let line := if kind == "chain" then st.here else (st.lineOf[e]?).filter (·.2 > 0)
  let u : AUnit := { id := st.units.size, decl := decl, kind := kind, name := name, e := e,
                     type := type, size := size, scope := st.scope, step := step, stepOcc := stepOcc,
                     line := line, width := st.width, ofStep := st.ofStep }
  modify fun s => { s with units := s.units.push u }

def isPropType (t : Expr) : CollectM Bool := do
  try inLCtx (isProp t) catch _ => pure false

/-- Open a binder in the shared local context; returns the new free variable. -/
def openLocal (n : Name) (t : Expr) (bi : BinderInfo := .default) : CollectM Expr := do
  let id ← mkFreshFVarId
  modify fun s => { s with lctx := s.lctx.mkLocalDecl id n t bi, scope := s.scope.push id }
  return .fvar id

def openLet (n : Name) (t v : Expr) : CollectM Expr := do
  let id ← mkFreshFVarId
  modify fun s => { s with lctx := s.lctx.mkLetDecl id n t v, scope := s.scope.push id }
  return .fvar id

/-- Run `k`, then forget the binders it opened from the scope (they stay in the local context). -/
def inScope {α : Type} (k : CollectM α) : CollectM α := do
  let n := (← get).scope.size
  let r ← k
  modify fun s => { s with scope := s.scope.extract 0 n }
  return r

/-- Walk a main-chain step's value with the step recorded as the current one. -/
def inStep {α : Type} (n : Name) (k : CollectM α) : CollectM α := do
  if (← get).cur.isSome then return ← k
  let s := n.eraseMacroScopes.toString
  let o := (← get).occ.getD s 0
  modify fun st => { st with cur := some (s, o), occ := st.occ.insert s (o + 1) }
  let r ← k
  modify fun st => { st with cur := none }
  return r

/-- Statements that are rewriting plumbing rather than facts: an equation or `↔` between
propositions (the motive of a rewrite), a type-class instance, anything mentioning `True`. -/
def plumbing (ty : Expr) : CollectM Bool := do
  let ty := ty.consumeMData
  if (ty.find? (·.isConstOf ``True)).isSome then return true
  -- the normal forms `ring` and `norm_num` work in (`Nat.rawCast`, `Mathlib.Tactic.…`)
  if (ty.find? fun e => match e with
      | .const c _ => (c.toString.splitOn "rawCast").length > 1 || (`Mathlib.Tactic).isPrefixOf c
      | _ => false).isSome then return true
  if ty.isAppOfArity ``Iff 2 || ty.isAppOfArity ``HEq 4 then return true
  if ty.isAppOfArity ``Eq 3 then
    let α := ty.appFn!.appFn!.appArg!
    if α.isProp then return true
    -- an equation between functions (`Eq (a * ·) (b * ·)`): the inside of a `congrArg`
    if (← inLCtx (whnfR α)).isForall then return true
  return (← inLCtx (isClass? ty)).isSome

/-- The core of an equation `C[a] = C[b]`: descend while both sides apply the same function to
the same arguments but one. Returns `(a, b)` when at least one level was stripped. -/
partial def eqCore (l r : Expr) (depth : Nat := 0) : Option (Expr × Expr) :=
  let l := l.consumeMData
  let r := r.consumeMData
  let stop := if depth > 0 then some (l, r) else none
  if !l.isApp || !r.isApp then stop else
  let fl := l.getAppFn
  let fr := r.getAppFn
  let xs := l.getAppArgs
  let ys := r.getAppArgs
  if fl != fr || xs.size != ys.size then stop else
  let diff := (List.range xs.size).filter fun i => xs[i]! != ys[i]!
  match diff with
  | [i] => eqCore xs[i]! ys[i]! (depth + 1)
  | _ => stop

/-- For a step or sub-term proving `C[a] = C[b]`, a *core* unit stating `a = b`, carrying the
original proof (for its closure and lemma constants; the core is proved by a call). -/
def pushCore (decl : Name) (e ty : Expr) (ofStep := false) : CollectM Unit := do
  let ty := ty.consumeMData
  unless ty.isAppOfArity ``Eq 3 do return
  let some (a, b) := eqCore ty.appFn!.appArg! ty.appArg! | return
  if a.hasLooseBVars || b.hasLooseBVars then return
  try
    let t ← inLCtx (mkEq a b)
    if ← isPropType t then
      unless ← plumbing t do
        modify fun s => { s with ofStep }
        push decl "core" "" e t
        modify fun s => { s with ofStep := false }
  catch _ => pure ()

/-- The lines of a chain of equations `Trans.trans`/`Eq.trans` (a `calc` block), left to right. -/
partial def chainLines (e : Expr) : Array Expr :=
  let e := e.consumeMData
  if e.isAppOfArity ``Trans.trans 12 then chainLines (e.getArg! 10) ++ chainLines (e.getArg! 11)
  else if e.isAppOfArity ``Eq.trans 6 then chainLines (e.getArg! 4) ++ chainLines (e.getArg! 5)
  else #[e]

/-- Mark the `Trans.trans` nodes of a `calc` block as seen (they are not lines). -/
partial def markInner (x : Expr) : CollectM Unit := do
  let x := x.consumeMData
  if x.isAppOfArity ``Trans.trans 12 || x.isAppOfArity ``Eq.trans 6 then
    modify fun s => { s with lineOf := s.lineOf.insert x (0, 0) }
    let n := x.getAppNumArgs
    markInner (x.getArg! (n - 2))
    markInner (x.getArg! (n - 1))

/-- For a chain of three or more equations, a *chain* unit for every run of two or three
consecutive lines that is not already a sub-term (`a = c` from `a = b`, `b = c`), proved by
`Eq.trans`. This is Stage A's composition of adjacent `calc` steps. -/
def pushChains (decl : Name) (e : Expr) : CollectM Unit := do
  let ls := chainLines e
  -- the lines of an outermost block (an inner `Trans.trans` is part of one already seen)
  -- an inner `Trans.trans` is part of a block already seen
  if (← get).lineOf.contains e then return
  do
    for i in [0:ls.size] do
      unless (← get).lineOf.contains ls[i]! do
        modify fun s => { s with lineOf := s.lineOf.insert ls[i]! (i, ls.size) }
    -- the partial chains inside are not lines
    markInner e
  if ls.size < 3 then return
  let tys ← ls.mapM fun l => inLCtx (do instantiateMVars (← inferType l))
  unless tys.all (·.isAppOfArity ``Eq 3) do return
  for i in [1:ls.size] do
    for w in [2:4] do
      if i + w > ls.size then continue
      try
        let mut p := ls[i]!
        for j in [i+1:i+w] do p ← inLCtx (mkEqTrans p ls[j]!)
        let t ← inLCtx (do instantiateMVars (← inferType p))
        modify fun s => { s with here := some (i, ls.size), width := w }
        push decl "chain" "" p t
        modify fun s => { s with here := none, width := 0 }
      catch _ => pure ()

/-- Walk a proof, recording its steps and its proof sub-terms. `top` is true for the proof of the
theorem itself (which is not recorded again as a sub-term). -/
partial def walk (cfg : CollectCfg) (decl : Name) (e : Expr) (top : Bool := false) :
    CollectM Unit := do
  let e := e.consumeMData
  -- a proof sub-term that is not a step value (those are recorded by their binder below)
  let sz := ProofAU.esize e (cfg.maxSub + 1)
  if !top && sz ≥ cfg.minSub && sz ≤ cfg.maxSub then
    match e with
    | .fvar _ | .const .. | .sort _ | .lit _ | .bvar _ | .mvar _ => pure ()
    | _ =>
      try
        let ty ← inLCtx (do instantiateMVars (← inferType e))
        if (← isPropType ty) && !(← plumbing ty) then
          push decl "sub" "" e ty
          pushCore decl e ty
      catch _ => pure ()
  match e with
  | .letE n t v b nonDep =>
    if nonDep && (← isPropType t) then
      inStep n do
        push decl "step" n.toString v t
        pushCore decl v t (ofStep := true)
        walk cfg decl v true
      inScope do
        let x ← openLocal n t
        walk cfg decl (b.instantiate1 x)
    else
      walk cfg decl v
      inScope do
        let x ← openLet n t v
        walk cfg decl (b.instantiate1 x)
  | .lam n d b bi | .forallE n d b bi =>
    inScope do
      let x ← openLocal n d bi
      walk cfg decl (b.instantiate1 x)
  | .app .. =>
    let f := e.getAppFn.consumeMData
    let xs := e.getAppArgs
    -- the top of a chain of equations: its runs of adjacent lines
    if (f.isConstOf ``Trans.trans && xs.size == 12) || (f.isConstOf ``Eq.trans && xs.size == 6) then
      pushChains decl e
    -- `letFun v (fun s => b)`
    if f.isConstOf ``letFun && xs.size == 4 then
      if let .lam n t b _ := xs[3]!.consumeMData then
        if ← isPropType t then
          inStep n do
            push decl "step" n.toString xs[2]! t
            pushCore decl xs[2]! t (ofStep := true)
            walk cfg decl xs[2]! true
        else walk cfg decl xs[2]! true
        inScope do
          let x ← openLocal n t
          walk cfg decl (b.instantiate1 x)
        return
    -- `(fun s => b) v`
    if let .lam n t b _ := f then
      if xs.size == 1 then
        if ← isPropType t then
          inStep n do
            push decl "step" n.toString xs[0]! t
            pushCore decl xs[0]! t (ofStep := true)
            walk cfg decl xs[0]! true
        else walk cfg decl xs[0]! true
        inScope do
          let x ← openLocal n t
          walk cfg decl (b.instantiate1 x)
        return
    for x in xs do walk cfg decl x
    if !f.isConst && !f.isFVar then walk cfg decl f
  | .proj _ _ x => walk cfg decl x
  | _ => pure ()

/-- The units of the given theorems, and the local context they live in. -/
def collect (env : Environment) (decls : Array Name) (cfg : CollectCfg := {}) :
    MetaM (Array AUnit × LocalContext) := do
  let (_, st) ← (show CollectM Unit from do
    for d in decls do
      let some ci := env.find? d | continue
      let some v := Census.valueOf ci | continue
      modify fun (s : CollectSt) => { s with scope := #[], cur := none, occ := {} }
      push d "theorem" "" v ci.type
      -- a theorem whose walk runs out of heartbeats keeps the units found so far
      tryCatchRuntimeEx (withCurrHeartbeats (walk cfg d v (top := true))) fun _ => pure ()).run {}
  return (st.units, st.lctx)

/-! ## Pairing

A unit's *key* is its conclusion's skeleton: the head constant and the heads of its explicit
arguments, two levels deep, with free variables, literals and deeper terms as `*`. Units are
paired within a key. This is cheaper than a `DiscrTree` and enough for pairs (piece 1); clusters
(piece 3) look up further instances of a kept lemma with `isDefEq` instead. -/

/-- The conclusion of a statement: under its `∀`s and `→`s. -/
partial def conclusion (e : Expr) : Expr :=
  match e.consumeMData with
  | .forallE _ _ b _ => conclusion b
  | e => e

partial def skel (env : Environment) (e : Expr) (d : Nat) : String :=
  let e := e.consumeMData
  if d == 0 then "*" else
  match e.getAppFn.consumeMData with
  | .const c _ =>
    let xs := e.getAppArgs
    let mask := Census.explicitMask env c xs.size
    let args := (List.range xs.size).filter (fun i => mask[i]!) |>.map (fun i => skel env xs[i]! (d - 1))
    if args.isEmpty then c.toString else s!"{c}({", ".intercalate args})"
  | .sort _ => "Sort"
  | .forallE .. => "∀"
  | .lam .. => "λ"
  | _ => "*"

def key (env : Environment) (u : AUnit) : String := skel env (conclusion u.type) 3

end Paclib.AU
