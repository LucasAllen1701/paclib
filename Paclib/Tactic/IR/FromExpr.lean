import Paclib.Tactic.IR
import Lean.PrettyPrinter.Delaborator.FieldNotation

/-!
# `Expr` → IR

Erases implicit and instance-implicit arguments, universe levels and `OfNat` wrappers
(SPEC §5.2). Tactic leaves are recognised by the marker constant `Paclib.tacLeaf`, which the
extractor substitutes for the goals closed by decision procedures (see `Paclib.Extract`).
-/

namespace Paclib

open Lean Meta

/-- Name of the marker constant used for tactic leaves. It is never added to an environment. -/
def tacLeafName : Name := `Paclib.tacLeaf

/-- `Paclib.tacLeaf goal i` stands for the proof of `goal` found by tactic leaf `i`. -/
def mkTacLeafMarker (goal : Expr) (i : Nat) : Expr := mkApp2 (mkConst tacLeafName) goal (mkRawNatLit i)

/-- Name of the marker constant for `show type from body` (normal form, SPEC §5.3). Like
`tacLeafName`, it is never added to an environment. -/
def showMarkerName : Name := `Paclib.showMarker

/-- `Paclib.showMarker type body` stands for `show type from body`. -/
def mkShowMarker (type body : Expr) : Expr := mkApp2 (mkConst showMarkerName) type body

/-- Name of the marker constant for step leaves: `Paclib.tacStep goal i restType rest` stands for
step leaf `i` (a tactic that turns `goal` into one new goal), where `rest : restType` is
`fun newHyps => proof of the new goal`. Never added to an environment except temporarily. -/
def tacStepName : Name := `Paclib.tacStep

def mkTacStepMarker (goal : Expr) (i : Nat) (restType rest : Expr) : Expr :=
  mkApp4 (mkConst tacStepName) goal (mkRawNatLit i) restType rest

/-- Heads whose arguments cannot be erased safely: eliminators need their motive. -/
def keepAllArgs (env : Environment) (n : Name) : Bool := Id.run do
  if isRecCore env n || isAuxRecursor env n || isCasesOnRecursor env n || isMatcherCore env n then
    return true
  let some ci := env.find? n | return false
  let mut ty := ci.type
  while ty.isForall do
    if ty.bindingName! == `motive && !ty.binderInfo.isExplicit then return true
    ty := ty.bindingBody!
  return false

structure FromExprCtx where
  /-- Binder level of each free variable introduced while descending through binders. -/
  levelOf : Std.HashMap FVarId Nat := {}
  depth : Nat := 0
  /-- Text of each tactic leaf, by marker index. -/
  leaves : Array String := #[]
  /-- Number of new hypotheses of each step leaf, by marker index. -/
  stepArity : Array Nat := #[]
  /-- Compute printing hints (field notation, anonymous constructors) at erasure level 0. -/
  hints : Bool := true
  /-- Erasure level: 0 erases implicit and instance arguments, 1 erases only instance arguments
  (re-synthesized from `_`), 2 erases nothing. The extractor uses the lowest level that
  round-trips. -/
  level : Nat := 0

abbrev FromExprM := ReaderT FromExprCtx MetaM

private def sortKind : Level → SortKind
  | .zero => .prop
  | .succ _ => .type
  | l => if l.isNeverZero then .type else .any

mutual

partial def toIR (e : Expr) : FromExprM IR := do
  match e with
  | .mdata _ e => toIR e
  | .bvar _ => return .hole "bvar"
  | .mvar _ => return .hole "mvar"
  | .fvar id =>
    let ctx ← read
    match ctx.levelOf[id]? with
    | some lvl => return .bvar (ctx.depth - 1 - lvl)
    | none => return .hole "fvar"
  | .sort l => return .sort (sortKind l.normalize)
  | .lit (.natVal n) => return .rawNat n
  | .lit (.strVal s) => return .strLit s
  | .const .. => toIRApp e #[]
  | .app .. => e.withApp fun f args => toIRApp f args
  | .proj s i x => projToIR s i x
  | .lam n t b bi => binder n t b bi true
  | .forallE n t b bi => binder n t b bi false
  | .letE n t v b nondep =>
    let tIR ← toIR t
    let vIR ← toIR v
    withLetDecl n t v (nondep := nondep) fun x => do
      let bIR ← under x (toIR (b.instantiate1 x))
      return .letE n tIR vIR bIR nondep

partial def under {α : Type} (x : Expr) (k : FromExprM α) : FromExprM α :=
  withReader (fun ctx => { ctx with levelOf := ctx.levelOf.insert x.fvarId! ctx.depth, depth := ctx.depth + 1 }) k

partial def binder (n : Name) (t b : Expr) (bi : BinderInfo) (isLam : Bool) : FromExprM IR := do
  let tIR ← toIR t
  withLocalDecl n bi t fun x => do
    let bIR ← under x (toIR (b.instantiate1 x))
    return if isLam then .lam n bi tIR bIR else .pi n bi tIR bIR

partial def projToIR (s : Name) (i : Nat) (x : Expr) : FromExprM IR := do
  let env ← getEnv
  let fields := getStructureFields env s
  let some field := fields[i]? | return .hole "proj"
  let projFn := s ++ field
  let some ci := env.find? projFn | return .hole "proj"
  try
    let xTy ← whnf (← inferType x)
    let params := xTy.getAppArgs
    let us := xTy.getAppFn.constLevels!
    toIRApp (mkConst projFn us) (params.push x)
  catch _ =>
    let _ := ci
    return .hole "proj"

partial def toIRApp (f : Expr) (args : Array Expr) : FromExprM IR := do
  let f := f.consumeMData
  -- tactic leaf marker
  if f.isConstOf tacLeafName then
    if let some (Expr.lit (.natVal i)) := args[1]? then
      return .tac ((← read).leaves[i]?.getD "sorry") (← toIR args[0]!)
  if f.isConstOf tacStepName && args.size == 4 then
    if let some (Expr.lit (.natVal i)) := args[1]? then
      let ctx ← read
      let k := ctx.stepArity[i]?.getD 0
      let mut b ← toIR args[3]!
      let mut names : Array Name := #[]
      for _ in [0:k] do
        match b with
        | .lam n _ _ body => names := names.push n; b := body
        | _ => return .hole "tacStep"
      return .tacStep (ctx.leaves[i]?.getD "sorry") (← toIR args[0]!) names b
  if f.isConstOf showMarkerName && args.size == 2 then
    return .showFrom (← toIR args[0]!) (← toIR args[1]!)
  -- `OfNat.ofNat _ n _` → numeral
  if f.isConstOf ``OfNat.ofNat && args.size == 3 then
    if let .lit (.natVal n) := args[1]!.consumeMData then
      return .natLit n
  let env ← getEnv
  let level := (← read).level
  let (fIR, keepAll) ← match f with
    | .const n _ => let k := keepAllArgs env n; pure (IR.const n k, k)
    | _ => pure (← toIR f, false)
  if args.isEmpty then
    -- with nothing erased, a bare constant must not get its implicit arguments re-inserted
    if level == 2 then if let .const n _ := fIR then return .const n true
    return fIR
  let canAt := f.isConst || f.isFVar
  if keepAll || (level == 2 && canAt) then
    return .app fIR (← args.mapM toIR) (explicit := canAt)
  let infos ← try
      pure (some (← getFunInfoNArgs f args.size).paramInfo)
    catch _ => pure none
  let biAt (j : Nat) : BinderInfo := match infos with
    | some ps => (ps[j]?.map (·.binderInfo)).getD .default
    | none => .default
  if level == 1 && canAt && (List.range args.size).any (fun j => !(biAt j).isExplicit) then
    let mut kept : Array IR := #[]
    for h : j in [0:args.size] do
      kept := kept.push (← if (biAt j).isInstImplicit then pure IR.synth else toIR args[j])
    return .app fIR kept (explicit := true)
  let mut kept : Array IR := #[]
  for h : j in [0:args.size] do
    if (biAt j).isExplicit then kept := kept.push (← toIR args[j])
  if kept.isEmpty then return fIR
  let hint ← if (← read).hints && level == 0 then appHint f args biAt kept.size else pure .none
  return .app fIR kept (hint := hint)

/-- Printing hint for an application whose implicit arguments are erased: anonymous constructor
notation for single-constructor, index-free inductives (when they are `Prop`s or marked
`pp_using_anonymous_constructor`), and otherwise field notation where Lean's own delaborator
would use it. -/
partial def appHint (f : Expr) (args : Array Expr) (biAt : Nat → BinderInfo) (nKept : Nat) :
    FromExprM AppHint := do
  let env ← getEnv
  let .const c _ := f | return .none
  if let some (.ctorInfo ci) := env.find? c then
    if args.size == ci.numParams + ci.numFields && nKept == ci.numFields then
      let ind ← getConstInfoInduct ci.induct
      if ind.numCtors == 1 && ind.numIndices == 0 && !isClass env ci.induct then
        let isPropInd ← forallTelescopeReducing ind.type fun _ s => pure s.isProp
        if isPropInd || hasPPUsingAnonymousConstructorAttribute env ci.induct then
          return .anon
    return .none
  try
    let cand ← match ← PrettyPrinter.Delaborator.fieldNotationCandidate? f args true with
      | some x => pure (some x)
      | none => proofFieldCandidate? c args
    let some (field, idx) := cand | return .none
    unless idx < args.size && (biAt idx).isExplicit do return .none
    let pos := (List.range idx).filter (fun j => (biAt j).isExplicit) |>.length
    return .dot field pos
  catch _ => return .none

/-- Generalized field notation for a theorem applied to a proof, as Mathlib writes it (`h.elim`,
`h.symm`, `h₁.trans h₂`): `c = B.f`, and the first explicit argument is a proof whose type is
an application of `B`. Lean's delaborator does not use field notation for theorems. -/
partial def proofFieldCandidate? (c : Name) (args : Array Expr) : MetaM (Option (Name × Nat)) := do
  let .str base field := c | return none
  if base.isAnonymous || base == `Function || isPrivateName c then return none
  let info ← getConstInfo c
  forallBoundedTelescope info.type args.size fun params _ => do
    for h : i in [0:params.size] do
      let fv := params[i].fvarId!
      if (← fv.getUserName) == `motive then return none
      if (← fv.getBinderInfo).isExplicit then
        let some a := args[i]? | return none
        unless ← isProof a do return none
        let aTy ← whnfR (← instantiateMVars (← inferType a))
        let pTy ← whnfR (← fv.getType)
        if aTy.getAppFn.constName? == some base && pTy.getAppFn.constName? == some base then
          return some (Name.mkSimple field, i)
        return none
    return none

end

/-- Convert a closed term (e.g. a theorem's value) to IR. -/
def exprToIR (e : Expr) (leaves : Array String := #[]) (level : Nat := 0)
    (stepArity : Array Nat := #[]) : MetaM IR :=
  (toIR e).run { leaves, level, stepArity }

end Paclib
