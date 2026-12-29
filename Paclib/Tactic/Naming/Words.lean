import Lean

/-!
# Naming, step 1: the words of a statement

Mathlib names a theorem by reading its statement aloud: `a * (b + c) = a * b + a * c` starts with
`mul_add`. This file turns an expression into that list of words. Variables say nothing. Notation is
read with the `recommended_spelling` table that Lean and Mathlib keep themselves, and any other
constant is read as the last part of its name.

Nothing here imports Mathlib: its constants are mentioned by name only.
-/

namespace Paclib.Naming

open Lean

/-- `IsOpen` → `isOpen`, `T2Space` → `t2Space`, `LTSeries` → `ltSeries`. -/
def decap (s : String) : String :=
  let rec go (first : Bool) : List Char → List Char
    | c :: d :: r =>
      if !c.isUpper || (!first && d.isLower) then c :: d :: r else c.toLower :: go false (d :: r)
    | [c] => [c.toLower]
    | [] => []
  String.ofList (go true s.toList)

/-- Words Mathlib uses that neither `recommended_spelling` nor the constant's own name gives. -/
def spellings : Std.HashMap Name String := .ofList [
  (``Nat.cast, "natCast"), (``Int.cast, "intCast"), (`Rat.cast, "ratCast"),
  (`NNRat.cast, "nnratCast"), (``Subtype.val, "coe"), (``Fin.val, "val"), (`Units.val, "val"), (`AddUnits.val, "val"), (`Set.Elem, "coe"), (``Prod.mk, "prodMk"),
  (``Exists, "exists"), (`MeasureTheory.Measure.real, "measureReal"), (`SProd.sprod, "prod"),
  (`Bracket.bracket, "lie"), (`Quiver.Hom, "hom"), (`ZMod, "zmod"), (`intervalIntegral, "integral"),
  (`Set.ofPred, "setOf"), (`starRingEnd, "conj"), (`Prod.map, "prodMap"), (`Sum.elim, "sumElim"),
  (`Matrix.vecCons, "cons"), (`Option.elim, "optionElim"), (`Nat.card, "natCard"), (`AEMeasurable, "aemeasurable"), (`MDifferentiable, "mdifferentiable"),
  (`MDifferentiableAt, "mdifferentiableAt"), (`MDifferentiableOn, "mdifferentiableOn"),
  (`MDifferentiableWithinAt, "mdifferentiableWithinAt"),
  (`MeasureTheory.AEStronglyMeasurable, "aestronglyMeasurable")]

/-- Properties whose word comes last: `mul_right_injective`, `log_strictMonoOn`. -/
def suffixPredicates : Std.HashSet Name := .ofList [
  `Function.Injective, `Function.Surjective, `Function.Bijective, `Function.Involutive,
  `Function.Periodic, `Function.Antiperiodic, `Monotone, `Antitone, `StrictMono, `StrictAnti,
  `MonotoneOn, `AntitoneOn, `StrictMonoOn, `StrictAntiOn, `Set.InjOn, `Set.SurjOn, `Set.BijOn,
  `Function.LeftInverse, `Function.RightInverse]

/-- Binary notation, read in the order it is written: `x op y`. -/
def infixConsts : Std.HashSet Name := .ofList [
  ``HAdd.hAdd, ``HSub.hSub, ``HMul.hMul, ``HDiv.hDiv, ``HMod.hMod, ``HPow.hPow, ``HSMul.hSMul,
  `HVAdd.hVAdd, `VSub.vsub, ``HAppend.hAppend, ``Union.union, ``Inter.inter, ``SDiff.sdiff,
  ``Eq, ``Ne, ``HEq, ``LE.le, ``LT.lt, ``GE.ge, ``GT.gt, ``Dvd.dvd, ``HasSubset.Subset,
  ``HasSSubset.SSubset, ``HasEquiv.Equiv, ``And, ``Or, ``Iff, `HImp.himp, `symmDiff, `CovBy,
  `WCovBy, `Max.max, `Min.min, `CategoryTheory.CategoryStruct.comp]

/-- Relations: infix, and the conclusion of a statement is split at them. -/
def relationConsts : Std.HashSet Name := .ofList [
  ``Eq, ``Ne, ``HEq, ``Iff, ``LE.le, ``LT.lt, ``GE.ge, ``GT.gt, ``Dvd.dvd, ``HasSubset.Subset,
  ``HasSSubset.SSubset, ``HasEquiv.Equiv, `CovBy, `WCovBy, ``Membership.mem]

/-- Functions written after their argument with a dot, whose word follows it too: `e.symm x` is read
`e_symm_apply`. Recognized by the last part of the constant's name. -/
def postfixWords : Std.HashSet String := .ofList [
  "symm", "flip", "hom", "inv", "app", "obj", "map", "unop", "left", "right"]

/-- Functions written between their two arguments, although they are no notation of Lean's core: `A *ᵥ v` is read `A_mulVec_v`.
Recognized by the last part of the constant's name. -/
def infixWords : Std.HashSet String := .ofList [
  "comp", "trans", "mulVec", "vecMul", "dotProduct", "tmul", "kronecker", "hadamard"]

/-- Constants that are never read. -/
def silentConsts : Std.HashSet Name := .ofList [
  `modelWithCornersSelf, `RingHom.id, `id, `SummationFilter.unconditional, `MeasureTheory.MeasureSpace.volume]

/-- What the words depend on: the environment and its table of recommended spellings. -/
structure Ctx where
  env : Environment
  /-- the variables that stand for types or families of types -/
  types : FVarIdSet := {}
  /-- Mathlib often leaves out what a reader can guess: casts, `Finset.univ`, `setOf`, `const` and `and`. This is that shorter reading. -/
  short : Bool := false
  spell : Std.HashMap Name String
  /-- functions Lean shows as an arrow (`@[coe]`) -/
  coes : NameSet

/-- Read the `recommended_spelling` table. A constant with several notations keeps the first. -/
def mkCtx (env : Environment) : Ctx := Id.run do
  let mut m : Std.HashMap Name String := {}
  for arr in (Parser.Term.Doc.recommendedSpellingByNameExt.toEnvExtension.getState env).importedEntries do
    for (n, rs) in arr do
      if let some r := rs[0]? then
        unless m.contains n do m := m.insert n r.recommendedSpelling
  -- a coercion is read `coe`, except the ones Mathlib names after the types (`natCast`, `ofReal`)
  let mut coes : NameSet := {}
  for (n, _) in Meta.coeExt.getState env do coes := coes.insert n
  return { env, spell := m, coes }

/-- Which arguments of a constant are explicit, and have no default value. -/
def explicitMask (ctx : Ctx) (c : Name) : Array Bool := Id.run do
  let some ci := ctx.env.find? c | return #[]
  let mut t := ci.type
  let mut out := #[]
  while t.isForall do
    let d := t.bindingDomain!
    out := out.push (t.bindingInfo! == .default && !d.isAppOf ``autoParam && !d.isAppOf ``optParam)
    t := t.bindingBody!
  return out

/-- Does the constant build a proposition or a type? Then its word starts in lower case. -/
def buildsSort (ctx : Ctx) (c : Name) : Bool := Id.run do
  let some ci := ctx.env.find? c | return false
  let mut t := ci.type
  while t.isForall do t := t.bindingBody!
  return t.isSort

/-- Is `x.f` a way to write `f x`? It is if the first explicit argument has the type that `f` is named after. -/
def usesDot (ctx : Ctx) (c : Name) : Bool := Id.run do
  let some ci := ctx.env.find? c | return false
  let mut t := ci.type
  while t.isForall do
    if t.bindingInfo! == .default then return t.bindingDomain!.getAppFn.isConstOf c.getPrefix
    t := t.bindingBody!
  return false

/-- Is this expression a type, such as `ι → ℝ`, and not a statement? -/
def isType (ctx : Ctx) (e : Expr) : Bool :=
  match e with
  | .forallE _ _ b _ => isType ctx b
  | .sort _ => true
  | .mdata _ e => isType ctx e
  | _ => match e.getAppFn with
    | .fvar x => ctx.types.contains x
    | .const c _ => Id.run do
      let some ci := ctx.env.find? c | return false
      let mut t := ci.type
      while t.isForall do t := t.bindingBody!
      return t.isSort && !t.isProp
    | _ => false

/-- Is this a coercion from a structure to its parent, such as `RingHom.toMonoidHom`? -/
def isParentProj (ctx : Ctx) (c : Name) : Bool :=
  match c with
  | .str p s => s.length > 2 && s.startsWith "to" && (s.toList.getD 2 'a').isUpper &&
      ctx.env.isProjectionFn c && isStructure ctx.env p
  | _ => false

/-- A type without arguments, such as `ℝ`. -/
def isBareType (ctx : Ctx) (e : Expr) : Bool :=
  match e with
  | .const c _ => (ctx.env.find? c).any (·.type.isSort)
  | _ => false

/-- Order notation on this type is written `⊆`, `∪`, `∩` (Mathlib's `use_set_notation_for_order`). -/
def usesSetNotation (ctx : Ctx) (ty : Expr) : Bool :=
  match ty.getAppFn with
  | .const n _ => ctx.env.contains (.str n "instUsesSetNotationForOrder")
  | _ => false

/-- `max` in a linear order, `⊔` elsewhere: decided by the instance. -/
def isLinear (ty inst : Expr) : Bool :=
  (match ty.getAppFn with
    | .const n _ => [``Nat, ``Int, `Real, `NNReal, `ENNReal, `Rat, `Ordinal, `Cardinal, `EReal, `ENat].contains n
    | _ => false) ||
  (inst.find? fun | .const n _ => (n.toString.splitOn "LinearOrder").length > 1 | _ => false).isSome

/-- The word for a constant applied to `args`. -/
def constWord (ctx : Ctx) (c : Name) (args : Array Expr) : String :=
  let ty := args.getD 0 default
  let inst := args.getD 1 default
  let setLike := usesSetNotation ctx ty
  let order (forSet forLinear other : String) :=
    if setLike then forSet else if isLinear ty inst then forLinear else other
  if c == ``LE.le then (if setLike then "subset" else "le")
  else if c == ``LT.lt then (if setLike then "ssubset" else "lt")
  else if c == `Max.max then order "union" "max" "sup"
  else if c == `Min.min then order "inter" "min" "inf"
  else if c == ``HSMul.hSMul then
    if ty.isConstOf ``Nat then "nsmul" else if ty.isConstOf ``Int then "zsmul" else "smul"
  else if c == ``HPow.hPow then
    if inst.isConstOf ``Int then "zpow" else if inst.isConstOf `Real then "rpow"
    else if inst.isConstOf `Complex then "cpow" else "pow"
  else if let some w := spellings[c]? then w
  else if let some w := ctx.spell[c]? then w
  else if ctx.coes.contains c && !(["ofReal", "toReal", "ofRat"].contains c.getString!) then "coe"
  else match c with
    | .str _ s => if buildsSort ctx c then decap s else s
    | _ => ""

/-- The value of a numeral. -/
def numeral? (e : Expr) : Option Nat :=
  match e with
  | .lit (.natVal n) => some n
  | .mdata _ e => numeral? e
  | _ => if e.isAppOfArity ``OfNat.ofNat 3 then
      match e.getArg! 1 with
      | .lit (.natVal n) => some n
      | _ => none
    else if e.isConstOf ``Nat.zero then some 0 else none

def numeralWord : Nat → String
  | 0 => "zero" | 1 => "one" | 2 => "two" | 3 => "three" | 4 => "four" | 5 => "five"
  | 6 => "six" | 7 => "seven" | 8 => "eight" | 9 => "nine" | 10 => "ten" | _ => "ofNat"

/-- `f x` for a bundled `f` (a homomorphism, a measure, …): the type of `f`, `f` and the arguments. -/
def funLike? (e : Expr) : Option (Expr × Expr × Array Expr) :=
  if e.isAppOf `DFunLike.coe && e.getAppNumArgs ≥ 5 then
    let a := e.getAppArgs
    some (a[0]!, a[4]!, a[5:].toArray)
  else match e.getAppFn with
    | .const c _ =>
      -- the function field of a structure: `PartialEquiv.toFun e x`
      let a := e.getAppArgs
      if c.getString! matches "toFun" | "toFun'" then
        if a.size ≥ 2 then
          let i := (a.findIdx? fun x => !(x.isSort || x.isFVar)).getD (a.size - 2)
          let i := min (max i (a.size - 2)) (a.size - 1)
          some (.const c [], a[i]!, a[i+1:].toArray)
        else none
      else none
    | _ => none

/-- A variable, or a function variable applied to variables. -/
partial def isAtom (e : Expr) : Bool :=
  match e.consumeMData with
  | .fvar _ | .bvar _ => true
  | .app f a => isAtom f && isAtom a
  | e => match funLike? e with
    | some (_, f, xs) => isAtom f && xs.all isAtom
    | none => false

/-- A two-place notation: its constant, its word and its two sides. -/
def binop? (ctx : Ctx) (e : Expr) : Option (Name × String × Expr × Expr) :=
  match e.consumeMData.getAppFn with
  | .const c _ =>
    let a := e.consumeMData.getAppArgs
    if infixConsts.contains c && a.size ≥ 2 && a.size == (explicitMask ctx c).size then
      some (c, constWord ctx c a, a[a.size - 2]!, a[a.size - 1]!)
    else if c == ``Membership.mem && a.size == 5 then some (c, "mem", a[4]!, a[3]!)
    else none
  | _ => none

/-- The explicit arguments of a function that are neither types nor instances. -/
def valueArgs (ctx : Ctx) (e : Expr) : Array Expr :=
  match e.getAppFn with
  | .const c _ =>
    let mask := explicitMask ctx c
    (e.getAppArgs.zipIdx.filter fun (a, i) => mask.getD i true && !isType ctx a).map (·.1)
  | _ => #[]

/-- `p.1` and `p.2` for the variable `p` of the `fun` around it. -/
def isComponent (e : Expr) : Bool :=
  (e.isAppOfArity ``Prod.fst 3 || e.isAppOfArity ``Prod.snd 3) && e.appArg! == .bvar 0

/-- `fun a b => a ≤ b`: only the notation, for a function that takes a relation or an operation. -/
def isBareOp (ctx : Ctx) (e : Expr) : Bool :=
  match e with
  | .lam _ _ (.lam _ _ b _) _ => (binop? ctx b).any fun (_, _, x, y) => x == .bvar 1 && y == .bvar 0
  | _ => false

/-- The elements of `![a, b]`. -/
partial def vecElems? (e : Expr) : Option (Array Expr) :=
  if e.isAppOf `Matrix.vecEmpty then some #[]
  else if e.isAppOfArity `Matrix.vecCons 4 then (vecElems? (e.getArg! 3)).map (#[e.getArg! 2] ++ ·)
  else none

/-- `s` in `↥s`, the type of the elements of `s`. -/
def elements? (c : Name) (a : Array Expr) : Option Expr :=
  if c == `Set.Elem then a.back?
  else if c == ``Subtype then
    match a.back? with
    | some (.lam _ _ b _) =>
      if b.isAppOfArity ``Membership.mem 5 && b.getArg! 4 == .bvar 0 && !(b.getArg! 3).hasLooseBVars then some (b.getArg! 3) else none
    | _ => none
  else none

/-- Casts, which the short reading leaves out. -/
def castConsts : Std.HashSet Name := .ofList [``Nat.cast, ``Int.cast, `Rat.cast, `NNRat.cast, ``Subtype.val]

mutual

/-- The words of an expression, in the order Mathlib reads them. -/
partial def words (ctx : Ctx) (e : Expr) : Array String := Id.run do
  match e with
  | .mdata _ e => words ctx e
  | .bvar _ | .fvar _ | .mvar _ | .sort _ | .lit (.strVal _) => #[]
  | .lam _ t b _ =>
    let b := b.consumeMData
    -- a fixed operand is read `const`: `fun x => c * x` is `const_mul`
    if ctx.short && isBareOp ctx e then return #[]
    if let some (c, w, x, y) := binop? ctx b then
      -- `fun p => p.1 * p.2` is multiplication
      if isComponent x && isComponent y then return #[w]
      if !relationConsts.contains c && !t.isSort && !ctx.short then
        if !x.hasLooseBVar 0 && y.hasLooseBVar 0 && isAtom x then
          return #["const", w] ++ words ctx y
        if !y.hasLooseBVar 0 && x.hasLooseBVar 0 && isAtom y then
          return (words ctx x).push w |>.push "const"
    match b with
    | .bvar 0 => #["id"]
    | b' => if b'.hasLooseBVar 0 then words ctx b else
        let w := words ctx b
        if w.isEmpty && !ctx.short then #["const"] else w
  | .letE _ _ _ b _ => words ctx b
  | .forallE _ t b bi =>
    if bi.isInstImplicit then words ctx b
    else if isType ctx b then #[if b.hasLooseBVar 0 then "pi" else "fun"] ++ words ctx t ++ words ctx b
    else if b.hasLooseBVar 0 then
      -- `∀ x ∈ s, p` and `∀ x y, p` are read `forall p`
      let b := match b with
        | .forallE _ t' b' _ => if t'.isAppOf ``Membership.mem && !b'.hasLooseBVar 0 then b' else b
        | _ => b
      let bw := words ctx b
      if bw[0]? == some "forall" then bw else #["forall"] ++ bw
    else words ctx t ++ #["imp"] ++ words ctx b
  | .proj s i x =>
    match getStructureInfo? ctx.env s with
    | some info => #[(info.fieldNames.getD i `x).getString!] ++ words ctx x
    | none => words ctx x
  | _ =>
  if let some n := numeral? e then #[numeralWord n]
  else if let some (ty, f, xs) := funLike? e then
    -- `Matrix.of f` is only a way to write `f`
    let fw := if ctx.short && f.isAppOf `Matrix.of then #[] else words ctx f
    let xw := xs.flatMap (words ctx)
    if fw.isEmpty then
      if xw.isEmpty || f.isAppOf `Matrix.of then xw
      else if ty.isAppOf `MeasureTheory.Measure then #["measure"] ++ xw
      else #["map"] ++ xw
    else fw ++ xw
  else
  match e.getAppFn with
  | .const c _ => constWords ctx c e.getAppArgs
  | f => words ctx f ++ e.getAppArgs.flatMap (words ctx)

/-- The words of a constant applied to arguments. -/
partial def constWords (ctx : Ctx) (c : Name) (a : Array Expr) : Array String :=
  if (ctx.env.find? c).any (· matches .thmInfo _) || silentConsts.contains c then #[]
  else if (c == ``autoParam || c == ``optParam) && a.size == 2 then words ctx a[0]!
  -- `{a, b}`
  else if c == ``Insert.insert && a.size == 5 && a[4]!.isAppOf ``Singleton.singleton then
    #["pair"] ++ words ctx a[3]! ++ words ctx (a[4]!.appArg!)
  -- `![a, b]` for variables says nothing
  else if (vecElems? (mkAppN (.const c []) a)).any (·.all isAtom) then #[]
  -- `↥s`, the elements of `s`
  else if let some s := elements? c a then words ctx s
  -- `K⟮a⟯`
  else if c == `IntermediateField.adjoin && a.back?.any (·.isAppOf ``Singleton.singleton) then
    #["adjoin", "simple"] ++ words ctx a.back!.appArg!
  else if ctx.short && (c == `Finset.univ || c == `Set.ofPred) then a[2:].toArray.flatMap (words ctx)
  -- `∀ᶠ x in l, p x`, without the filter
  else if ctx.short && (c == `Filter.Eventually || c == `Filter.Frequently) && a.size == 3 then
    #[constWord ctx c a] ++ words ctx a[1]!
  -- `∫ x in s, f x ∂μ` is `setIntegral`
  else if (c == `MeasureTheory.integral || c == `MeasureTheory.lintegral) && a.any (·.isAppOf `MeasureTheory.Measure.restrict) then
    let m := (a.find? (·.isAppOf `MeasureTheory.Measure.restrict)).get!.getAppArgs
    #[if c == `MeasureTheory.integral then "setIntegral" else "setLIntegral"] ++ words ctx m.back! ++ words ctx a.back!
  else if isParentProj ctx c || (ctx.short && castConsts.contains c && a.size == (explicitMask ctx c).size && a.back?.any fun e => !(words ctx e).isEmpty) then (a.back?.map (words ctx)).getD #[]
  else if c == ``Exists && a.size == 2 then
    let bw := match a[1]! with
      | .lam _ _ b _ =>
        -- `∃ x ∈ s, p` is read `exists_mem_p`
        if b.isAppOfArity ``And 2 && (b.getArg! 0).isAppOf ``Membership.mem then
          words ctx (b.getArg! 0) ++ words ctx (b.getArg! 1)
        else words ctx b
      | b => words ctx b
    if bw[0]? == some "exists" then bw else #["exists"] ++ bw
  else if c == ``Not && a.size == 1 then
    let p := a[0]!.consumeMData
    if p.isAppOfArity ``Eq 3 then relWords ctx ``Ne "ne" (p.getArg! 1) (p.getArg! 2)
    else if p.isAppOfArity ``Membership.mem 5 then
      relWords ctx ``Membership.mem "notMem" (p.getArg! 4) (p.getArg! 3)
    else #["not"] ++ words ctx p
  else if let some (c, w, x, y) := binop? ctx (mkAppN (.const c []) a) then relWords ctx c w x y
  else
    let mask := explicitMask ctx c
    let args := (a.zipIdx.filter fun (_, i) => mask.getD i true).map (·.1)
    let args := if infixWords.contains c.getString! then args.filter (!isType ctx ·) else args
    -- a field such as `ℝ` in `HasDerivAt` is not read, but `card_bool` is
    let args := if args.size > 1 then args.filter fun e => !(isBareType ctx e || e.isForall && isType ctx e) else args
    let aw := args.flatMap (words ctx)
    let w := constWord ctx c a
    if w == "coe" && aw.isEmpty then #[]
    else if suffixPredicates.contains c then aw.push w
    else if args.size ≥ 2 && infixWords.contains c.getString! then
      let xw := words ctx args[0]!
      let yw := args[1:].toArray.flatMap (words ctx)
      if ctx.short && w == "comp" && !xw.isEmpty && !yw.isEmpty then xw ++ yw else xw.push w ++ yw
    else if postfixWords.contains c.getString! && args.size ≥ 1 && (c.getString! != "map" || usesDot ctx c) then
      words ctx args[0]! ++ #[w] ++ args[1:].toArray.flatMap (words ctx)
    else #[w] ++ aw

/-- The words of `x op y`. -/
partial def relWords (ctx : Ctx) (c : Name) (w : String) (x y : Expr) : Array String :=
  let xw := words ctx x
  let yw := words ctx y
  let zero (e : Expr) := numeral? e == some 0
  -- `t • m ∈ K` for a variable `K` is `smul_mem`, `x ∈ s ∪ t` is `mem_union`
  if c == ``Membership.mem then if yw.isEmpty then xw.push w else #[w] ++ yw ++ xw
  else if w == "lt" && zero x then yw.push "pos"
  else if w == "lt" && zero y then xw.push "neg"
  else if w == "gt" && zero y then xw.push "pos"
  else if w == "le" && zero x then yw.push "nonneg"
  else if w == "le" && zero y then xw.push "nonpos"
  else if w == "ge" && zero y then xw.push "nonneg"
  else if w == "pow" && numeral? y == some 2 then #["sq"] ++ xw
  else if w == "max" || w == "min" then #[w] ++ xw ++ yw
  else if ctx.short && w == "and" then xw ++ yw
  else if ctx.short && w == "comp" && !xw.isEmpty && !yw.isEmpty then xw ++ yw
  else if xw.isEmpty && yw.isEmpty && x == y && !relationConsts.contains c then #[w, "self"]
  else xw.push w ++ yw

end

end Paclib.Naming
