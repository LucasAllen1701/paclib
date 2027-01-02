import Paclib.Tactic.Gen.Join

/-!
# Other ways of writing a statement, for comparing

Two statements can say nearly the same and look different. `paclib join` compares private copies that are written in another way (docs/join.md §9):

* `standardForm`: "not" is pushed inwards, `>` and `≥` become `<` and `≤`, and a hypothesis `A ∧ B` becomes two;
* `unfoldConclusion` and `unfoldHeads`: definitions are unfolded by one layer.

Each copy comes with a proof, made from the proof of the original, and with the way back from a proof of the copy to one of the original. So a
lemma that covers the copy covers the original too, and the kernel can check that.
-/

namespace Paclib.Gen

open Lean Meta

/-- A proposition written in another way. `to` turns a proof of the old one into one of the new one, and `back` the other way around. Both are
functions. -/
structure Rewritten where
  new : Expr
  to : Expr
  back : Expr

/-- `fun h : t => k h` -/
def proofFun (t : Expr) (k : Expr → MetaM Expr) : MetaM Expr := withLocalDeclD `h t fun h => do mkLambdaFVars #[h] (← k h)

def Rewritten.mk' (old new : Expr) (to back : Expr → MetaM Expr) : MetaM Rewritten :=
  return { new, to := ← proofFun old to, back := ← proofFun new back }

def Rewritten.trans (old : Expr) (r s : Rewritten) : MetaM Rewritten :=
  Rewritten.mk' old s.new (fun h => return s.to.beta #[r.to.beta #[h]]) fun h => return r.back.beta #[s.back.beta #[h]]

def Rewritten.ofIff (old new iff : Expr) : MetaM Rewritten :=
  Rewritten.mk' old new (fun h => return mkApp4 (mkConst ``Iff.mp) old new iff h) fun h => return mkApp4 (mkConst ``Iff.mpr) old new iff h

/-- The same by unfolding an abbreviation. -/
def Rewritten.same (old new : Expr) : MetaM Rewritten := Rewritten.mk' old new pure pure

/-- `¬ p` with the "not" one step further in. -/
def pushNot (p : Expr) : MetaM (Option Rewritten) := do
  let p := p.consumeMData
  let ofIff (new iff : Expr) : MetaM (Option Rewritten) := return some (← Rewritten.ofIff (mkNot p) new iff)
  let order (n : Name) (a b new : Expr) : MetaM (Option Rewritten) := do
    -- only where any two elements can be compared
    try
      let iff ← mkAppOptM n #[none, none, some a, some b]
      let t ← inferType iff
      unless ← withReducibleAndInstances (isDefEq t (mkIff (mkNot p) new)) do return none
      ofIff new (← instantiateMVars iff)
    catch ex => if ex.isRuntime then throw ex else return none
  match p.getAppFnArgs with
  | (``Not, #[q]) => ofIff q (← mkAppOptM ``Classical.not_not #[some q])
  | (``And, #[a, b]) => ofIff (← mkArrow a (mkNot b)) (← mkAppOptM ``not_and #[some a, some b])
  | (``Or, #[a, b]) => ofIff (mkAnd (mkNot a) (mkNot b)) (← mkAppOptM ``not_or #[some a, some b])
  | (``Ne, #[_, a, b]) => ofIff (← mkEq a b) (← mkAppOptM ``Classical.not_not #[some (← mkEq a b)])
  | (``Eq, #[_, a, b]) => return some (← Rewritten.same (mkNot p) (← mkAppM ``Ne #[a, b]))
  | (``LT.lt, #[_, _, a, b]) => order `not_lt a b (← mkAppM ``LE.le #[b, a])
  | (``LE.le, #[_, _, a, b]) => order `not_le a b (← mkAppM ``LT.lt #[b, a])
  | (``GT.gt, #[_, _, a, b]) => order `not_lt b a (← mkAppM ``LE.le #[a, b])
  | (``GE.ge, #[_, _, a, b]) => order `not_le b a (← mkAppM ``LT.lt #[a, b])
  | (``Exists, #[t, q]) =>
    let new ← withLocalDeclD (match q with | .lam n .. => n | _ => `x) t fun x => do mkForallFVars #[x] (mkNot (q.beta #[x]))
    ofIff new (← mkAppOptM ``not_exists #[some t, some q])
  | _ =>
    let .forallE n t b bi := p | return none
    if !b.hasLooseBVars && (← isProp t) then
      return ← ofIff (mkAnd t (mkNot b)) (← mkAppOptM ``Classical.not_imp #[some t, some b])
    let q := Expr.lam n t b bi
    let new ← withLocalDeclD n t fun x => do mkAppM ``Exists #[← mkLambdaFVars #[x] (mkNot (b.instantiate1 x))]
    ofIff new (← mkAppOptM ``Classical.not_forall #[some t, some q])

/-- The standard form of a proposition, if it is another one. -/
partial def standard (e : Expr) : MetaM (Option Rewritten) := do
  let e := e.consumeMData
  let orSame (e : Expr) : MetaM (Bool × Rewritten) := do
    match ← standard e with
    | some r => return (true, r)
    | none => return (false, ← Rewritten.same e e)
  let ap (f h : Expr) : Expr := f.beta #[h]
  match e.getAppFnArgs with
  | (``Not, #[p]) =>
    if let some r ← pushNot p then
      let (_, s) ← orSame r.new
      return some (← r.trans e s)
    let (c, r) ← orSame p
    unless c do return none
    some <$> Rewritten.mk' e (mkNot r.new) (fun h => proofFun r.new fun x => return ap h (ap r.back x)) fun h => proofFun p fun x => return ap h (ap r.to x)
  | (``GT.gt, #[_, _, a, b]) => some <$> Rewritten.same e (← mkAppM ``LT.lt #[b, a])
  | (``GE.ge, #[_, _, a, b]) => some <$> Rewritten.same e (← mkAppM ``LE.le #[b, a])
  | (``And, #[a, b]) =>
    let (c, r) ← orSame a
    let (d, s) ← orSame b
    unless c || d do return none
    let both (f g h : Expr) : MetaM Expr := do
      mkAppM ``And.intro #[ap f (← mkAppM ``And.left #[h]), ap g (← mkAppM ``And.right #[h])]
    some <$> Rewritten.mk' e (mkAnd r.new s.new) (both r.to s.to) (both r.back s.back)
  | (``Or, #[a, b]) =>
    let (c, r) ← orSame a
    let (d, s) ← orSame b
    unless c || d do return none
    some <$> Rewritten.mk' e (mkOr r.new s.new) (fun h => mkAppM ``Or.imp #[r.to, s.to, h]) fun h => mkAppM ``Or.imp #[r.back, s.back, h]
  | (``Iff, #[a, b]) =>
    let (c, r) ← orSame a
    let (d, s) ← orSame b
    unless c || d do return none
    some <$> Rewritten.mk' e (mkIff r.new s.new)
      (fun h => do mkAppM ``Iff.intro #[← proofFun r.new fun x => return ap s.to (← mkAppM ``Iff.mp #[h, ap r.back x]),
        ← proofFun s.new fun y => return ap r.to (← mkAppM ``Iff.mpr #[h, ap s.back y])])
      fun h => do mkAppM ``Iff.intro #[← proofFun a fun x => return ap s.back (← mkAppM ``Iff.mp #[h, ap r.to x]),
        ← proofFun b fun y => return ap r.back (← mkAppM ``Iff.mpr #[h, ap s.to y])]
  | (``Exists, #[t, q]) =>
    withLocalDeclD (match q with | .lam n .. => n | _ => `x) t fun x => do
      let some r ← standard (q.beta #[x]) | return none
      let new ← mkAppM ``Exists #[← mkLambdaFVars #[x] r.new]
      some <$> Rewritten.mk' e new (fun h => do mkAppM ``Exists.imp #[← mkLambdaFVars #[x] r.to, h]) fun h => do mkAppM ``Exists.imp #[← mkLambdaFVars #[x] r.back, h]
  | _ =>
    let .forallE n t b bi := e | return none
    let (c, r) ← if ← isProp t then orSame t else pure (false, ← Rewritten.same t t)
    withLocalDecl n bi r.new fun x' => do
      let (d, s) ← orSame (b.instantiate1 (ap r.back x'))
      unless c || d do return none
      some <$> Rewritten.mk' e (← mkForallFVars #[x'] s.new) (fun h => do mkLambdaFVars #[x'] (ap s.to (ap h (ap r.back x')))) fun h => do
        let p := ap s.back (ap h x')
        withLocalDecl n bi t fun x => do mkLambdaFVars #[x] (p.replaceFVar x' (ap r.to x))

/-- A statement written in another way, with its proof. `back` is a function that turns a proof of it into one of the original. -/
structure Version where
  type : Expr
  value : Expr
  back : Expr

/-- The standard form of the statement `t` with the proof `v`: `standard` in each hypothesis and in the conclusion, and a hypothesis `A ∧ B` becomes two. -/
partial def standardForm (t v : Expr) : MetaM Version := do
  let w ← go t v
  return { type := ← instantiateMVars w.type, value := ← Core.betaReduce (← instantiateMVars w.value), back := ← Core.betaReduce (← instantiateMVars w.back) }
where
  go (t v : Expr) : MetaM Version := do
    let t := t.consumeMData
    if let .forallE n d b bi := t then
      let r ← if (← isProp d) && (← isClass? d).isNone then return ← hyp t v n d b bi else pure d
      return ← withLocalDecl n bi r fun x => do
        let w ← go (b.instantiate1 x) (v.beta #[x])
        let new ← mkForallFVars #[x] w.type
        return { type := new, value := ← mkLambdaFVars #[x] w.value, back := ← proofFun new fun h => do mkLambdaFVars #[x] (w.back.beta #[mkApp h x]) }
    match ← standard t with
    | none => return { type := t, value := v, back := ← proofFun t pure }
    | some r =>
      let v' := r.to.beta #[v]
      unless r.new.isForall do return { type := r.new, value := v', back := r.back }
      let w ← go r.new v'
      return { w with back := ← proofFun w.type fun h => return r.back.beta #[w.back.beta #[h]] }
  hyp (t v : Expr) (n : Name) (d b : Expr) (bi : BinderInfo) : MetaM Version := do
    let r ← match ← standard d with | some r => pure r | none => Rewritten.same d d
    let _ := t
    pieces n bi r.new fun ys p => do
      let old := r.back.beta #[p]
      let w ← go (b.instantiate1 old) (v.beta #[old])
      let new ← mkForallFVars ys w.type
      let back ← proofFun new fun h => do
        let q := w.back.beta #[mkAppN h ys]
        withLocalDecl n bi d fun x => do mkLambdaFVars #[x] (q.replaceFVars ys (← parts r.new (r.to.beta #[x])))
      return { type := new, value := ← mkLambdaFVars ys w.value, back }
  /-- Variables for the parts of a conjunction, and the proof of the whole from them. -/
  pieces {α : Type} (n : Name) (bi : BinderInfo) (d : Expr) (k : Array Expr → Expr → MetaM α) : MetaM α := do
    match d.consumeMData.getAppFnArgs with
    | (``And, #[a, b]) => pieces n bi a fun xs p => pieces n bi b fun ys q => do k (xs ++ ys) (← mkAppM ``And.intro #[p, q])
    | _ => withLocalDecl n bi d fun x => k #[x] x
  /-- Proofs of the parts of a conjunction. -/
  parts (d h : Expr) : MetaM (Array Expr) := do
    match d.consumeMData.getAppFnArgs with
    | (``And, #[a, b]) => return (← parts a (← mkAppM ``And.left #[h])) ++ (← parts b (← mkAppM ``And.right #[h]))
    | _ => return #[h]

/-! ## Unfolding -/

/-- May the definition `c` be unfolded for a comparison? Not if it is a type, an instance or a projection, if it is marked irreducible, or if what is
inside shows how something is built and not what it says: a recursion, a quotient, or the fields of a structure. -/
def mayUnfold (c : Name) : MetaM Bool := do
  let env ← getEnv
  let some (.defnInfo d) := env.find? c | return false
  if [``Ne, ``GT.gt, ``GE.ge, ``Not, ``id, ``autoParam, ``optParam, ``outParam, ``ite, ``dite].contains c then return false
  if (← isInstance c) || (← getProjectionFnInfo? c).isSome || (← isIrreducible c) || isMatcherCore env c then return false
  let toType ← forallTelescopeReducing d.type fun _ b => return b.isSort && !b.isProp
  if toType then return false
  if d.value.getUsedConstants.any fun k => isRecCore env k || isCasesOnRecursor env k || isBRecOnRecursor env k || isMatcherCore env k ||
      k.getPrefix == ``Quot || k.getPrefix == ``Quotient || k == ``WellFounded.fix then return false
  let body := d.value.getLambdaBody
  if let .const k _ := body.getAppFn then if env.isConstructor k && k.getPrefix != `Set then return false
  return true

/-- `e` with one layer of the definition at its head unfolded. -/
def unfoldHead? (e : Expr) : MetaM (Option Expr) := do
  let e := e.consumeMData
  let .const c _ := e.getAppFn | return none
  unless ← mayUnfold c do return none
  let some e' ← delta? e (· == c) | return none
  if e'.headBeta.isLambda then return none
  return some (← Core.betaReduce e')

/-- The statement `t` with the definition at the head of its conclusion unfolded by one layer. What it unfolds to may start with more hypotheses. -/
def unfoldConclusion (t : Expr) : MetaM (Option (Expr × Name)) := forallTelescope t fun xs b => do
  let some b' ← unfoldHead? b | return none
  let some c := b.consumeMData.getAppFn.constName? | return none
  return some (← mkForallFVars xs b', c)

/-- The statement `t` with the definitions `cs` unfolded by one layer, wherever they are. -/
def unfoldAll (t : Expr) (cs : Array Name) : MetaM Expr := do
  let t' ← Core.transform t (post := fun e => do
    let .const c _ := e.getAppFn | return .done e
    unless cs.contains c do return .done e
    let some e' ← delta? e (· == c) | return .done e
    if e'.headBeta.isLambda then return .done e
    return .done e'.headBeta)
  Core.betaReduce t'

/-- The proof `v` of a statement as a proof of `t`, to which the statement unfolds: with a variable for each hypothesis of `t`. -/
def expandTo (t v : Expr) : MetaM Expr := forallTelescope t fun xs _ => mkLambdaFVars xs (v.beta xs)

/-- The definitions at the heads of the hypotheses of `t`. -/
def hypHeads (t : Expr) : MetaM (Array Name) := forallTelescope t fun xs _ => xs.filterMapM fun x => do
  let d ← inferType x
  unless (← isProp d) && (← isClass? d).isNone do return none
  return d.consumeMData.getAppFn.constName?

end Paclib.Gen
