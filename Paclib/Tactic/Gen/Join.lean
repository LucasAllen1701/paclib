import Paclib.Tactic.Gen.Common
import Paclib.Tactic.AU.Run

/-!
# One lemma that covers several

The antiunifier of SPEC §7 joins statements that are the same up to the names of variables. Here two statements may also differ in
a constant, an operation, a relation, a numeral or a type. `joinFacts` looks for one lemma of which both are cases:

1. **Compare the statements** (`align`). Walk through both, as for two definitions (`Paclib.Tactic.Gen.Common`). Where they differ, there is a
   pair of parts. If one part is a variable of its statement, that statement is already general there. The other pairs are what the common lemma
   needs new variables for.
2. **Find the common lemma.** Being true of both cases does not make a general statement true, so it has to come with a proof. There are three ways:
   * `proofs`: compare the two proofs in the same way. Where they use different lemmas, the common lemma gets a hypothesis. This needs proofs of
     the same shape.
   * `generalize`: take one proof and turn the parts that differ into variables, with what the proof uses about them as
     hypotheses (`generalizeDecl`). The other proof is not looked at, so it can be of any shape.
   * `call`: state the common form of the statements, with the hypotheses that both have, and try to prove it by one call of a tactic.
3. **Get both statements back** (`cover`). The first one is a case by construction. For the other, each hypothesis of the common lemma has to be proved
   for the other parts: from its own hypotheses, from the lemmas that its proof uses, from a lemma with the corresponding name
   (`Set.mem_Ioo` for `Set.mem_Icc`), or by a call of a tactic.

The kernel checks the common lemma and both cases. The rules of SPEC §9.4 decide whether it is kept.
-/

namespace Paclib.Gen

open Lean Meta Elab

/-- A theorem to join with others: a constant of the environment. A step of a proof is added as one first. -/
structure Fact where
  name : Name
  /-- what a person would call it -/
  label : String := toString name
  /-- other names of the same theorem, when this one is a copy of it -/
  also : Array Name := #[]
deriving Inhabited

/-- Run with a budget of its own, in thousands of heartbeats. What `k` did to the metavariables is undone when it fails. -/
def attemptWith {α : Type} (heartbeats : Nat) (k : MetaM α) : MetaM (Except String α) := do
  let s ← saveState
  tryCatchRuntimeEx
    (try
      let a ← withCurrHeartbeats <| withTheReader Core.Context (fun c => { c with maxHeartbeats := heartbeats * 1000 }) k
      return .ok a
    catch ex => if ex.isRuntime then throw ex else do
      let m ← ex.toMessageData.toString
      s.restore
      return .error m)
    fun ex => do
      let m ← ex.toMessageData.toString
      s.restore
      return .error s!"out of time: {(m.take 60).toString}"

/-! ## Comparing two statements -/

/-- A pair of parts in which two statements differ, each as a function of the variables of its statement. -/
structure Part where
  left : Expr
  right : Expr
  name : Name
deriving Inhabited

structure Alignment where
  /-- all pairs, those with a variable on one side too -/
  parts : Array Part
  /-- the pairs with a constant on both sides -/
  differ : Array Part
  /-- `differ`, for reading -/
  shown : Array (String × String)
  /-- the conclusions differ in nothing: all of `differ` is in the hypotheses -/
  sameConclusion : Bool
  /-- the common form of the conclusions keeps this many constants -/
  kept : Nat
  /-- … and this many are in the first conclusion -/
  total : Nat
  /-- the same with the hypotheses counted in, for the shorter of the two statements -/
  keptAll : Nat := 0
  totalAll : Nat := 0
  /-- the common form with the hypotheses that both have, closed over the parts, and the parts it is closed over on each side
  (as functions of the variables) -/
  form : Expr
  formLeft : Array Expr
  formRight : Array Expr
deriving Inhabited

/-- How many constants there are in a term, with repetition, instances and types aside. -/
def countConsts (e : Expr) : MetaM Nat := do
  return (← contents e).fold (init := 0) fun n k m => if k.isConst && !isLogical' k.constName! then n + m else n
where
  isLogical' (n : Name) : Bool :=
    [``Eq, ``Ne, ``HEq, ``Iff, ``And, ``Or, ``Not, ``Exists, ``True, ``False, ``id, ``Membership.mem, ``OfNat.ofNat].contains n

/-- The variables of a comparison with the ones that their types mention first, and `es` written with them. The new variables are in scope for `k`. -/
def withHoles {α : Type} (st : AUState) (es : Array Expr) (k : Array Hole → Array Expr → Array Expr → MetaM α) : MetaM α := do
  let es ← es.mapM (instantiateMVars ·)
  let rec visit (fuel : Nat) (m : MVarId) (acc : Array Hole) : MetaM (Array Hole) := do
    let fuel + 1 := fuel | throwError "circular types"
    if acc.any (·.mvar.mvarId! == m) then return acc
    let some h := st.holes.find? (·.mvar.mvarId! == m) | throwError "an unknown variable"
    let mut acc := acc
    for m' in ((← instantiateMVars h.type).collectMVars {}).result do acc ← visit fuel m' acc
    return acc.push h
  let mut order : Array Hole := #[]
  for e in es do
    for m in (e.collectMVars {}).result do order ← visit 1000 m order
  let rec close (i : Nat) (order : Array Hole) (news : Array Expr) (used : List Name) : MetaM α := do
    let sub (e : Expr) : Expr := e.replace fun e =>
      if e.isMVar then (order.findIdx? (·.mvar == e)).bind (news[·]?) else none
    if h : i < order.size then
      let o := order[i]
      let t := sub (← instantiateMVars o.type)
      let inst := (← isClass? t).isSome
      let base := o.name.eraseMacroScopes
      let mut n := base
      let mut k := 1
      while used.contains n do
        k := k + 1
        n := base.appendAfter s!"_{k}"
      withLocalDecl n (if inst then .instImplicit else .default) t fun x => close (i + 1) order (news.push x) (n :: used)
    else k order news (es.map sub)
  termination_by order.size - i
  close 0 order #[] []

/-- How many variables of a comparison stand for something else than a variable on both sides. -/
def AUState.contentCost (s : AUState) : Nat :=
  (s.holes.filter fun h => !(h.left.isFVar && h.right.isFVar)).size

/-- Compare the statements `s` and `t`. An exception if they have no common form. -/
def align (s t : Expr) : MetaM Alignment :=
  forallTelescope s fun xs a => forallTelescope t fun ys b => do
    let act : AUM (Expr × Array Expr × Nat) := do
      let e ← au a b
      -- hypotheses that both have: each of the first with the one of the second that needs the fewest new variables
      let mut hyps := #[]
      let hyp (x : Expr) : MetaM Bool := do
        let t ← inferType x
        return (← isProp t) && (← isClass? t).isNone
      let inConclusion := (← get).holes.size
      let mut free ← ys.filterM fun y => (hyp y : MetaM Bool)
      for x in xs do
        unless ← hyp x do continue
        let tx ← inferType x
        let s0 ← get
        let mut best : Option (Expr × AUState × Expr) := none
        for y in free do
          set { s0 with failed := (← get).failed }
          try
            let h ← au tx (← inferType y)
            let s ← get
            -- two hypotheses with nothing in common are not one
            if !h.getAppFn.isMVar && s.contentCost ≤ s0.contentCost + 1 &&
                best.all (fun (_, s', _) => s.contentCost < s'.contentCost || s.contentCost == s'.contentCost && s.cost < s'.cost) then
              best := some (h, s, y)
          catch ex => if ex.isRuntime then throw ex
        match best with
        | some (h, s, y) =>
          set { s with failed := (← get).failed }
          free := free.erase y
          hyps := hyps.push h
        | none => set { s0 with failed := (← get).failed }
      return (e, hyps, inConclusion)
    let ctx : AUContext := {
      unfoldL := fun _ => false, unfoldR := fun _ => false, descend := true, deep := true
      baseLCtx := ← getLCtx, baseInsts := ← getLocalInstances }
    let ((e, hyps, inConclusion), st) ← (act.run ctx).run {}
    let e ← instantiateMVars e
    let hyps ← hyps.mapM (instantiateMVars ·)
    let isInst (h : Hole) : MetaM Bool := return (← isClass? (← inferType h.left)).isSome || (← isClass? (← inferType h.right)).isSome
    let mut parts := #[]
    let mut differ := #[]
    let mut shown := #[]
    let mut sameConclusion := true
    for (h, i) in st.holes.zipIdx do
      if (← isInst h) || (← isProof h.left) then continue
      let p : Part := { left := ← mkLambdaFVars xs h.left, right := ← mkLambdaFVars ys h.right, name := h.name.eraseMacroScopes }
      parts := parts.push p
      unless xs.contains h.left || ys.contains h.right do
        differ := differ.push p
        if i < inConclusion then sameConclusion := false
        shown := shown.push (toString (← ppExpr h.left), toString (← ppExpr h.right))
    -- the common form as a closed statement; each variable comes after those that its type mentions
    let body := hyps.foldr (fun h r => mkForall `h .default h r) e
    let (form, order) ← withHoles st #[body] fun order news es => return (← mkForallFVars news es[0]!, order)
    let ce ← countConsts e
    let hypsCount (xs : Array Expr) : MetaM Nat := do
      (← xs.filterM hyp').foldlM (fun n x => return n + (← countConsts (← inferType x))) 0
    let keptAll ← hyps.foldlM (fun n h => return n + (← countConsts h)) ce
    let totalAll := min ((← countConsts a) + (← hypsCount xs)) ((← countConsts b) + (← hypsCount ys))
    return { parts, differ, shown, sameConclusion, form, keptAll, totalAll, kept := ce, total := ← countConsts a
             formLeft := ← order.mapM fun h => mkLambdaFVars xs h.left
             formRight := ← order.mapM fun h => mkLambdaFVars ys h.right }
where
  hyp' (x : Expr) : MetaM Bool := do
    let t ← inferType x
    return (← isProp t) && (← isClass? t).isNone

def Alignment.swap (a : Alignment) : Alignment :=
  let turn (p : Part) : Part := { p with left := p.right, right := p.left }
  { a with parts := a.parts.map turn, differ := a.differ.map turn, shown := a.shown.map fun (x, y) => (y, x)
           formLeft := a.formRight, formRight := a.formLeft }

/-! ## Proving what a case needs -/

/-- `e` without the constants that a tactic made on the side and that `env` does not have. -/
partial def inlineNew (env : Environment) (e : Expr) : MetaM Expr := do
  let now ← getEnv
  if e.getUsedConstants.all env.contains then return e
  Core.transform e (pre := fun e => do
    let .const n us := e.getAppFn | return .continue
    if env.contains n then return .continue
    let some ci := now.find? n | return .continue
    let some v := ci.value? (allowOpaque := true) | return .continue
    return .visit ((v.instantiateLevelParams ci.levelParams us).beta e.getAppArgs))

/-- A proof of `t` by the tactic text `s`. -/
def byTactic (t : Expr) (s : String) (heartbeats : Nat := 20000) : MetaM (Option Expr) := do
  let .ok stx := Parser.runParserCategory (← getEnv) `tactic s!"({s})" | return none
  let env ← getEnv
  let msgs ← Core.getMessageLog
  -- without information for an editor: linters read it and would speak about the call
  let r ← attemptWith heartbeats <| Elab.withEnableInfoTree false do
    let mv ← mkFreshExprSyntheticOpaqueMVar t
    let gs ← (Term.withoutErrToSorry do Tactic.run mv.mvarId! (Tactic.evalTactic stx)).run'
    let e ← instantiateMVars mv
    let e ← inlineNew env e
    if !gs.isEmpty || e.hasSyntheticSorry || e.hasSorry || e.hasExprMVar then throwError "not proved"
    return e
  setEnv env
  Core.setMessageLog msgs
  return r.toOption

/-- Names like `n` with the words for the first constant replaced by those for the second: `Set.mem_Ioo` from `Set.mem_Icc`, for `Set.Icc` and
`Set.Ioo`. -/
def twinNames (env : Environment) (n : Name) (swaps : Array (Name × Name)) : Array Name := Id.run do
  let mut out := #[]
  for (c, d) in swaps do
    let (.str p s, .str q t) := (c, d) | continue
    -- the names that a lemma uses for a constant: `lt` for `LT.lt`, `strictMono` for `StrictMono`
    let forms (s : String) : List String := [s, s.decapitalize]
    for (a, b) in (forms s).zip (forms t) do
      let go (x : Name) : Name := Id.run do
        let .str y z := x | return x
        let y := if y == c then d else if y == p && p != q && !p.isAnonymous then q else y
        return .str y (z.replace a b)
      let m := go n
      if m != n && env.contains m && !out.contains m then out := out.push m
      if let .str y z := n then
        let m := Name.str y (z.replace a b)
        if m != n && env.contains m && !out.contains m then out := out.push m
  return out

/-- Close `g` with the constant `c`: applied as it is, or turned around. What it needs has to be a hypothesis, or true by
`simp`. -/
def closeWith (g : MVarId) (c : Name) : MetaM Bool := do
  let s ← saveState
  let (_, g) ← g.intros
  g.withContext do
    for turn in [false, true] do
      try
        let e ← mkConstWithFreshMVarLevels c
        let gs ← if turn then do
            let (ms, _, t) ← forallMetaTelescopeReducing (← inferType e)
            let p := mkAppN e ms
            let p ← if t.isAppOf ``Iff then mkAppM ``Iff.symm #[p] else mkAppM ``Eq.symm #[p]
            pure ((← g.apply p) ++ (ms.map (·.mvarId!)).toList)
          else g.apply e { allowSynthFailures := true }
        for h in gs do
          unless ← h.isAssigned do
            h.withContext do
              if (← isClass? (← h.getType)).isSome then h.assign (← synthInstance (← h.getType))
              else unless ← h.assumptionCore do
                -- a side condition without unknowns, such as `1 ≠ 0`
                let t ← instantiateMVars (← h.getType)
                if t.hasExprMVar || !(← isProp t) then throwError "open"
                let some p ← byTactic t "first | trivial | simp; done" 300 | throwError "open"
                h.assign p
        return true
      catch ex =>
        s.restore
        if ex.isRuntime then throw ex
    return false

/-- What a proof may use for a case: `hints` are tried first, `lemmas` are what the other proof uses. -/
structure Tools where
  hints : Array Name := #[]
  lemmas : Array Name := #[]
  /-- the facts that are being joined: a case must not be proved from itself -/
  banned : Array Name := #[]

/-- A proof of `t` in the current context. -/
def discharge (t : Expr) (tools : Tools) : MetaM (Option Expr) := do
  let t ← Core.betaReduce (← instantiateMVars t)
  let ok (e : Expr) : Bool := !e.getUsedConstants.any tools.banned.contains
  -- by unfolding
  let refl ← attemptWith 10000 <| forallTelescope t fun xs b => do
    let p ← match b.getAppFnArgs with
      | (``Eq, #[_, x, y]) => if ← withReducibleAndInstances (isDefEq x y) then mkEqRefl x else throwError ""
      | (``Iff, #[x, y]) => if ← withReducibleAndInstances (isDefEq x y) then pure (mkApp (mkConst ``Iff.refl) x) else throwError ""
      | _ => throwError ""
    mkLambdaFVars xs p
  if let .ok p := refl then return some p
  for c in tools.hints ++ tools.lemmas do
    if tools.banned.contains c then continue
    let r ← attemptWith 5000 do
      let m ← mkFreshExprSyntheticOpaqueMVar t
      unless ← closeWith m.mvarId! c do throwError ""
      let e ← instantiateMVars m
      if e.hasExprMVar then throwError ""
      return e
    if let .ok p := r then return some p
  let env ← getEnv
  let ls := (tools.hints ++ tools.lemmas).filter fun l => !tools.banned.contains l && !AU.internalLemma l && !AU.plumbingLemma l && !isPrivateName l
  let good ← (ls.extract 0 10).filterM AU.grindAccepts
  let list (ls : Array Name) : String := if ls.isEmpty then "" else s!" [{", ".intercalate (ls.map fun l => s!"_root_.{l}").toList}]"
  let _ := env
  for s in ["intros; omega", "intros; simp", s!"intros; simp_all{list (ls.extract 0 10)}", s!"intros; grind{list good}", "decide"] do
    if let some p ← byTactic t s then if ok p then return some p
  return none

/-! ## A case of a general lemma -/

/-- A general lemma that is not in the environment yet, with what its binders stand for in the first fact. -/
structure Candidate where
  way : String
  result : Result
  /-- for each binder of the general lemma, what it is in the first fact, as a function of the variables of that fact. -/
  args : Array Expr
  /-- the same for the second fact, where it is known -/
  other : Array (Option Expr) := #[]
deriving Inhabited

/-- The `swaps` for `twinNames`: the constants at the heads of the parts. -/
def headSwaps (ps : Array Part) : Array (Name × Name) :=
  ps.filterMap fun p => do
    let c ← p.left.getLambdaBody.eta.getAppFn.constName?
    let d ← p.right.getLambdaBody.eta.getAppFn.constName?
    if c == d then none else some (c, d)

/-- The statement of `b` as a case of the candidate: a proof of it, closed. `known` gives for a binder of the candidate the term to use, over the variables
of `b`. -/
def cover (cand : Candidate) (b : Name) (parts : Array Part) (tools : Tools) : MetaM Expr := do
  let ci ← getConstInfo b
  let r := cand.result
  let env ← getEnv
  let e ← forallTelescope ci.type fun ys c => do
    let ls ← r.levelParams.mapM fun _ => mkFreshLevelMVar
    let g := mkConst r.name ls
    let mut t := r.type.instantiateLevelParams r.levelParams ls
    let mut ms : Array Expr := #[]
    let mut kinds : Array BinderInfo := #[]
    for i in [0:cand.args.size] do
      let .forallE n d body bi := t | throwError "fewer binders than expected"
      let m ← mkFreshExprMVar (some d) .natural n
      let v? := match cand.other[i]? with
        | some (some v) => some (v.beta ys)
        | _ => (parts.find? (·.left == cand.args[i]!)).map (·.right.beta ys)
      if let some v := v? then
        unless bi.isInstImplicit || (← isProp d) && cand.other.isEmpty do
          unless ← isDefEq (← inferType v) d do
            throwError "{n} would be{indentExpr v}\nof the wrong type{indentExpr (← instantiateMVars d)}"
          unless ← isDefEq m v do throwError "{n} does not fit"
      ms := ms.push m
      kinds := kinds.push bi
      t := body.instantiate1 m
    let concl ← Core.betaReduce (← instantiateMVars t)
    unless ← withReducibleAndInstances (isDefEq concl c) do
      unless ← isDefEq concl c do
        throwError "the conclusion becomes{indentExpr concl}\nand not{indentExpr c}"
      -- `∅ ×ˢ t = ∅` is a case of `s ×ˢ ∅ = ∅` only because all four sides unfold to `∅`
      if let some (_, l, r) := c.eq? then
        if ← isDefEq l r then throwError "it is a case only by unfolding: both sides of{indentExpr c}\nare the same by definition"
    -- instances, then hypotheses that are there, then the ones that have to be proved
    for m in ms, bi in kinds do
      if bi.isInstImplicit then
        let d ← instantiateMVars (← inferType m)
        let i ← try synthInstance d catch _ =>
          throwError "no instance of{indentExpr d}"
        unless ← isDefEq m i do throwError "another instance of{indentExpr d}"
    let isOpen (m : Expr) : MetaM Bool := return (← instantiateMVars m).getAppFn.isMVar
    let props ← ms.filterM fun m => do isProp (← inferType m)
    for m in props do
      if ← isOpen m then
        let d ← Core.betaReduce (← instantiateMVars (← inferType m))
        for y in ys do
          let ty ← inferType y
          if ← isProp ty then
            if ← withReducibleAndInstances (isDefEq d ty) then
              m.mvarId!.assign y
              break
    -- a variable that the statement does not mention: any of its type will do
    for m in ms do
      if (← isOpen m) && !props.contains m then
        let d ← instantiateMVars (← inferType m)
        unless d.hasExprMVar do
          for y in ys do
            if ← withReducibleAndInstances (isDefEq (← inferType y) d) then
              discard <| isDefEq m y
              break
    for m in ms do
      if (← isOpen m) && !props.contains m then throwError "{← m.mvarId!.getTag} is not determined"
    let swaps := headSwaps parts
    for i in [0:ms.size] do
      let m := ms[i]!
      if props.contains m && (← isOpen m) then
        let d ← Core.betaReduce (← instantiateMVars (← inferType m))
        if d.hasExprMVar then throwError "not determined:{indentExpr d}"
        let old := cand.args[i]!.getUsedConstants
        let hints := old.flatMap (twinNames env · swaps)
        let some p ← discharge d { tools with hints := hints ++ old.filter fun c => (env.find? c).any (·.isTheorem) }
          | throwError "not proved:{indentExpr d}"
        unless ← isDefEq m p do throwError "a proof does not fit"
    let v ← instantiateMVars (← mkLambdaFVars ys (mkAppN g ms))
    if v.hasExprMVar then throwError "something is not determined"
    return v
  -- levels that nothing fixes
  let e ← instantiateMVars e
  let fix (l : Level) : Level := (l.substParams fun _ => none).replace fun | .mvar _ => some .zero | _ => none
  return e.replace fun
    | .const n us => some (.const n (us.map fix))
    | .sort l => some (.sort (fix l))
    | _ => none

/-! ## The three ways to a common lemma -/

/-- The result of closing `value : type` over `xs`, as `generalizeDecl` gives it. `kinds` says for each variable what kind of new binder it is, and `none` for
one that stands for a variable of the original. -/
def mkResult (source name : Name) (xs : Array Expr) (kinds : Array (Option Kind)) (origs : Array Expr) (type value : Expr) : MetaM Result := do
  let type ← instantiateMVars (← mkForallFVars xs type)
  let value ← instantiateMVars (← mkLambdaFVars xs value)
  let ps := (collectLevelParams (collectLevelParams {} type) value).params.toList
  let ci ← getConstInfo source
  let new ← (Array.range xs.size).filterMapM fun i => do
    let some k := kinds[i]! | return none
    let d ← xs[i]!.fvarId!.getDecl
    return some { name := d.userName, kind := k, type := d.type, orig := origs[i]! }
  let link ← forallTelescope ci.type fun ys _ => mkLambdaFVars ys (mkAppN (mkConst name (ps.map .param)) (origs.map (·.beta ys)))
  let head := value.consumeMData.getLambdaBody.consumeMData.getAppFn
  let trivial := match head with
    | .bvar i => i < xs.size && (kinds[xs.size - 1 - i]!).any (·.isProof)
    | _ => false
  return { source, name, isTheorem := true, levelParams := ps, type, value, new, link, trivial }

/-- What a hypothesis stands for: a lemma, or a piece of the proof. -/
def kindOfProof (env : Environment) (v : Expr) : Kind :=
  match v.getLambdaBody.consumeMData.getAppFn with
  | .const n _ => if (env.find? n).any (·.isTheorem) && !isAuxTheorem env n && !isPlumbing n then .lemma else .step
  | _ => .step

/-- The way `proofs`: compare the two proofs. -/
def viaProofs (a b name : Name) : MetaM Candidate := do
  let ca ← getConstInfo a
  let cb ← getConstInfo b
  let some va := ca.value? (allowOpaque := true) | throwError "{a} has no proof"
  let some vb := cb.value? (allowOpaque := true) | throwError "{b} has no proof"
  if ProofAU.esize va 20001 > 20000 || ProofAU.esize vb 20001 > 20000 then throwError "the proofs are too long to compare"
  let env ← getEnv
  let (type, value, kinds, lefts, rights) ← forallTelescope ca.type fun xs ta => forallTelescope cb.type fun ys tb => do
    let act : AUM (Expr × Expr) := do
      let t ← au ta tb
      return (t, ← au (va.beta xs) (vb.beta ys))
    let ctx : AUContext := {
      unfoldL := fun _ => false, unfoldR := fun _ => false, descend := true, deep := true
      baseLCtx := ← getLCtx, baseInsts := ← getLocalInstances }
    let ((t, v), st) ← (act.run ctx).run {}
    withHoles st #[t, v] fun order news es => do
      let kinds ← order.mapM fun h => do
        if xs.contains h.left && ys.contains h.right then return none
        if (← isClass? (← inferType h.left)).isSome then return some Kind.inst
        if ← isProof h.left then
          return some (match kindOfProof env h.left, kindOfProof env h.right with
            | .lemma, _ | _, .lemma => .lemma
            | _, _ => .step)
        return some .data
      unless ← isDefEq (← inferType es[1]!) es[0]! do throwError "the common proof does not prove the common statement"
      return (← mkForallFVars news es[0]!, ← mkLambdaFVars news es[1]!, kinds,
        ← order.mapM fun h => mkLambdaFVars xs h.left, ← order.mapM fun h => mkLambdaFVars ys h.right)
  -- this also settles the universe levels that the walk left open
  check type
  check value
  let (es, _) ← nameLevels "u_" #[type, value]
  forallBoundedTelescope es[0]! kinds.size fun xs t => do
    let r ← mkResult a name xs kinds lefts t (es[1]!.beta xs)
    return { way := "proofs", result := r, args := lefts, other := rights.map some }

/-- The way `generalize`: turn what differs into variables in the proof of `a`. -/
def viaGeneralize (a name : Name) (al : Alignment) : MetaM Candidate := do
  for p in al.differ do
    unless p.left.getLambdaBody.getAppFn.isConst do throwError "a part that is not a constant applied to arguments"
  let r ← if al.differ.isEmpty then do
      -- the first statement covers the second as it is
      let ci ← getConstInfo a
      let ls := ci.levelParams
      forallTelescope ci.type fun xs t =>
        return { source := a, name, isTheorem := true, levelParams := ls, type := ci.type, value := mkConst a (ls.map .param)
                 new := #[], link := ← mkLambdaFVars xs (mkAppN (mkConst name (ls.map .param)) xs), trivial := let _ := t; false }
    else generalizeDecl a name #[] {} fun params => return al.differ.map fun p => (p.left.beta params, some p.name)
  let args ← lambdaTelescope r.link fun xs b => b.getAppArgs.mapM (mkLambdaFVars xs ·)
  return { way := if al.differ.isEmpty then "case" else "generalize", result := r, args }

/-- The way `call`: the common form of the statements, proved by one call. -/
def viaCall (a b name : Name) (al : Alignment) : MetaM Candidate := do
  let env ← getEnv
  let ca ← getConstInfo a
  let cb ← getConstInfo b
  let (f, ps) ← nameLevels "u_" #[al.form]
  let form := f[0]!
  let _ := ps
  let val (c : ConstantInfo) := (c.value? (allowOpaque := true)).getD (mkConst ``True)
  let ls := (AU.instanceLemmas env (val ca) (val cb)).filter fun l => l != a && l != b && !AU.internalLemma l && !isPrivateName l
  let defs := AU.instanceDefs env (val ca) (val cb)
  let good ← ((defs ++ ls).extract 0 14).filterM AU.grindAccepts
  let list (ls : Array Name) : String := if ls.isEmpty then "" else s!" [{", ".intercalate (ls.map fun l => s!"_root_.{l}").toList}]"
  let mut proof : Option Expr := none
  for s in [s!"intros; grind{list good}", s!"intros; simp_all{list (ls.extract 0 10)}", "intros; omega"] do
    if proof.isNone then
      if let some p ← withLCtx {} {} (byTactic form s 50000) then
        unless p.getUsedConstants.any fun c => c == a || c == b do proof := some p
  let some p := proof | throwError "no call proves the common form of the statements"
  let k := al.formLeft.size
  forallBoundedTelescope form k fun xs t => do
    let isVar (e : Expr) : Bool := e.getLambdaBody.isBVar
    let kinds ← (Array.range k).mapM fun i => do
      if (← isClass? (← inferType xs[i]!)).isSome then return some Kind.inst
      return if isVar al.formLeft[i]! && isVar al.formRight[i]! then none else some Kind.data
    let r ← mkResult a name xs kinds al.formLeft t (p.beta xs)
    -- the hypotheses of the common form come after the parts; in each statement they are found by looking
    let n := r.type.getForallBinderNames.length
    let dummy := mkConst `_hyp
    return { way := "call", result := r, args := al.formLeft ++ Array.replicate (n - k) dummy, other := al.formRight.map some }

/-! ## Joining -/

/-- A common lemma with its cases. -/
structure Joined where
  way : String
  result : Result
  /-- the covered facts, and for each the proof from the common lemma -/
  cases : Array (Fact × Expr)
  /-- why the rules of SPEC §9.4 do not keep it -/
  weak : Option String
  shown : Array (String × String) := #[]
deriving Inhabited

/-- How many hypotheses a statement has. -/
def countHyps (t : Expr) : MetaM Nat := forallTelescope t fun xs _ => return (← xs.filterM fun x => do isProp (← inferType x)).size

/-- Fewer new hypotheses are better, then fewer new variables, then fewer hypotheses at all; a lemma that the rules do not keep comes last. -/
def Joined.cost (j : Joined) : MetaM Nat := do
  let hyps := (j.result.new.filter (·.kind.isProof)).size
  let data := (j.result.new.filter fun b => !b.kind.isProof && b.kind != .inst).size
  return (if j.weak.isSome then 10000 else 0) + 100 * hyps + 20 * data + 2 * (← countHyps j.result.type) + (if j.way == "call" then 1 else 0)

/-- Add the common lemma and a theorem for each case to the environment. The kernel checks them. -/
def Joined.add (j : Joined) (caseName : Nat → Name) : MetaM Unit := withOptions (Elab.async.set · false) do
  addDecl (← j.result.decl)
  for ((f, p), i) in j.cases.zipIdx do
    let ci ← getConstInfo f.name
    addDecl <| .thmDecl { name := caseName i, levelParams := ci.levelParams, type := ci.type, value := p }

/-- Is the hypothesis `t` a plain property of the new variables `new`, such as `0 < n` or `∀ i k, f (g i k) = i`: it is about nothing else than
them, and it is short? -/
def isPlainProperty (new : Array Expr) (t : Expr) : MetaM Bool := do
  let fvs := (collectFVars {} t).fvarIds.map mkFVar
  if ProofAU.esize t 61 > 60 then return false
  let mut some_ := false
  for x in fvs do
    let ty ← inferType x
    if ty.isSort || (← isClass? ty).isSome then continue
    unless new.contains x do return false
    some_ := true
  return some_

/-- Does the hypothesis `t` say what one of the new variables `new` is, as `c = x` does? Then putting it in gives the original back. -/
def isDefining (new : Array Expr) (t : Expr) : MetaM Bool := forallTelescope t fun _ b => do
  let some (_, x, y) := b.eq? | return false
  let is (x y : Expr) : Bool :=
    let f := x.getAppFn
    new.contains f && x.getAppArgs.all (·.isFVar) && !y.containsFVar f.fvarId!
  return is x y || is y x

/-- Is `t` left over from how a proof was written, and nothing that a person would assume: an equation of propositions, or an equation of two variables? -/
def isLeftover (t : Expr) : MetaM Bool := forallTelescope t fun _ b => do
  let some (_, x, y) := b.eq? | return false
  return (x.isFVar && y.isFVar) || (← isProp x)

/-- Does the common lemma say more than once what each statement says once: has it more variables than the longer of the two statements, beyond one for
each part that differs? That happens when the two proofs use one variable in two ways. -/
def hasDoubles (r : Result) (types : Array Expr) (parts : Nat) : MetaM Bool := do
  let count (t : Expr) : MetaM Nat := forallTelescope t fun xs _ => return (← xs.filterM fun x => do
    let d ← inferType x
    return !d.isSort && !(← isProp d) && (← isClass? d).isNone).size
  let most ← types.foldlM (fun n t => return max n (← count t)) 0
  return (← count r.type) > most + parts

/-- Is a new hypothesis much longer than what the lemma says? Lengths as printed, since that is what a person reads. -/
def hasLongHyp (r : Result) : MetaM Bool := forallTelescope r.type fun xs b => do
  let len (e : Expr) : MetaM Nat := return (toString (← ppExpr e)).length
  let b ← len b
  xs.anyM fun x => do
    let n ← x.fvarId!.getUserName
    unless r.new.any fun h => h.name == n && h.kind.isProof do return false
    let l ← len (← inferType x)
    return l > 180 && l > 3 * b

/-- Why the rules for general lemmas of SPEC §9.4 do not keep a common lemma, if they do not. They speak of one original. Here each hypothesis has
been proved for two different constants, so one that is a plain property of the new variables stays, even if it was a step of the proof. -/
def judge (r : Result) : MetaM (Option String) := do
  if r.trivial then return some "the proof is one of the new hypotheses"
  let bad ← forallTelescope r.type fun xs _ => do
    let named ← xs.filterMapM fun x => do
      let n ← x.fvarId!.getUserName
      return (r.new.find? (·.name == n)).map (x, ·)
    let data := (named.filter fun (_, b) => !b.kind.isProof && b.kind != .inst).map (·.1)
    named.anyM fun (x, b) => do
      return b.kind == .step && !(← isPlainProperty data (← inferType x))
  if bad then return some "a new hypothesis is a step of the proof"
  let left ← forallTelescope r.type fun xs _ => xs.anyM fun x => do
    let n ← x.fvarId!.getUserName
    return r.new.any (fun b => b.name == n && b.kind.isProof) && (← isLeftover (← inferType x))
  if left then return some "a new hypothesis is left over from the proof"
  let defining ← forallTelescope r.type fun xs _ => do
    let named (p : Kind → Bool) : MetaM (Array Expr) := xs.filterM fun x => do
      let n ← x.fvarId!.getUserName
      return r.new.any fun b => b.name == n && p b.kind
    let data ← named fun k => !k.isProof && k != .inst
    (← named (·.isProof)).anyM fun h => do isDefining data (← inferType h)
  if defining then return some "a new hypothesis says what a new variable is"
  if (← r.nearest) ≥ nearLimit then return some "a new hypothesis is nearly the theorem"
  if ← hasLongHyp r then return some "a new hypothesis is much longer than the theorem"
  return none

/-- Is the proof one call of a lemma, applied to variables and hypotheses only, or does it use one lemma at most? Then the lemma says nothing that
this one does not say. -/
def isShallow (value : Expr) : MetaM Bool := lambdaTelescope value fun xs b => do
  let env ← getEnv
  let used := (AU.lemmasDeep env value).filter fun c => !AU.plumbingLemma c && !AU.internalLemma c && !(`Paclib.Join).isPrefixOf c
  if used.size ≤ 1 then return true
  let b := b.consumeMData.headBeta
  let .const n _ := b.getAppFn | return false
  unless (env.find? n).any (·.isTheorem) && !isPlumbing n && !isAuxTheorem env n do return false
  for a in b.getAppArgs do
    if ← isProof a then
      if (← isClass? (← inferType a)).isSome then continue
      unless xs.contains a.consumeMData.getLambdaBody.getAppFn do return false
  return true

/-- Try the candidate on both facts. -/
def finishCandidate (c : Candidate) (a b : Fact) (al : Alignment) (tools : Tools) : MetaM Joined := do
  let env ← getEnv
  try
    withOptions (Elab.async.set · false) do addDecl (← c.result.decl)
    let own ← cover { c with other := c.args.map fun e => if e.isConstOf `_hyp then none else some e } a.name #[] tools
    let theirs ← cover c b.name al.parts tools
    let weak ← match ← judge c.result with
      | some w => pure (some w)
      | none =>
        if ← hasDoubles c.result #[(← getConstInfo a.name).type, (← getConstInfo b.name).type] al.differ.size then
          pure (some "it has a variable twice that the statements have once")
        else pure none
    let j : Joined := { way := c.way, result := c.result, cases := #[(a, own), (b, theirs)], weak, shown := al.shown }
    setEnv env
    j.add fun i => c.result.name ++ Name.mkSimple s!"case_{i}"
    return j
  finally setEnv env

/-- Does the lemma `j` follow from the lemma `i`: is it `i` applied to something, with the hypotheses of `i` proved from those of `j`? -/
def Joined.covers (i j : Joined) (tools : Tools) (heartbeats : Nat := 50000) : MetaM Bool := do
  let env ← getEnv
  let other := i.result.name ++ `other
  let r ← attemptWith heartbeats do
    withOptions (Elab.async.set · false) do
      addDecl (← i.result.decl)
      addDecl (← { j.result with name := other }.decl)
    let n := (← lambdaTelescope i.result.link fun _ b => return b.getAppNumArgs)
    let p ← cover { way := i.way, result := i.result, args := Array.replicate n (mkConst `_hyp) } other #[] { tools with banned := tools.banned.push other }
    let ci ← getConstInfo other
    withOptions (Elab.async.set · false) do
      addDecl <| .thmDecl { name := other ++ `case, levelParams := ci.levelParams, type := ci.type, value := p }
  setEnv env
  return r matches .ok _

/-- Look for lemmas that cover `a` and `b`. Returns the best one first, and for each way that failed the reason. The proof of `a` and the proof
of `b` can each give a general lemma. Without `tryAsIs`, hypotheses that differ always get a variable: when conclusions were unfolded, such as
`f a = f b → a = b`, the hypothesis is a part of what the statement says. If one of the two follows from the other, only the stronger one is returned, and if neither does, both are. -/
def joinFacts (a b : Fact) (al : Alignment) (name : Name) (heartbeats : Nat := 200000) (tryAsIs : Bool := true) : MetaM (Array Joined × Array (String × String)) := do
  let env ← getEnv
  let lemmasOf (n : Name) : MetaM (Array Name) := do
    let v := ((← getConstInfo n).value? (allowOpaque := true)).getD (mkConst ``True)
    return (AU.lemmasDeep env v).filter (!AU.plumbingLemma ·)
  let banned := #[a.name, b.name] ++ a.also ++ b.also
  let toolsA : Tools := { lemmas := ← lemmasOf a.name, banned }
  let toolsB : Tools := { lemmas := ← lemmasOf b.name, banned }
  let mut best : Option Joined := none
  let mut bestCost := 0
  let mut general : Array Joined := #[]
  let mut why := #[]
  let ways : Array (String × MetaM Joined) :=
    let back := al.swap
    let gen := #[("generalize the first", do finishCandidate (← viaGeneralize a.name name al) a b al toolsB),
      ("generalize the second", do finishCandidate (← viaGeneralize b.name name back) b a back toolsA)]
    -- if only the hypotheses differ, one may just need more than the other
    let asIs (al : Alignment) : Alignment := { al with differ := #[] }
    let one := if al.differ.isEmpty || !al.sameConclusion || !tryAsIs then #[] else
      #[("the first covers the second", do finishCandidate (← viaGeneralize a.name name (asIs al)) a b al toolsB),
        ("the second covers the first", do finishCandidate (← viaGeneralize b.name name (asIs back)) b a back toolsA)]
    let more := #[("proofs", do finishCandidate (← viaProofs a.name b.name name) a b al toolsB),
      ("call", do finishCandidate (← viaCall a.name b.name name al) a b al { toolsB with lemmas := toolsA.lemmas ++ toolsB.lemmas })]
    one ++ gen ++ more
  for (w, act) in ways do
    -- nothing is better than a lemma without new hypotheses
    if best.any fun j => j.weak.isNone && !j.result.new.any (·.kind.isProof) then
      -- but the proof of the second may give another one
      unless w == "generalize the second" && !general.isEmpty do break
    match ← attemptWith heartbeats act with
    | .ok j =>
      if let some r := j.weak then why := why.push (w, s!"not kept: {r}")
      if j.weak.isNone && j.way == "generalize" then general := general.push j
      let c ← j.cost
      if best.isNone || c < bestCost then
        best := some j
        bestCost := c
    | .error e => why := why.push (w, e)
    setEnv env
  let some j := best | return (#[], why)
  if j.weak.isSome || j.way != "generalize" then return (#[j], why)
  let some other := general.find? (·.result.source != j.result.source) | return (#[j], why)
  let tools : Tools := { lemmas := toolsA.lemmas ++ toolsB.lemmas, banned }
  -- the same statement: with a variable function in it, `covers` can miss this
  let same ← withNewMCtxDepth do
    let ls := j.result.levelParams
    if ls.length != other.result.levelParams.length then pure false else
    isDefEq j.result.type (other.result.type.instantiateLevelParams other.result.levelParams (ls.map .param))
  if same then return (#[j], why)
  if ← j.covers other tools then return (#[j], why)
  if ← other.covers j tools then return (#[other], why)
  return (#[j, other], why)

/-- Is `c` a case of the common lemma too? Its parts must differ from those of the first case only where the lemma has a variable. -/
def Joined.extend (j : Joined) (c : Fact) (heartbeats : Nat := 100000) : MetaM (Except String Joined) := do
  let some (a, _) := j.cases[0]? | return .error "no case"
  let env ← getEnv
  let r ← attemptWith heartbeats do
    let al ← align (← getConstInfo a.name).type (← getConstInfo c.name).type
    let args ← lambdaTelescope j.result.link fun xs b => b.getAppArgs.mapM (mkLambdaFVars xs ·)
    withOptions (Elab.async.set · false) do addDecl (← j.result.decl)
    let v := ((← getConstInfo c.name).value? (allowOpaque := true)).getD (mkConst ``True)
    let cand : Candidate := { way := j.way, result := j.result, args }
    let p ← cover cand c.name al.parts { lemmas := AU.lemmasDeep env v, banned := #[c.name] ++ c.also ++ j.cases.flatMap fun (f, _) => #[f.name] ++ f.also }
    let j' := { j with cases := j.cases.push (c, p) }
    setEnv env
    j'.add fun i => j.result.name ++ Name.mkSimple s!"case_{i}"
    return j'
  setEnv env
  return r

end Paclib.Gen
