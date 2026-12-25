import Paclib.Tactic.Census

/-!
# E1, gold set: anti-unification of sibling proofs

The census anti-unifies *statements*, which over-generalizes (relations between holes are lost)
and never sees arguments that are buried in proofs. Here we anti-unify *proof terms*:

1. **Candidates.** Every proof subterm (its type is a `Prop`) of the given theorems, of a size in
   range, with the binders above it opened as local variables.
2. **Pairs.** Candidates whose types have the same head (`Census.headKey`), from different
   theorems or from disjoint places of one theorem.
3. **Anti-unification** of the two proofs and, with the same holes, of their two types. Binders
   are opened in step (one variable for each side and one for the generalization). Subterms that
   differ become *holes*; a hole under binders is applied to the bound variables it uses (a
   higher-order pattern), and its value on each side is closed over them. The same pair of values
   is the same hole. A hole's type is the anti-unification of its two values' types, so the facts
   a proof uses about a hole (`xBeam` is injective) become holes of `Prop` type: hypotheses.
   An argument that is the same on both sides but whose expected type differs (`rfl` proving
   `zLayer (xBeam j k) = k` and `zLayer (yBeam i k) = k`) also becomes a hole.
4. **The lemma** is `∀ (variables used) (holes), type`, proved by the generalized proof; it is
   type-checked by the kernel's checker (`Meta.check` and a defeq test against the statement).

Output: JSON with, per kept pair, the generalized statement, the holes and their two values.
-/

namespace Paclib.ProofAU

open Lean Meta Elab

structure Triple where
  x1 : FVarId
  x2 : FVarId
  g : FVarId

structure Hole where
  fv : FVarId
  name : Name
  v1 : Expr
  v2 : Expr
  type : Expr
  isProp : Bool
  t1 : Expr := default
  t2 : Expr := default
deriving Inhabited

structure St where
  holes : Array Hole := #[]
  depth : Nat := 0
  steps : Nat := 0

abbrev AUM := StateRefT St MetaM

def maxHoles : Nat := 14

partial def esize (e : Expr) (cap : Nat := 100000) : Nat :=
  let rec go (e : Expr) (acc : Nat) : Nat :=
    if acc ≥ cap then acc else
    match e with
    | .app f a => go a (go f (acc + 1))
    | .lam _ d b _ | .forallE _ d b _ => go b (go d (acc + 1))
    | .letE _ t v b _ => go b (go v (go t (acc + 1)))
    | .mdata _ b => go b acc
    | .proj _ _ b => go b (acc + 1)
    | _ => acc + 1
  go e 0

/-- Close the bound triples used by `a`/`b` under the dependencies of their types. -/
def usedTriples (bound : Array Triple) (a b : Expr) : MetaM (Array Triple) := do
  let mut used : Array Triple := #[]
  let mut changed := true
  let mut fa := a
  let mut fb := b
  while changed do
    changed := false
    for t in bound do
      if used.any (·.g == t.g) then continue
      if fa.containsFVar t.x1 || fb.containsFVar t.x2 then
        used := used.push t
        changed := true
        fa := mkApp fa (← t.x1.getType)
        fb := mkApp fb (← t.x2.getType)
  -- keep the binder order
  return bound.filter fun t => used.any (·.g == t.g)

/-- Run `k` with the holes made so far in the local context. -/
def withHoles {α : Type} (k : MetaM α) : AUM α := do
  let st ← get
  let mut lctx ← getLCtx
  for h in st.holes do lctx := lctx.mkLocalDecl h.fv h.name h.type .default
  withLCtx lctx (← getLocalInstances) k

mutual

partial def mkHole (bound : Array Triple) (a b : Expr) (exp : Option (Expr × Expr) := none) :
    AUM Expr := do
  let used ← match exp with
    | some (d1, d2) => usedTriples bound (mkApp a d1) (mkApp b d2)
    | none => usedTriples bound a b
  let v1 ← mkLambdaFVars (used.map (mkFVar ·.x1)) a
  let v2 ← mkLambdaFVars (used.map (mkFVar ·.x2)) b
  let gs := used.map (mkFVar ·.g)
  -- the hole's type is what its place expects, when the place is known (a proof by `decide`
  -- has type `true = true` but stands for `decide p = true`)
  let (t1, t2) ← match exp with
    | some (d1, d2) => pure (← mkForallFVars (used.map (mkFVar ·.x1)) d1,
                             ← mkForallFVars (used.map (mkFVar ·.x2)) d2)
    | none => pure (← inferType v1, ← inferType v2)
  let t1 ← instantiateMVars t1
  let t2 ← instantiateMVars t2
  let prop ← isProp t1
  -- values are shared by equal values; proofs (being irrelevant) by equal statements
  if let some h := (← get).holes.find? (fun h =>
      if prop then h.isProp && h.t1 == t1 && h.t2 == t2 else h.v1 == v1 && h.v2 == v2 && h.t1 == t1) then
    return mkAppN (.fvar h.fv) gs
  if (← get).holes.size ≥ maxHoles then throwError "too many holes"
  let tg ← au #[] t1 t2
  let fv ← mkFreshFVarId
  let i := (← get).holes.size
  let nm := Name.mkSimple (if prop then s!"h{i}" else s!"x{i}")
  modify fun s => { s with holes := s.holes.push { fv, name := nm, v1, v2, type := tg, isProp := prop, t1, t2 } }
  return mkAppN (.fvar fv) gs

partial def binder (bound : Array Triple) (n : Name) (bi : BinderInfo) (d1 d2 b1 b2 : Expr)
    (isLam : Bool) : AUM Expr := do
  let dg ← au bound d1 d2
  withLocalDecl n bi d1 fun x1 => withLocalDecl n bi d2 fun x2 => withLocalDecl n bi dg fun g => do
    let body ← au (bound.push ⟨x1.fvarId!, x2.fvarId!, g.fvarId!⟩)
      (b1.instantiate1 x1) (b2.instantiate1 x2)
    if isLam then mkLambdaFVars #[g] body (usedLetOnly := false) else mkForallFVars #[g] body

partial def au (bound : Array Triple) (a b : Expr) (exp : Option (Expr × Expr) := none) :
    AUM Expr := do
  let a := a.consumeMData
  let b := b.consumeMData
  if a == b then return a
  -- universe levels are not generalised: keep the first side's sort
  if a.isSort && b.isSort then return a
  let d := (← get).depth
  if d > 400 then throwError "au too deep"
  let n := (← get).steps
  if n > 200000 then throwError "au budget"
  if n % 256 == 0 then Core.checkSystem "anti-unification"
  modify fun s => { s with depth := d + 1, steps := n + 1 }
  let saved ← get
  try
    let r ← auCore bound a b exp
    modify fun s => { s with depth := d }
    return r
  catch e =>
    -- a proof whose parts differ too much becomes one hypothesis
    let isTooMany := (← e.toMessageData.toString) == "too many holes"
    let proofPlace ← match exp with
      | some (d1, _) => isProp d1
      | none => pure false
    let steps := (← get).steps
    set { saved with depth := d, steps }
    if isTooMany && proofPlace then mkHole bound a b exp else throw e

partial def auCore (bound : Array Triple) (a b : Expr) (exp : Option (Expr × Expr)) : AUM Expr := do
  if let (.fvar x, .fvar y) := (a, b) then
    if let some t := bound.find? (fun t => t.x1 == x && t.x2 == y) then return .fvar t.g
  match a, b with
  | .lam n d1 b1 bi, .lam _ d2 b2 _ => binder bound n bi d1 d2 b1 b2 true
  | .forallE n d1 b1 bi, .forallE _ d2 b2 _ => binder bound n bi d1 d2 b1 b2 false
  | .letE n t1 v1 b1 nd, .letE _ t2 v2 b2 _ =>
    let tg ← au bound t1 t2
    let vg ← au bound v1 v2
    withLetDecl n t1 v1 fun x1 => withLetDecl n t2 v2 fun x2 => withLocalDecl n .default tg fun g => do
      let body ← au (bound.push ⟨x1.fvarId!, x2.fvarId!, g.fvarId!⟩)
        (b1.instantiate1 x1) (b2.instantiate1 x2)
      return .letE n tg vg (body.abstract #[g]) nd
  | .proj s i e1, .proj s' i' e2 =>
    if s == s' && i == i' then return .proj s i (← au bound e1 e2) else mkHole bound a b exp
  -- two different numerals: the hole is the whole numeral, not the raw literal inside it (a hole
  -- on the literal prints as `OfNat.ofNat (OfNat.ofNat 2)`, which `grind` cannot read back)
  | .app .., .app .. =>
    if a.isAppOfArity ``OfNat.ofNat 3 && b.isAppOfArity ``OfNat.ofNat 3 &&
        a.appFn!.appArg!.consumeMData != b.appFn!.appArg!.consumeMData then
      return ← mkHole bound a b exp
    let fa := a.getAppFn
    let fb := b.getAppFn
    let xs := a.getAppArgs
    let ys := b.getAppArgs
    if xs.size != ys.size then return ← mkHole bound a b exp
    let head? : Option Expr := match fa, fb with
      | .const c ls, .const d _ => if c == d then some (.const c ls) else none
      | .fvar x, .fvar y =>
        if x == y then some fa
        else (bound.find? (fun t => t.x1 == x && t.x2 == y)).map (fun t => .fvar t.g)
      | _, _ => none
    -- a beta-redex head (how `have` elaborates) is anti-unified like any other term
    let head? ← match head? with
      | some h => pure (some h)
      | none =>
        if fa.isLambda && fb.isLambda then
          pure (some (← au bound fa fb))
        else pure none
    let some hg := head? | return ← mkHole bound a b exp
    let mut t1 ← inferType fa
    let mut t2 ← inferType fb
    let mut args := #[]
    -- the type of the generalised head, to check each generalised argument against
    let mut tg? : Option Expr ← try pure (some (← withHoles (inferType hg))) catch _ => pure none
    for i in [0:xs.size] do
      let x := xs[i]!
      let y := ys[i]!
      unless t1.isForall do t1 ← whnf t1
      unless t2.isForall do t2 ← whnf t2
      let both := t1.isForall && t2.isForall
      let sameDom := both &&
        (← instantiateMVars t1.bindingDomain!) == (← instantiateMVars t2.bindingDomain!)
      let exp := if both then some (t1.bindingDomain!, t2.bindingDomain!) else none
      let mut arg ← if x == y && !sameDom then mkHole bound x y exp else au bound x y exp
      if let some tg := tg? then
        let tg ← if tg.isForall then pure tg else withHoles (whnf tg)
        if tg.isForall then
          let ok ← if arg == x && sameDom then pure true else
            withHoles (try withReducible (isDefEq (← inferType arg) tg.bindingDomain!)
              catch _ => pure false)
          -- an argument that does not fit its generalised place becomes a hole
          if !ok then arg ← mkHole bound x y exp
          tg? := some (tg.bindingBody!.instantiate1 arg)
        else tg? := none
      args := args.push arg
      if t1.isForall then t1 := t1.bindingBody!.instantiate1 x
      if t2.isForall then t2 := t2.bindingBody!.instantiate1 y
    return mkAppN hg args
  | _, _ => mkHole bound a b exp

end

/-! ## Candidates -/

structure Cand where
  decl : Name
  e : Expr
  type : Expr
  size : Nat
  key : String
deriving Inhabited

def tk (s : String) (n : Nat) : String := String.ofList (s.toList.take n)

/-- Open every binder of `e` into the global local context (kept in `lctxRef`), recording the
proof subterms. -/
partial def collect (env : Environment) (lctxRef : IO.Ref LocalContext) (decl : Name)
    (minSize maxSize : Nat) (out : IO.Ref (Array Cand)) (e : Expr) : MetaM Unit := do
  let e := e.consumeMData
  let sz := esize e (maxSize + 1)
  if sz < minSize then return
  if sz ≤ maxSize then
    match e with
    | .fvar _ | .const .. | .sort _ | .lit _ | .bvar _ | .mvar _ => pure ()
    | _ =>
      let lctx ← lctxRef.get
      try
        let ty ← withLCtx lctx {} (do instantiateMVars (← inferType e))
        if ← withLCtx lctx {} (isProp ty) then
          out.modify (·.push { decl, e, type := ty, size := sz, key := Census.headKey env ty })
      catch _ => pure ()
  match e with
  | .lam n d b bi | .forallE n d b bi =>
    let id ← mkFreshFVarId
    lctxRef.modify (·.mkLocalDecl id n d bi)
    collect env lctxRef decl minSize maxSize out (b.instantiate1 (.fvar id))
  | .letE n t v b _ =>
    collect env lctxRef decl minSize maxSize out v
    let id ← mkFreshFVarId
    lctxRef.modify (·.mkLetDecl id n t v)
    collect env lctxRef decl minSize maxSize out (b.instantiate1 (.fvar id))
  | .app .. =>
    for x in e.getAppArgs do collect env lctxRef decl minSize maxSize out x
    let f := e.getAppFn
    if !f.isConst && !f.isFVar then collect env lctxRef decl minSize maxSize out f
  | .proj _ _ x => collect env lctxRef decl minSize maxSize out x
  | _ => pure ()

/-- The free variables `es` need, closed under their types, in local-context order. -/
def closureFVars (es : Array Expr) (skip : Array FVarId) : MetaM (Array Expr) := do
  let lctx ← getLCtx
  let mut set : Std.HashSet FVarId := {}
  let mut todo : Array FVarId := es.foldl (fun acc e => acc ++ (collectFVars {} e).fvarIds) #[]
  while !todo.isEmpty do
    let f := todo.back!
    todo := todo.pop
    if set.contains f || skip.contains f then continue
    set := set.insert f
    if let some d := lctx.find? f then
      todo := todo ++ (collectFVars {} (← instantiateMVars d.type)).fvarIds
      if let some v := d.value? then todo := todo ++ (collectFVars {} v).fvarIds
  let mut out := #[]
  for d in lctx do
    if set.contains d.fvarId then out := out.push (mkFVar d.fvarId)
  return out

structure Result where
  d1 : Name
  d2 : Name
  size1 : Nat
  size2 : Nat
  holes : Array Hole
  statement : String
  ok : Bool
  err : String
  score : Float
  values : Array (String × String × String × Bool)
  /-- the printed statement elaborates back to the same statement -/
  roundTrip : Bool := false
  /-- the largest proof passed for a hypothesis, over both siblings -/
  maxHyp : Nat := 0
  /-- both siblings follow from the generalisation applied to their values -/
  siblingsOk : Bool := false
  holeSizes : Array (Nat × Nat) := #[]
  /-- for each hypothesis, the one call that proves it in each sibling -/
  hypCalls : Array (Option String × Option String) := #[]
  /-- the generalised statement, and the lemma constants of the generalised proof -/
  lt : Expr := default
  lemmas : Array Name := #[]
  /-- a one-call tactic proof of the statement (`intros; grind [L]`), if found -/
  lemmaProof : Option String := none
  /-- the shared variables the statement is closed over, and its conclusion (for A1) -/
  outer : Array Expr := #[]
  gt : Expr := default
deriving Inhabited

/-- Does the printed statement elaborate back to `t`? -/
def roundTrip (stmt : String) (t : Expr) : MetaM Bool := do
  match Parser.runParserCategory (← getEnv) `term stmt with
  | .error _ => return false
  | .ok stx =>
    try
      let e ← (do
        let e ← Term.elabType stx
        Term.synthesizeSyntheticMVarsNoPostponing
        instantiateMVars e).run'
      if e.hasMVar then return false
      isDefEq e t
    catch _ => return false

/-- Run `x`, returning `d` on any exception, heartbeat and recursion limits included; the Meta
state is restored after a failure. -/
def safely {α : Type} (x : MetaM α) (d : α) : MetaM α := do
  let saved ← saveState
  tryCatchRuntimeEx x (fun _ => do saved.restore; pure d)

/-- The first of `rfl`, `decide`, `simp`, `grind` that proves `t`, if any. -/
def oneCall (t : Expr) : MetaM (Option String) := do
  let tacs : List (String × TermElabM Syntax) := [
    ("rfl", `(tactic| rfl)), ("decide", `(tactic| decide)),
    ("simp", `(tactic| simp)), ("grind", `(tactic| grind))]
  for (nm, mk) in tacs do
    let ok ← safely (d := false) <| withTheReader Core.Context (fun c => { c with maxHeartbeats := 100000 * 1000 }) <|
      withCurrHeartbeats <| (do
        let saved ← saveState
        try
          let mv ← mkFreshExprMVar t
          let gs ← (Term.withoutErrToSorry do
            let stx ← mk
            Tactic.run mv.mvarId! (Tactic.evalTactic stx)).run'
          let ok := gs.isEmpty && !(← instantiateMVars mv).hasSyntheticSorry
          saved.restore
          pure ok
        catch _ => saved.restore; pure false)
    if ok then return some nm
  return none

/-- Does the tactic text `s` prove `t`? -/
def tryTacStr (t : Expr) (s : String) (hb : Nat := 100000) : MetaM Bool := do
  let .ok stx := Parser.runParserCategory (← getEnv) `tactic s | return false
  safely (d := false) <| withTheReader Core.Context (fun c => { c with maxHeartbeats := hb * 1000 }) <|
    withCurrHeartbeats <| (do
      let saved ← saveState
      try
        let mv ← mkFreshExprMVar t
        let gs ← (Term.withoutErrToSorry do
          Tactic.run mv.mvarId! (Tactic.evalTactic stx)).run'
        let ok := gs.isEmpty && !(← instantiateMVars mv).hasSyntheticSorry
        saved.restore
        pure ok
      catch _ => saved.restore; pure false)

/-- A one-call proof of the generalised statement: `intros; grind [L]` (then `simp [L]`,
`grind`), with the lemma list pruned. Route (b) of SPEC §8. -/
def lemmaProofOf (t : Expr) (ls : Array Name) : MetaM (Option String) := do
  let mk (tac : String) (ls : Array Name) : String :=
    let items := ls.toList.map (fun n => "_root_." ++ n.toString)
    s!"intros; {tac}{if items.isEmpty then "" else " [" ++ ", ".intercalate items ++ "]"}"
  for tac in ["grind", "simp"] do
    if ← tryTacStr t (mk tac ls) then
      let mut keep := ls
      for l in ls do
        let fewer := keep.filter (· != l)
        if ← tryTacStr t (mk tac fewer) then keep := fewer
      return some (mk tac keep)
  return none

def withPPProofs {α : Type} (k : MetaM α) : MetaM α :=
  withOptions (fun o => (o.setBool `pp.proofs true).setBool `pp.funBinderTypes true) k

def trace (msg : String) : MetaM Unit := do
  if (← IO.getEnv "PACLIB_AU_TRACE").isSome then IO.eprintln s!"  {msg}"

def runPair (c1 c2 : Cand) : MetaM (Option Result) := do
  let r ← (do
    let g ← au #[] c1.e c2.e
    let gt ← au #[] c1.type c2.type
    return (g, gt)).run {}
  let ((g, gt), st) := r
  trace s!"au done: {st.holes.size} holes, {st.steps} steps"
  -- a proof that is just a hole applied to arguments proves nothing new
  let rec strip : Expr → Expr
    | .lam _ _ b _ => strip b
    | .mdata _ b => strip b
    | e => e
  if let .fvar f := (strip g).getAppFn then
    if st.holes.any (·.fv == f) then return none
  let mut lctx ← getLCtx
  for h in st.holes do lctx := lctx.mkLocalDecl h.fv h.name h.type .default
  withLCtx lctx (← getLocalInstances) do
    let holesE := st.holes.map (mkFVar ·.fv)
    let outer ← closureFVars (#[g, gt] ++ st.holes.map (·.type)) (st.holes.map (·.fv))
    let xs := outer ++ holesE
    let mut ok := true
    let mut err := ""
    let mut stmt := ""
    try
      let L ← mkLambdaFVars xs g (usedLetOnly := false)
      let LT ← mkForallFVars xs gt (usedLetOnly := false)
      trace "check"
      check L
      trace "checked"
      let ty ← inferType L
      unless ← isDefEq ty LT do ok := false; err := "type mismatch"
      stmt := toString (← ppExpr LT)
      -- show elided proofs when there are some, unless printing them would blow up
      if (stmt.splitOn "⋯").length > 1 && esize LT 20001 ≤ 20000 then
        stmt := toString (← withPPProofs (ppExpr LT))
    catch e =>
      ok := false
      err := tk (toString (← e.toMessageData.toString)) 300
      try stmt := toString (← ppExpr (← mkForallFVars xs gt (usedLetOnly := false))) catch _ => pure ()
    let mut vals := #[]
    for h in st.holes do
      let pp (e : Expr) : MetaM String := do
        let n := esize e 3001
        if n > 3000 then return s!"‹term of size > 3000›"
        try pure (toString (← ppExpr e)) catch _ => pure "?"
      let s1 ← pp h.v1
      let s2 ← pp h.v2
      let st ← try pure (toString (← ppExpr h.type)) catch _ => pure "?"
      vals := vals.push (tk s1 200, tk s2 200, tk st 300, h.isProp)
    trace "printed"
    let holeSizes := st.holes.map fun h => (esize h.v1, esize h.v2)
    let maxHyp := (st.holes.zip holeSizes).foldl (fun m (h, a, b) =>
      if h.isProp then max m (max a b) else m) 0
    let mut rt := false
    let mut sibOk := false
    if ok then
      -- statements this long are not usable lemmas, and elaborating them can blow up
      if stmt.length ≤ 1200 then
        let t ← mkForallFVars xs gt (usedLetOnly := false)
        rt ← withTheReader Core.Context (fun c => { c with maxHeartbeats := 20000 * 1000 })
          (withCurrHeartbeats (roundTrip stmt t))
      trace "round trip"
      -- each sibling is the generalisation applied to its own values
      try
        let L ← mkLambdaFVars xs g (usedLetOnly := false)
        let a1 := mkAppN L (outer ++ st.holes.map (·.v1))
        let a2 := mkAppN L (outer ++ st.holes.map (·.v2))
        sibOk := (← isDefEq (← inferType a1) c1.type) && (← isDefEq (← inferType a2) c2.type)
      catch _ => pure ()
    -- shared structure, less the hypotheses each sibling still has to prove
    let shared := (esize g).toFloat - maxHyp.toFloat
    let score := shared / (1.0 + st.holes.size.toFloat)
    let lt ← if ok then mkForallFVars xs gt (usedLetOnly := false) else pure default
    let env ← getEnv
    let lemmas := if ok then Census.lemmaConstsDeep env g else #[]
    return some { d1 := c1.decl, d2 := c2.decl, size1 := c1.size, size2 := c2.size, holes := st.holes,
                  statement := tk stmt 3000, ok, err, score, values := vals, roundTrip := rt, maxHyp,
                  siblingsOk := sibOk, holeSizes, lt, lemmas, outer, gt }

def runAll (env : Environment) (decls : Array Name) (minSize maxSize maxPairs : Nat)
    (top : Bool := false) : MetaM Json := do
  let lctxRef ← IO.mkRef ({} : LocalContext)
  let out ← IO.mkRef (#[] : Array Cand)
  for d in decls do
    let some ci := env.find? d | throwError s!"unknown {d}"
    let some v := Census.valueOf ci | throwError s!"no value for {d}"
    if top then
      -- whole theorems only: sibling theorems anti-unified as wholes
      out.modify (·.push { decl := d, e := v, type := ci.type, size := esize v,
                           key := Census.headKey env ci.type })
    else collect env lctxRef d minSize maxSize out v
  let cands ← out.get
  let lctx ← lctxRef.get
  withLCtx lctx {} do
    let mut best : Std.HashMap String Result := {}
    let mut tried := 0
    let mut failed := 0
    let mut fails : Array Json := #[]
    -- buckets
    let mut byKey : Std.HashMap String (Array Nat) := {}
    for i in [0:cands.size] do
      byKey := byKey.insert cands[i]!.key ((byKey.getD cands[i]!.key #[]).push i)
    -- eligible pairs, largest first
    let mut pairs : Array (Nat × Nat × Nat) := #[]
    for (_, ids) in byKey.toList do
      for a in [0:ids.size] do
        for b in [a+1:ids.size] do
          let c1 := cands[ids[a]!]!
          let c2 := cands[ids[b]!]!
          -- sizes comparable
          if c1.size * 3 < c2.size || c2.size * 3 < c1.size then continue
          -- disjoint places
          if c1.decl == c2.decl && (c1.e.occurs c2.e || c2.e.occurs c1.e) then continue
          pairs := pairs.push (min c1.size c2.size, ids[a]!, ids[b]!)
    pairs := pairs.qsort (fun x y => x.1 > y.1)
    for (_, ia, ib) in pairs do
          if tried ≥ maxPairs then break
          let c1 := cands[ia]!
          let c2 := cands[ib]!
          tried := tried + 1
          if (← IO.getEnv "PACLIB_AU_TRACE").isSome then
            IO.eprintln s!"pair {tried}: {c1.decl} {c1.size} / {c2.decl} {c2.size}"
          -- each pair starts from the same Meta state, so caches do not pile up across pairs
          let saved ← saveState
          try
            if let some r ← safely (withTheReader Core.Context (fun c => { c with maxHeartbeats := 200000 * 1000 })
                (withCurrHeartbeats (runPair c1 c2))) none then
              if r.ok then
                -- keep only the best per statement as we go
                let r := { r with values := r.values, holes := r.holes.filter (·.isProp) }
                match best.get? r.statement with
                | some o => if r.score > o.score then best := best.insert r.statement r
                | none => best := best.insert r.statement r
              else
                failed := failed + 1
                if c1.size ≥ 1000 then fails := fails.push (Json.mkObj [("d1", toJson c1.decl.toString),
                  ("d2", toJson c2.decl.toString), ("size", toJson c1.size), ("err", toJson r.err)])
          catch e =>
            failed := failed + 1
            if c1.size ≥ 1000 then fails := fails.push (Json.mkObj [("d1", toJson c1.decl.toString),
              ("d2", toJson c2.decl.toString), ("size", toJson c1.size),
              ("err", toJson (tk (toString (← e.toMessageData.toString)) 300))])
          saved.restore
    -- keep the best per statement
    let mut rs := best.toArray.map (·.2) |>.qsort (fun a b => a.score > b.score)
    -- for the best few that hold for both siblings: can each hypothesis be proved in one call?
    let mut checked := 0
    IO.eprintln s!"anti-unified {tried} pairs, {rs.size} kept; checking hypotheses"
    for i in [0:rs.size] do
      let r := rs[i]!
      if !r.siblingsOk || r.d1 == r.d2 || checked ≥ 40 then continue
      checked := checked + 1
      let mut calls := #[]
      for h in r.holes do
        if h.isProp then
          -- a hypothesis whose own proof is long is not one call
          if esize h.v1 5001 > 5000 || esize h.v2 5001 > 5000 then calls := calls.push (none, none)
          else calls := calls.push (← safely (oneCall h.t1) none, ← safely (oneCall h.t2) none)
      let allOne := calls.all fun (a, b) => a.isSome && b.isSome
      let lp ← if allOne && r.roundTrip then safely (lemmaProofOf r.lt r.lemmas) none
        else pure none
      rs := rs.set! i { r with hypCalls := calls, lemmaProof := lp }
    let js := rs.map fun r => Json.mkObj [
      ("d1", toJson r.d1.toString), ("d2", toJson r.d2.toString), ("size1", toJson r.size1),
      ("size2", toJson r.size2), ("holes", toJson r.values.size),
      ("propHoles", toJson (r.holes.filter (·.isProp)).size), ("score", toJson r.score),
      ("statement", toJson r.statement), ("roundTrip", toJson r.roundTrip),
      ("maxHyp", toJson r.maxHyp), ("siblingsOk", toJson r.siblingsOk),
      ("holeSizes", toJson (r.holeSizes.map fun (a, b) => [a, b])),
      ("hypCalls", toJson (r.hypCalls.map fun (a, b) => [a.getD "-", b.getD "-"])),
      ("lemmaProof", toJson r.lemmaProof),
      ("values", Json.arr (r.values.map fun (a, b, t, p) =>
        Json.mkObj [("v1", toJson a), ("v2", toJson b), ("type", toJson t), ("prop", toJson p)]))]
    return Json.mkObj [("candidates", toJson cands.size), ("pairs", toJson tried),
      ("failed", toJson failed), ("fails", Json.arr fails), ("kept", toJson rs.size), ("results", Json.arr js)]

/-- Elaborate the file and anti-unify proof subterms of the given theorems. -/
def run (path : System.FilePath) (module : Name) (opts : Options) (decls : Array Name)
    (minSize maxSize maxPairs : Nat) (top : Bool := false) : IO Json := do
  let src ← IO.FS.readFile path
  let opts := opts.set `Elab.async false |>.set `maxHeartbeats (400000 : Nat) |>.set `pp.maxSteps (4000 : Nat) |>.set `maxRecDepth (20000 : Nat)
  let inputCtx := Parser.mkInputContext src path.toString
  let (header, parserState, messages) ← Parser.parseHeader inputCtx
  let (env, messages) ← processHeader header opts messages inputCtx (trustLevel := 1024)
    (mainModule := module)
  if messages.hasErrors then throw (IO.userError s!"failed to import the header of {path}")
  let cmdState := Command.mkState env messages opts
  let mut st : Frontend.State := { commandState := cmdState, parserState, cmdPos := parserState.pos }
  repeat
    let (done, st') ← (Frontend.processCommand { inputCtx }).run st
    st := { st' with commandState := { st'.commandState with messages := {} } }
    if done then break
  let env := st.commandState.env
  -- resolve the names given (short names are looked up under every namespace)
  -- no names given: every theorem of the file (lifted `e1_` lemmas left out)
  let decls := if !decls.isEmpty then decls else
    env.constants.map₂.foldl (init := #[]) fun acc n ci =>
      -- written in the file (it has a source range): not `injEq` and other generated theorems
      if ci matches .thmInfo _ && !n.isInternal && !(n.toString.splitOn ".e1_").length > 1 &&
          !n.toString.startsWith "e1_" && (declRangeExt.find? env n).isSome then acc.push n else acc
  let full := decls.map fun d =>
    if env.contains d then d else
      (env.constants.map₂.foldl (init := none) fun acc n _ =>
        if acc.isNone && n.toString.endsWith ("." ++ d.toString) then some n else acc).getD d
  let coreCtx : Core.Context := { fileName := path.toString, fileMap := default, options := opts,
                                  maxHeartbeats := 400000 * 1000, maxRecDepth := 20000 }
  let (j, _) ← ((runAll env full minSize maxSize maxPairs top).run' {} {}).toIO coreCtx { env }
  return j

end Paclib.ProofAU
