import Paclib.Tactic.Gen.Join
import Paclib.Tactic.Gen.Search

/-!
# Repeats inside one proof

`paclib same` compares the steps of proofs too, but for it the order of the variables counts (SPEC §7.1). So it misses the repeats of a proof with two
halves, where the second half is the first one with the variables swapped. And neither it nor `paclib join` looks at the `let`s of a proof.
`repeatsOf` reads one proof and looks for three things:

1. **Facts.** Each step becomes a lemma, `∀ Γ, T`, with the variables and hypotheses that it needs. If this lemma, applied to other variables, terms and
   hypotheses, is another step, the fact is proved twice. There are two forms of the lemma, and the one that saves more steps is taken:
   * `asIs`: the steps before it that its proof uses are hypotheses, and the `let`s are variables if the proof does not look at their values;
   * `whole`: the steps before it are part of its proof, so that they go when nothing else uses them. The `let`s are filled in. Proofs
     inside the statement become hypotheses.
2. **Constructions.** The `let`s with data are compared as definitions are (`commonDef`), and those with a common form are listed with it. A form that is
   one definition of the library applied to variables is left out. Definitions of the library that are built in the same way are named.
3. **Halves.** Each repeat says which variables take the places of which. If the repeats agree on this, it is one renaming, such as `a ↔ a', b ↔ b'`,
   and the steps that go with it are the two halves.

The kernel checks each lemma, each step as a case of it, and each `let` as a case of the common form. Nothing is written into a file.
-/

namespace Paclib.Repeats

open Lean Meta Elab

/-! ## Reading a proof -/

/-- A `have` or a `let` of a proof. -/
structure Entry where
  name : Name
  /-- the variable that stands for it in what follows -/
  var : Expr
  type : Expr
  value : Expr
  isProp : Bool
  /-- the variables in scope, those of the theorem first -/
  scope : Array Expr
  /-- the entry whose proof this one is in -/
  parent : Option Nat
deriving Inhabited

structure ReadState where
  lctx : LocalContext
  scope : Array Expr
  entries : Array Entry := #[]
  /-- the entry that each variable stands for -/
  index : Std.HashMap FVarId Nat := {}
  /-- a rewrite can write what it rewrites in twice, with the entries in it -/
  seen : Std.HashMap (Expr × Expr) Nat := {}
  /-- the terms that were read already, inside an entry or outside of all: a proof can have the same term in it very often -/
  done : Std.HashSet (Expr × Bool) := {}
  parent : Option Nat := none
  /-- the variables that are used outside of all entries -/
  last : Array FVarId := #[]

abbrev ReadM := StateRefT ReadState MetaM

/-- Go on with `k` under a new variable. -/
def under (n : Name) (t : Expr) (v? : Option Expr) (bi : BinderInfo) (k : Expr → ReadM Unit) : ReadM Unit := do
  let id ← mkFreshFVarId
  let old := (← get).scope
  modify fun s => { s with
    lctx := match v? with | some v => s.lctx.mkLetDecl id n t v | none => s.lctx.mkLocalDecl id n t bi
    scope := s.scope.push (.fvar id) }
  k (.fvar id)
  modify ({ · with scope := old })

mutual

/-- Collect the `have`s and `let`s of a term. -/
partial def readTerm (e : Expr) : ReadM Unit := do
  if e.isConst || e.isSort || e.isLit || e.isBVar then return
  let key := (e, (← get).parent.isNone)
  if (← get).done.contains key then return
  modify fun s => { s with done := s.done.insert key }
  match e with
  | .mdata _ e | .proj _ _ e => readTerm e
  | .fvar f => if (← get).parent.isNone then modify fun s => { s with last := s.last.push f }
  | .letE n t v b _ => readEntry n t v b
  | .lam n t b bi => do readTerm t; under n t none bi fun x => readTerm (b.instantiate1 x)
  | .forallE n t b bi => do readTerm t; under n t none bi fun x => readTerm (b.instantiate1 x)
  | .app .. =>
    let f := e.getAppFn.consumeMData
    let args := e.getAppArgs
    if f.isConstOf ``letFun && args.size ≥ 4 then
      if let .lam n t b _ := args[3]!.consumeMData then
        readEntry n t args[2]! b
        for a in args.extract 4 args.size do readTerm a
        return
    if let .lam n t b _ := f then
      -- a function that a tactic has applied to data is no `let`
      unless ← withLCtx (← get).lctx {} (isProp t) do return ← readTerm e.headBeta
      readEntry n t args[0]! b
      for a in args.extract 1 args.size do readTerm a
      return
    readTerm f
    for a in args do readTerm a
  | _ => return

partial def readEntry (n : Name) (t v b : Expr) : ReadM Unit := do
  let isProp ← withLCtx (← get).lctx {} (isProp t)
  let s ← get
  let i ← match s.seen[(t, v)]? with
    | some i => pure i
    | none => do
      let i := s.entries.size
      let new : Entry := { name := n, var := default, type := t, value := v, isProp, scope := s.scope, parent := s.parent }
      set { s with entries := s.entries.push new, seen := s.seen.insert (t, v) i, parent := some i }
      readTerm v
      modify ({ · with parent := s.parent })
      pure i
  under n t (if isProp then none else some v) .default fun x => do
    modify fun s => { s with
      index := s.index.insert x.fvarId! i
      entries := s.entries.modify i fun e => if e.var == default then { e with var := x } else e }
    readTerm (b.instantiate1 x)

end

/-- A proof, read. -/
structure Proof where
  thm : Name
  levels : List Name
  lctx : LocalContext
  /-- the variables and hypotheses of the theorem -/
  params : Array Expr
  goal : Expr
  entries : Array Entry
  /-- the entries that the proof uses outside of all entries, and those that the type and the value of each entry use -/
  last : Array Nat
  typeUses : Array (Array Nat)
  valueUses : Array (Array Nat)
  index : Std.HashMap FVarId Nat
deriving Inhabited

/-- Read the proof of `n`, and go on with `k` where its variables are. -/
def readProof {α : Type} (n : Name) (k : Proof → MetaM α) : MetaM α := do
  let ci ← getConstInfo n
  let some v := ci.value? (allowOpaque := true) | throwError "{n} has no proof"
  forallTelescope ci.type fun xs goal => do
    let (_, st) ← (readTerm (v.beta xs)).run { lctx := ← getLCtx, scope := xs }
    let uses (e : Expr) : Array Nat := (collectFVars {} e).fvarIds.filterMap (st.index[·]?)
    k { thm := n, levels := ci.levelParams, lctx := st.lctx, params := xs, goal, entries := st.entries, index := st.index
        last := st.last.filterMap (st.index[·]?), typeUses := st.entries.map (uses ·.type), valueUses := st.entries.map (uses ·.value) }

/-- The entries that are still needed when the ones in `calls` are proved by a call that uses the entries `calls i`. -/
def Proof.needed (p : Proof) (calls : Std.HashMap Nat (Array Nat)) : Std.HashSet Nat := Id.run do
  let mut seen : Std.HashSet Nat := {}
  let mut todo := p.last
  while h : todo.size > 0 do
    let i := todo[todo.size - 1]
    todo := todo.pop
    if seen.contains i then continue
    seen := seen.insert i
    todo := todo ++ p.typeUses[i]! ++ (calls.getD i p.valueUses[i]!)
    -- an entry inside another one goes with it
    for (e, j) in p.entries.zipIdx do
      if e.parent == some i && !calls.contains i then todo := todo.push j
  return seen

/-- Put the values in for the variables of the entries that `which` picks, and for those in the values. -/
partial def Proof.fill (p : Proof) (which : Entry → Bool) (e : Expr) : Expr :=
  if !e.hasFVar then e else
  let r := e.replace fun
    | .fvar f => do
      let i ← p.index[f]?
      let x := p.entries[i]!
      if which x then some x.value else none
    | _ => none
  if r == e then e else p.fill which r.headBeta

/-- Run `k` with the variables in scope at an entry, and the instances among them. -/
def Proof.within {α : Type} (p : Proof) (scope : Array Expr) (k : MetaM α) : MetaM α :=
  withLCtx p.lctx {} do
    let insts ← scope.filterMapM fun x => do
      return (← isClass? (← inferType x)).map ({ className := ·, fvar := x : LocalInstance })
    withTheReader Meta.Context (fun c => { c with localInstances := insts }) k

/-! ## The lemma of a step -/

/-- A step as a lemma. -/
structure StepLemma where
  entry : Nat
  /-- its proof has the steps before it, in place of taking them as hypotheses -/
  whole : Bool
  /-- the closed statement and its proof -/
  type : Expr
  value : Expr
  /-- what the binders are at the step -/
  binders : Array Expr
  /-- the steps that its proof has inside -/
  inside : Array Nat := #[]
deriving Inhabited

/-- `e` with a new hypothesis for each proof in it that is not a variable, and the proofs that they replace. A hypothesis says what the
proof says, or with `asked` what the place asks for: the same, but maybe written in another way. -/
def withProofsOut {α : Type} (e : Expr) (k : Expr → Array (Expr × Expr) → MetaM α) (asked : Bool := false) : MetaM α := do
  let base ← getLCtx
  let found ← IO.mkRef (#[] : Array (Expr × Expr))
  let closed (x : Expr) := (collectFVars {} x).fvarIds.all base.contains
  discard <| Meta.transform e (pre := fun x => do
    if asked && x.isApp then
      let mut ty ← inferType x.getAppFn
      for a in x.getAppArgs do
        unless ty.isForall do ty ← whnf ty
        let .forallE _ d b _ := ty | break
        if !a.isFVar && closed a && closed d && (← isProof a) && !(← isClass? d).isSome && !(← found.get).any (·.1 == a) then
          found.modify (·.push (a, ← instantiateMVars d))
        ty := b.instantiate1 a
    if x.isFVar || x.isSort || x.isConst then return .continue
    unless ← isProof x do return .continue
    -- one that uses a variable bound in `e` stays
    if !closed x then return .continue
    let t ← instantiateMVars (← inferType x)
    unless (← isClass? t).isSome || (← found.get).any (·.1 == x) do found.modify (·.push (x, t))
    return .done x)
  let rec go (todo : List (Expr × Expr)) (news : Array (Expr × Expr × Expr)) : MetaM α := do
    match todo with
    | [] =>
      let out (e : Expr) : Expr := e.replace fun x => (news.find? (·.1 == x)).map (·.2.2)
      k (out e) (news.map fun (x, _, h) => (x, h))
    | (x, t) :: rest =>
      -- two proofs of one thing are one hypothesis
      if let some (_, _, h) := news.find? (·.2.1 == t) then go rest (news.push (x, t, h))
      else withLocalDeclD ((`h).appendAfter s!"_{news.size + 1}") t fun h => go rest (news.push (x, t, h))
  go (← found.get).toList #[]

/-- The steps that a proof of entry `i` has inside when the steps before it are put into it. The proofs in the values of `let`s do not count,
since `withProofsOut` takes them out. -/
def Proof.inside (p : Proof) (i : Nat) : MetaM (Array Nat) := do
  let mut seen : Array Nat := #[]
  let mut todo := p.valueUses[i]!
  while h : todo.size > 0 do
    let j := todo[todo.size - 1]
    todo := todo.pop
    if seen.contains j then continue
    seen := seen.push j
    let e := p.entries[j]!
    if e.isProp then todo := todo ++ p.valueUses[j]!
    else
      let uses ← withLCtx p.lctx {} <| withProofsOut e.value fun v _ => return (collectFVars {} v).fvarIds.filterMap (p.index[·]?)
      todo := todo ++ uses
  return seen.filter fun j => p.entries[j]!.isProp

/-- Close a step over what it uses, with the entries that `out` picks filled in. -/
def Proof.close (p : Proof) (i : Nat) (whole : Bool) (out : Entry → Bool) : MetaM StepLemma := do
  let e := p.entries[i]!
  withProofsOut (p.fill out e.type) fun t hs => do
    let v := (p.fill out e.value).replace fun x => (hs.find? (·.1 == x)).map (·.2)
    let xs ← ProofAU.closureFVars #[t, v] #[]
    if xs.any fun x => x.isFVar && p.index.contains x.fvarId! && p.index[x.fvarId!]! == i then throwError "circular"
    for x in xs do
      if (← instantiateMVars (← inferType x)) == t then throwError "an alias"
    let type ← instantiateMVars (← mkForallFVars xs t)
    let value ← instantiateMVars (← mkLambdaFVars xs v)
    if type.hasFVar || type.hasMVar || value.hasFVar || value.hasMVar then throwError "open"
    return { entry := i, whole, type, value, binders := xs, inside := ← if whole then p.inside i else pure #[] }

/-- The lemma of a step whose proof takes the steps before it as hypotheses. The `let`s become variables where the proof allows it. -/
def Proof.asIs (p : Proof) (i : Nat) : MetaM StepLemma := do
  let e := p.entries[i]!
  p.within e.scope do
    let xs ← ProofAU.closureFVars #[e.type, e.value] #[]
    let lets := (xs.filterMap (p.index[·.fvarId!]?)).filter fun j => !p.entries[j]!.isProp
    let opened (vars : Array Nat) : MetaM StepLemma := do
      let vs := vars.map fun j => p.entries[j]!.var.fvarId!
      let lctx := (← getLCtx).foldl (init := (← getLCtx)) fun l d =>
        if vs.contains d.fvarId then l.modifyLocalDecl d.fvarId fun d => .cdecl d.index d.fvarId d.userName d.type .default .default else l
      withLCtx lctx (← getLocalInstances) do
        let l ← p.close i false fun x => !x.isProp && !vars.any fun j => p.entries[j]!.var == x.var
        unless vars.isEmpty do
          check l.value
          unless ← isDefEq (← inferType l.value) l.type do throwError "the value matters"
        return l
    let mut best ← opened #[]
    let mut vars := #[]
    if lets.size ≤ 12 then
      for j in lets do
        if let .ok l ← Gen.attemptWith 20000 (opened (vars.push j)) then
          vars := vars.push j
          best := l
    return best

/-- The lemma of a step with the steps before it inside its proof. -/
def Proof.whole (p : Proof) (i : Nat) : MetaM StepLemma := p.within p.entries[i]!.scope <| p.close i true fun _ => true

/-! ## Finding a step again -/

/-- A step as a case of the lemma of another one. -/
structure Place where
  entry : Nat
  /-- what the lemma is applied to -/
  args : Array Expr
deriving Inhabited

/-- Assign the open hypotheses among `ms` with the variables `hs`. -/
partial def fillHyps (ms : List Expr) (hs : Array Expr) : MetaM Bool := do
  match ms with
  | [] => return true
  | m :: ms =>
    if !(← instantiateMVars m).getAppFn.isMVar then return ← fillHyps ms hs
    let t ← instantiateMVars (← inferType m)
    for h in hs do
      let s ← saveState
      if ← withReducibleAndInstances (isDefEq t (← inferType h)) then
        if ← isDefEq m h then
          if ← fillHyps ms hs then return true
      s.restore
    return false

/-- The proofs inside the proof of a step, those that use none of its bound variables. -/
def proofsInside (e : Entry) : MetaM (Array Expr) := do
  let base ← getLCtx
  let found ← IO.mkRef (#[] : Array (Expr × Expr))
  discard <| Meta.transform e.value (pre := fun x => do
    if (← found.get).size ≥ 40 then return .done x
    unless x.isApp || x.isLambda do return .continue
    if x == e.value || !(collectFVars {} x).fvarIds.all base.contains then return .continue
    unless ← isProof x do return .continue
    let t ← instantiateMVars (← inferType x)
    unless t == e.type || (← found.get).any (·.2 == t) do found.modify (·.push (x, t))
    return .continue)
  return (← found.get).map (·.1)

/-- Entry `j` as a case of the lemma. -/
def Proof.placeAt (p : Proof) (l : StepLemma) (j : Nat) : MetaM Place := do
  let e := p.entries[j]!
  p.within e.scope do
    let us ← p.levels.mapM fun _ => mkFreshLevelMVar
    let (ms, bis, concl) ← forallMetaBoundedTelescope (l.type.instantiateLevelParams p.levels us) l.binders.size
    let s ← saveState
    unless ← withReducibleAndInstances (isDefEq concl e.type) do
      s.restore
      unless ← withReducibleAndInstances (isDefEq concl (p.fill (!·.isProp) e.type)) do throwError "another statement"
    let props ← ms.filterM fun m => do return (← isProp (← inferType m)) && (← isClass? (← inferType m)).isNone
    -- what its own proof uses comes first
    let own ← ProofAU.closureFVars #[e.type, e.value] #[]
    let hyps ← (own ++ (e.scope.filter (!own.contains ·))).filterM fun x => do isProp (← inferType x)
    -- a hypothesis can also be there only inside its proof, such as `h.symm`
    let inner ← proofsInside e
    unless ← fillHyps props.toList (hyps ++ inner) do throwError "a hypothesis is missing"
    -- a variable that only the proof has inside is the same as at the lemma's own step
    for m in ms, bi in bis, x in l.binders do
      if bi.isInstImplicit || !(← instantiateMVars m).getAppFn.isMVar then continue
      if x.isFVar && e.scope.contains x then
        if ← isDefEq (← inferType m) (← inferType x) then discard <| isDefEq m x
    for m in ms, bi in bis do
      if (← instantiateMVars m).getAppFn.isMVar then
        unless bi.isInstImplicit || (← isClass? (← inferType m)).isSome do throwError "something is not determined"
        unless ← isDefEq m (← synthInstance (← instantiateMVars (← inferType m))) do throwError "another instance"
    let args ← ms.mapM (instantiateMVars ·)
    if args.any (·.hasExprMVar) then throwError "something is not determined"
    -- the instances that were read off the statement must be those that are there
    let v := mkAppN (l.value.instantiateLevelParams p.levels us) args
    let v ← instantiateMVars v
    let xs ← ProofAU.closureFVars #[e.type, v] #[]
    let lets (e : Expr) : MetaM Expr := do zetaReduce e
    let type ← lets (← mkForallFVars xs e.type)
    let value ← mkLambdaFVars xs v
    let value := value.replace fun | .const n us => some (.const n (us.map noMVar)) | .sort u => some (.sort (noMVar u)) | _ => none
    let env ← getEnv
    withOptions (Elab.async.set · false) <| addDecl <| .thmDecl { name := `Paclib.Repeats.place, levelParams := p.levels, type, value }
    setEnv env
    return { entry := j, args }
where
  noMVar (l : Level) : Level := l.replace fun | .mvar _ => some .zero | _ => none

/-! ## The report -/

/-- A fact that is proved more than once. -/
structure RepeatedFact where
  lem : StepLemma
  /-- the steps, with the one that the lemma comes from first -/
  places : Array Place
  /-- the steps that nothing else needs when the lemma is there -/
  gone : Array Nat := #[]
  /-- how many proofs of steps are saved -/
  saves : Int := 0
  /-- the lemma is one call of a lemma that is there -/
  shallow : Bool := false
deriving Inhabited

structure RepeatedConstruction where
  /-- names of the `let`s -/
  entries : Array Nat
  common : Gen.Common
  /-- definitions of the library that are built in the same way -/
  near : Array Name := #[]
deriving Inhabited

structure Report where
  thm : Name
  /-- how many steps with a name -/
  steps : Nat := 0
  facts : Array RepeatedFact := #[]
  /-- facts that a lemma would save little for -/
  calls : Array RepeatedFact := #[]
  constructions : Array RepeatedConstruction := #[]
  /-- the renaming that the repeats agree on, and the pairs of entries that it takes to each other -/
  turn : Array (Expr × Expr) := #[]
  swap : Bool := false
  pairs : Array (Nat × Nat) := #[]
  /-- hypotheses of the theorem that the renaming takes to none -/
  alone : Array Expr := #[]
deriving Inhabited

/-- The head of a conclusion, to see quickly which steps cannot be the same. -/
partial def headOf (e : Expr) : Name :=
  match e with
  | .mdata _ e => headOf e
  | .forallE _ _ b _ => headOf b
  | _ => e.getAppFn.constName?.getD .anonymous

/-- All steps that the lemma covers. -/
def Proof.placesOf (p : Proof) (l : StepLemma) (among : Array Nat) (heartbeats : Nat) : MetaM (Array Place) :=
  among.filterMapM fun j => do
    if j == l.entry then return some { entry := j, args := l.binders }
    let s ← saveState
    let r ← Gen.attemptWith (heartbeats / 5) (p.placeAt l j)
    s.restore
    return r.toOption

/-- The uses of entries in the call at a place. -/
def Proof.usesOf (p : Proof) (l : StepLemma) (q : Place) : Array Nat :=
  if q.entry == l.entry && !l.whole then p.valueUses[q.entry]! else
  if q.entry == l.entry then #[] else
  p.typeUses[q.entry]! ++ q.args.flatMap fun a => (collectFVars {} a).fvarIds.filterMap (p.index[·]?)

/-- How long a call of the lemma is: its name, and what one has to give it. -/
def StepLemma.callLength (l : StepLemma) : Nat := Id.run do
  let mut t := l.type
  let mut n := 1
  for _ in l.binders do
    let .forallE _ _ b bi := t | break
    if bi.isExplicit then n := n + 1
    t := b
  return n

/-- A lemma is listed as one if its calls save this many words of the source. -/
def leastSaved : Int := 8

/-- The facts that are proved more than once: those that save the most first, and a step is in one of them only. -/
def Proof.facts (p : Proof) (among : Array Nat) (words : Std.HashMap Nat Nat) (heartbeats : Nat) : MetaM (Array RepeatedFact × Array RepeatedFact) := do
  let steps := among.filter (p.entries[·]!.isProp)
  let mut cands : Array RepeatedFact := #[]
  for i in steps do
    Core.checkSystem "repeats"
    let among := steps.filter fun j => headOf p.entries[j]!.type == headOf p.entries[i]!.type
    if among.size < 2 then continue
    for form in [p.asIs, p.whole] do
      let .ok l ← Gen.attemptWith heartbeats (form i) | continue
      if l.whole && l.inside.isEmpty && cands.any (·.lem.entry == i) then continue
      let env ← getEnv
      let ok ← Gen.attemptWith heartbeats <| withOptions (Elab.async.set · false) <| withLCtx {} {} do
        addDecl <| .thmDecl { name := `Paclib.Repeats.lem, levelParams := p.levels, type := l.type, value := l.value }
      setEnv env
      unless ok matches .ok _ do continue
      let ps ← p.placesOf l among heartbeats
      if ps.size < 2 then continue
      cands := cands.push { lem := l, places := ps, shallow := ← withLCtx {} {} (Gen.isShallow l.value) }
  let mut calls : Std.HashMap Nat (Array Nat) := {}
  let mut out := #[]
  let mut left := cands.filter (!·.shallow)
  repeat
    let now := p.needed calls
    let mut best : Option RepeatedFact := none
    for c in left do
      -- the lemma may have a step inside that is a call by now, and that is fine; its places have to be steps still
      let ps := c.places.filter fun q => now.contains q.entry && !calls.contains q.entry
      unless ps.size ≥ 2 && ps.any (·.entry == c.lem.entry) do continue
      let calls' := ps.foldl (fun m q => m.insert q.entry (p.typeUses[q.entry]! ++ p.usesOf c.lem q)) calls
      let after := p.needed calls'
      let gone := (now.toArray.filter fun j => p.entries[j]!.isProp && !after.contains j && !ps.any (·.entry == j)).qsort (· < ·)
      let saves : Int := (ps.size + gone.size : Nat) - ((1 + c.lem.inside.size : Nat) : Int)
      if saves ≤ 0 then continue
      -- the words that the calls save, where the source is known; two of the steps have to be long enough
      unless words.isEmpty do
        let each := (ps.map fun q => ((words.getD q.entry 0 : Nat) : Int) - (c.lem.callLength : Nat)).qsort (· > ·)
        if each[1]! < 3 || each.foldl (· + ·) 0 + gone.foldl (fun n j => n + (words.getD j 0 : Nat)) 0 < leastSaved then continue
      if best.all fun b => saves > b.saves || saves == b.saves && c.lem.inside.size < b.lem.inside.size then
        best := some { c with places := ps, gone, saves }
    let some b := best | break
    calls := b.places.foldl (fun m q => m.insert q.entry (p.typeUses[q.entry]! ++ p.usesOf b.lem q)) calls
    out := out.push b
    left := left.filter fun c => c.lem.entry != b.lem.entry
  -- the facts that a lemma is not worth it for, the largest groups first
  let mut done : Std.HashSet Nat := out.foldl (fun s f => f.places.foldl (·.insert ·.entry) s) {}
  let mut small := #[]
  for c in cands.qsort fun a b => a.places.size > b.places.size || a.places.size == b.places.size && a.lem.entry < b.lem.entry do
    let ps := c.places.filter (!done.contains ·.entry)
    unless ps.size ≥ 2 && ps.any (·.entry == c.lem.entry) do continue
    small := small.push { c with places := ps }
    done := ps.foldl (·.insert ·.entry) done
  return (out, small)

/-! ## Constructions -/

/-- What only does arithmetic. -/
def arithmetic : List Name := [``HAdd.hAdd, ``HSub.hSub, ``HMul.hMul, ``HDiv.hDiv, ``HPow.hPow, ``HSMul.hSMul, ``Neg.neg, ``Inv.inv, ``OfNat.ofNat,
  ``Nat.cast, ``Int.cast]

/-- The constants of a term that are neither logic, arithmetic, types, theorems, instances, projections nor constructors. -/
def contentOf (e : Expr) : MetaM (Array Name) := do
  let env ← getEnv
  let isType (n : Name) : Bool := (env.find? n).any fun ci => ci.type.getForallBody.isSort || ci.isTheorem
  return e.getUsedConstants.filter fun n => !isType n && !Gen.isLogical n && !Meta.isInstanceCore env n && !isClass env n && !env.isProjectionFn n && !env.isConstructor n && !arithmetic.contains n

/-- Definitions of the library that end in the same constant as `v`, those that share the most constants with it first. -/
def nearDefs (v : Expr) (k : Nat := 3) : MetaM (Array Name) := do
  let env ← getEnv
  let some h := v.getLambdaBody.consumeMData.getAppFn.constName? | return #[]
  if Gen.isLogical h || arithmetic.contains h then return #[]
  let content ← contentOf v
  let mut out : Array (Nat × Name) := #[]
  for (n, ci) in env.constants.map₁.toList do
    let .defnInfo d := ci | continue
    unless d.value.getLambdaBody.consumeMData.getAppFn.isConstOf h do continue
    if n.isInternalDetail || isPrivateName n || Meta.isInstanceCore env n || Linter.isDeprecated env n then continue
    let cs ← contentOf d.value
    let both := (cs.filter content.contains).size
    let share := 100 * both / (cs.size + content.size - both)
    if both < 1 || share < 25 then continue
    out := out.push (share, n)
  return ((out.qsort fun a b => a.1 > b.1 || a.1 == b.1 && a.2.toString < b.2.toString).extract 0 k).map (·.2)

/-- A variable that is a function and that is applied only to the same variables each time, such as `K f` where one original has `f.ker` and
the other `f.range`, says no more than one variable for the result, `S`. This puts `S` there and drops what nothing uses any more. -/
partial def collapse (c : Gen.Common) : MetaM Gen.Common := do
  let out ← lambdaTelescope c.value fun xs b => do
    let types ← xs.mapM (inferType ·)
    for x in xs, i in [0:xs.size] do
      unless types[i]!.isForall && !(← isProp types[i]!) do continue
      -- the places where `x` stands
      let places ← IO.mkRef (#[] : Array (Array Expr))
      let rec visit (e : Expr) : MetaM Unit := do
        if !e.containsFVar x.fvarId! then return
        match e with
        | .app .. =>
          if e.getAppFn == x then places.modify (·.push e.getAppArgs) else visit e.getAppFn
          e.getAppArgs.forM visit
        | .lam _ t b _ | .forallE _ t b _ => visit t; visit b
        | .letE _ t v b _ => visit t; visit v; visit b
        | .mdata _ e | .proj _ _ e => visit e
        | _ => if e == x then places.modify (·.push #[])
      visit b
      types.forM visit
      let some as := (← places.get)[0]? | continue
      if as.isEmpty || !(← places.get).all (· == as) || !as.all xs.contains then continue
      let app := mkAppN x as
      let last := (as.map fun a => (xs.idxOf? a).getD 0).foldl max i
      let r ← withLocalDeclD `S (← inferType app) fun y => do
        let put (e : Expr) : Expr := e.replace fun t => if t == app then some y else none
        -- the variables behind `y` can speak of it, so they are made again
        let rec go (k : Nat) (olds news : Array Expr) : MetaM (Option Gen.Common) := do
          if h : k < xs.size then
            let z := xs[k]
            let d ← z.fvarId!.getDecl
            withLocalDecl d.userName d.binderInfo ((put types[k]!).replaceFVars olds news) fun z' => go (k + 1) (olds.push z) (news.push z')
          else
            let b' := (put b).replaceFVars olds news
            let all := xs.extract 0 (last + 1) ++ #[y] ++ news
            let mut used : Std.HashSet FVarId := (collectFVars {} b').fvarIds.foldl (·.insert ·) {}
            for z in all.reverse do
              if used.contains z.fvarId! then
                used := (collectFVars {} (← instantiateMVars (← inferType z))).fvarIds.foldl (·.insert ·) used
            let keep := all.map fun z => used.contains z.fvarId!
            let kept := (all.zip keep).filterMap fun (z, u) => if u then some z else none
            let value ← mkLambdaFVars kept b'
            if value.hasFVar then return none
            check value
            let cases := c.cases.map fun e => Id.run do
              let mut body := e
              let mut binders := #[]
              while body.isLambda do
                binders := binders.push (body.bindingName!, body.bindingDomain!, body.bindingInfo!)
                body := body.bindingBody!
              let args := body.getAppArgs
              let whole := args.extract 0 (last + 1) ++
                #[(args[i]!.beta (as.map fun a => args[(xs.idxOf? a).getD 0]!))] ++ args.extract (last + 1) args.size
              let mut out := mkAppN body.getAppFn ((whole.zip keep).filterMap fun (z, u) => if u then some z else none)
              for (n, t, bi) in binders.reverse do out := .lam n t out bi
              return out
            let type ← inferType value
            let ls := (collectLevelParams (collectLevelParams {} type) value).params
            return some { c with value, type, cases, levelParams := c.levelParams.filter ls.contains }
        go (last + 1) #[] #[]
      if let some r := r then return some r
    return none
  match out with
  | some c' => collapse c'
  | none => return c

/-- The `let`s with a common form. -/
def Proof.constructions (p : Proof) (among : Array Nat) (heartbeats : Nat) : MetaM (Array RepeatedConstruction) := do
  let env ← getEnv
  let mut names : Array (Nat × Name) := #[]
  for i in among do
    let e := p.entries[i]!
    if e.isProp then continue
    let r ← Gen.attemptWith heartbeats <| p.within e.scope do
      let v := p.fill (!·.isProp) e.value
      withProofsOut (asked := true) v fun v _ => do
        let xs ← ProofAU.closureFVars #[v, e.type] #[]
        let value ← zetaReduce (← mkLambdaFVars xs v)
        let n := `Paclib.Repeats ++ Name.mkSimple s!"let_{i}"
        let type ← zetaReduce (← mkForallFVars xs e.type)
        let ls := (collectLevelParams (collectLevelParams {} type) value).params.toList
        addDecl <| .defnDecl { name := n, levelParams := ls, type, value, hints := .abbrev, safety := .safe }
        return n
    if let .ok n := r then names := names.push (i, n)
  let withLets ← getEnv
  let try_ (is : Array Nat) : MetaM (Option (Gen.Common × Nat)) := do
    Core.checkSystem "repeats"
    let ns := names.filterMap fun (i, n) => if is.contains i then some n else none
    let r ← Gen.attemptWith heartbeats do
      let c ← collapse (← Gen.commonDef ns)
      -- a construction that is there already, applied to variables or to one more, is no news
      let head := c.value.getLambdaBody.getAppFn
      if head.isBVar || head.constName?.any env.isConstructor || (← contentOf c.value.getLambdaBody).size < 3 then throwError "one definition"
      if (← Gen.Common.share c ns) < 50 then throwError "little in common"
      discard <| c.add `Paclib.Repeats.General ns
      return (c, ← c.numVars)
    setEnv withLets
    return r.toOption
  let mut out := #[]
  let mut free := names.map (·.1)
  repeat
    let mut best : Option (Array Nat × Gen.Common × Nat) := none
    for i in free do
      for j in free do
        if j ≤ i then continue
        if let some (c, k) ← try_ #[i, j] then
          if best.all fun (_, _, k') => k < k' then best := some (#[i, j], c, k)
    let some (is, c, k) := best | break
    let mut group := (is, c)
    for i in free do
      if group.1.contains i then continue
      if let some (c', k') ← try_ (group.1.push i |>.qsort (· < ·)) then
        if k' ≤ k then group := (group.1.push i |>.qsort (· < ·), c')
    free := free.filter (!group.1.contains ·)
    out := out.push { entries := group.1, common := group.2, near := ← nearDefs group.2.value : RepeatedConstruction }
  setEnv env
  return out

/-! ## Halves -/

/-- The renaming that most of the repeats agree on. -/
def Proof.turn (p : Proof) (fs : Array RepeatedFact) : MetaM (Array (Expr × Expr) × Array (Nat × Nat)) := do
  withLCtx p.lctx {} do
    let isData (x : Expr) : MetaM Bool := do
      let t ← inferType x
      return x.isFVar && !(← isProp t) && (← isClass? t).isNone
    -- for each repeat, which variable of the theorem goes to which
    let mut maps : Array ((Nat × Nat) × Array (Expr × Expr)) := #[]
    for f in fs do
      for q in f.places do
        if q.entry == f.lem.entry then continue
        let mut m := #[]
        let mut plain := true
        for x in f.lem.binders, y in q.args do
          unless p.params.contains x do continue
          unless ← isData x do continue
          if !p.params.contains y then plain := false
          else if !m.contains (x, y) then m := m.push (x, y)
        -- a step in both halves alike says nothing
        if plain && m.any fun (x, y) => x != y then maps := maps.push ((f.lem.entry, q.entry), m)
    let fits (a b : Array (Expr × Expr)) : Bool := a.all fun (x, y) => b.all fun (x', y') => (x == x') == (y == y')
    let back (m : Array (Expr × Expr)) := m.map fun (x, y) => (y, x)
    let join (a b : Array (Expr × Expr)) := b.foldl (fun a q => if a.contains q then a else a.push q) a
    let mut best : Array (Expr × Expr) × Array (Nat × Nat) := (#[], #[])
    for (_, start) in maps do
      -- a swap if it can be one
      let mut m := if fits start (back start) then join start (back start) else start
      let swap := m.all fun (x, y) => m.contains (y, x)
      let mut pairs := #[]
      for (q, n) in maps do
        let n' := if swap then join n (back n) else n
        if fits m n' && fits n' n' then
          m := join m n'
          pairs := pairs.push q
      if pairs.size > best.2.size || pairs.size == best.2.size && m.size > best.1.size then best := (m, pairs)
    return best

/-- The entries that somebody wrote, with the number of words that the source has for each. Tactics such as `wlog` and `<;>` make copies of a step,
and others make steps of their own. If there is a source, no more entries of a name count than it has. -/
def Proof.written (p : Proof) (source : Option (Std.HashMap String (Array Nat))) : Array Nat × Std.HashMap Nat Nat := Id.run do
  let mut used : Std.HashMap String Nat := {}
  let mut out := #[]
  let mut words := {}
  for (e, i) in p.entries.zipIdx do
    if e.name.hasMacroScopes || e.name.isInternal then continue
    if let some src := source then
      let name := toString e.name
      let k := used.getD name 0
      let some w := (src.getD name #[])[k]? | continue
      used := used.insert name (k + 1)
      words := words.insert i w
    out := out.push i
  return (out, words)

/-- What one proof repeats. `source` is what the source gives a name (`writtenNames`). -/
def repeatsOf (n : Name) (source : Option (Std.HashMap String (Array Nat)) := none) (heartbeats : Nat := 100000) : MetaM (Report × Proof) :=
    readProof n fun p => do
  let (named, words) := p.written source
  let (facts, calls) ← p.facts named words heartbeats
  let constructions ← p.constructions named heartbeats
  let (turn, pairs) ← p.turn (facts ++ calls)
  -- a pair alone says little about a long proof
  let (turn, pairs) := if pairs.size ≥ 2 || pairs.size * 2 ≥ named.size then (turn, pairs) else (#[], #[])
  let swap := turn.all fun (x, y) => turn.contains (y, x)
  let alone ← withLCtx p.lctx {} do
    if pairs.isEmpty then return #[]
    let hyps ← p.params.filterM fun x => do return (← isProp (← inferType x)) && (← isClass? (← inferType x)).isNone
    hyps.filterM fun h => do
      let t := (← inferType h).replace fun e => (turn.find? (·.1 == e)).map (·.2)
      -- instances follow the types, so they are compared by unfolding
      return !(← hyps.anyM fun h' => do
        return toString (← ppExpr t) == toString (← ppExpr (← inferType h')))
  return ({ thm := n, steps := named.size, facts, calls, constructions, turn, swap, pairs, alone }, p)

end Paclib.Repeats
