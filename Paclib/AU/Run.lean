import Paclib.AU.Print

/-!
# A1, the antiunifier: pairs (piece 1)

For each pair of units with the same key (`Paclib.AU.key`), two routes, in order:

* **term**: the proofs and statements are anti-unified together (`ProofAU.runPair`). The
  generalised proof proves the generalised statement, so the lemma is true by construction
  (proof route (d) of SPEC §8, A1). This needs proofs that are terms; a `grind` or `simp` leaf
  hides its proof in an auxiliary theorem, and two of those never match.
* **closure**: the statements are anti-unified, and then each hypothesis in the first unit's
  closure is paired with a hypothesis in the second unit's closure whose statement anti-unifies
  with it *without new holes*. The paired hypotheses become the lemma's premises, so the
  relations the proofs relied on are kept. The lemma is then proved by one call with the lemma
  constants of both proofs (route (b)), and premises it can be proved without are dropped.

Every candidate records its two instances, its route, its statement (and whether the printed
statement elaborates back), its proof, its lemma constants, and two flags: *shallow* (one call
with no lemma proves it) and *nontrivial* (its proof uses at least two lemma constants, so it is not
one existing lemma renamed).
-/

namespace Paclib.AU

open Lean Meta Elab ProofAU

structure Cand where
  u1 : Nat
  u2 : Nat
  route : String
  statement : String
  proof : String
  lemmas : Array Name
  holes : Nat
  premises : Nat
  roundTrip : Bool
  shallow : Bool
  nontrivial : Bool
  values : Array (String × String)
  /-- piece 2: the lemma's name and its statement in source form (none: does not print back) -/
  name : String := ""
  source : Option String := none
  /-- for each instance, the lemma applied to its arguments, in source form -/
  apps : Array String := #[]
deriving Inhabited

def ppStr (e : Expr) (cap : Nat := 200) : MetaM String := do
  if esize e (3001) > 3000 then return "‹large›"
  try pure (tk (toString (← ppExpr e)) cap) catch _ => pure "?"

/-- Lemma constants that are proof plumbing, not facts a call should be given. -/
def plumbingLemma (n : Name) : Bool :=
  let s := n.toString
  [``congrArg, ``congrFun, ``congr, ``Eq.mpr, ``Eq.mp, ``Eq.symm, ``Eq.trans, ``id, ``of_eq_true,
   ``eq_self, ``Eq.refl, ``rfl, ``propext, ``trivial, ``True.intro].contains n ||
  [`congrFun', `congrArg', `of_eq_false, `eq_false, `eq_true, `not_false_eq_true].contains n ||
  (`Mathlib.Tactic).isPrefixOf n || (`Lean).isPrefixOf n || (s.splitOn ".Grind.").length > 1

/-- Print a closed term in an empty local context (the shared one shadows constant names), with
`ProofAU`'s fallback to showing proofs when some are elided. -/
def ppClosed (e : Expr) : MetaM String := withLCtx {} {} do
  let s := toString (← ppExpr e)
  if (s.splitOn "⋯").length > 1 && esize e 20001 ≤ 20000 then
    return toString (← withPPProofs (ppExpr e))
  return s

/-- Does the printed statement elaborate back (in an empty context)? -/
def printsBack (s : String) (t : Expr) : MetaM Bool :=
  if s.length > 1200 then pure false else
  withLCtx {} {} <| withTheReader Core.Context (fun c => { c with maxHeartbeats := 20000 * 1000 })
    (withCurrHeartbeats (ProofAU.roundTrip s t))

/-- Is `c` a lemma? Imported theorems can appear as axioms in this Lean version (their bodies are
not loaded), so both count, except the three real axioms. -/
def isLemma (env : Environment) (c : Name) : Bool :=
  !Census.isPlumbing c && ![``propext, ``Quot.sound, ``Classical.choice].contains c &&
  !Meta.isInstanceCore env c && !c.isInternalDetail &&
  (match env.find? c with
   | some (.thmInfo _) | some (.axiomInfo _) => true
   | _ => false)

/-- `Census.lemmaConstsDeep` with `isLemma`: the lemmas of a proof, looking inside the auxiliary
theorems where `grind` and `simp` hide their proofs. -/
def lemmasDeep (env : Environment) (e : Expr) (cap : Nat := 40) : Array Name := Id.run do
  let mut todo := #[e]
  let mut seen : Std.HashSet Name := {}
  let mut out : Array Name := #[]
  let mut fuel := 50
  while !todo.isEmpty && fuel > 0 do
    fuel := fuel - 1
    let x := todo.back!
    todo := todo.pop
    for c in x.getUsedConstants do
      let s := c.toString
      if (s.splitOn "_proof_").length > 1 || (s.splitOn "_auxLemma").length > 1 then
        unless seen.contains c do
          seen := seen.insert c
          if let some v := (env.find? c).bind Census.valueOf then todo := todo.push v
      else if isLemma env c && (s.splitOn "Grind").length == 1 && !out.contains c then
        out := out.push c
  return out.extract 0 cap

/-- The lemma constants of two instances' proofs (looking inside `grind`'s auxiliary theorems),
less plumbing. -/
def instanceLemmas (env : Environment) (a b : Expr) : Array Name :=
  (lemmasDeep env a ++ lemmasDeep env b).foldl
    (fun acc l => if acc.contains l || plumbingLemma l then acc else acc.push l) #[]

/-- The predicates (definitions of `Prop`-valued functions) two instances' proofs mention, such as
`IsMultiplicative`, which a `simp only [IsMultiplicative] at t` unfolds: a call may need to
unfold them too. -/
def instanceDefs (env : Environment) (a b : Expr) : Array Name := Id.run do
  let rec concl : Expr → Expr
    | .forallE _ _ b _ => concl b
    | e => e
  let mut out := #[]
  for c in a.getUsedConstants ++ b.getUsedConstants do
    if out.contains c || c.isInternalDetail || Meta.isInstanceCore env c then continue
    if (`Lean).isPrefixOf c || (`Mathlib.Tactic).isPrefixOf c then continue
    if let some (.defnInfo d) := env.find? c then
      if concl d.type == .sort .zero && !isClass env c then out := out.push c
  return out.extract 0 8

/-- `p₁ → … → pₙ → t` -/
def arrows (ps : Array Expr) (t : Expr) : Expr :=
  ps.foldr (fun p acc => .forallE `h p acc .default) t

/-- The Prop-typed free variables of a unit's closure. -/
def closureHyps (u : AUnit) : MetaM (Array Expr) := do
  let cl ← closureFVars #[u.e, u.type] #[]
  cl.filterM fun x => do
    try isProp (← inferType x) catch _ => pure false

initialize tacCache : IO.Ref (Std.HashMap UInt64 Bool) ← IO.mkRef {}

/-- Does the tactic text `s` prove `t`? (as `ProofAU.tryTacStr`, tracing the error) Results on
closed statements are remembered: the same statement comes from many pairs. -/
def tryTac (t : Expr) (s : String) (hb : Nat := 50000) : MetaM Bool := do
  let t ← instantiateMVars t
  let key := mixHash (hash t) (hash s)
  if !t.hasFVar then
    if let some b := (← tacCache.get)[key]? then return b
  let r ← tryTacCore t s hb
  if !t.hasFVar then tacCache.modify (·.insert key r)
  return r
where tryTacCore (t : Expr) (s : String) (hb : Nat) : MetaM Bool := do
  -- `t₁; t₂` is a tactic sequence, not a tactic: parse it in parentheses
  let .ok stx := Parser.runParserCategory (← getEnv) `tactic s!"({s})"
    | trace s!"tactic does not parse: {s}"; return false
  let saved ← saveState
  -- a closed statement is proved in an empty context: the shared one holds every binder of the file
  let ctx {α} (k : MetaM α) : MetaM α := if t.hasFVar then k else withLCtx {} {} k
  let r ← ctx <| tryCatchRuntimeEx
    (withTheReader Core.Context (fun c => { c with maxHeartbeats := hb * 1000 }) <| withCurrHeartbeats do
      let mv ← mkFreshExprMVar t
      let gs ← (Term.withoutErrToSorry do
        Tactic.run mv.mvarId! (Tactic.evalTactic stx)).run'
      pure (gs.isEmpty && !(← instantiateMVars mv).hasSyntheticSorry))
    (fun e => do
      trace s!"  {tk s 120}: {tk (← e.toMessageData.toString) 300}"
      pure false)
  saved.restore
  return r

initialize grindCache : IO.Ref (Std.HashMap Name Bool) ← IO.mkRef {}

/-- Does `grind` accept `l` as a parameter? (`grind [l₁, …]` fails outright when one of them has
no usable pattern, such as `Nat.div_one`.) -/
def grindAccepts (l : Name) : MetaM Bool := do
  if let some b := (← grindCache.get)[l]? then return b
  let .ok stx := Parser.runParserCategory (← getEnv) `tactic s!"grind [_root_.{l}]" | return false
  let saved ← saveState
  let ok ← withLCtx {} {} <| tryCatchRuntimeEx
    (withTheReader Core.Context (fun c => { c with maxHeartbeats := 20000 * 1000 }) <| withCurrHeartbeats do
      let mv ← mkFreshExprMVar (mkConst ``True)
      let _ ← (Term.withoutErrToSorry do Tactic.run mv.mvarId! (Tactic.evalTactic stx)).run'
      pure true)
    (fun e => do
      let m ← e.toMessageData.toString
      pure !(["invalid `grind`", "unknown", "reducible definition", "grind` automatically"].any
        fun k => (m.splitOn k).length > 1))
  saved.restore
  grindCache.modify (·.insert l ok)
  return ok

/-- Lemmas of the automation's own normal forms, which no call should be given. -/
def internalLemma (l : Name) : Bool :=
  [`Int.Internal, `Nat.ToInt, `Int.Linear, `Nat.Linear, `Lean.Grind, `Lean.Omega].any (·.isPrefixOf l)

/-- Prove `t` by one call: `grind [L]`, `simp [L]`, then the lemma-free `grind`, `simp`, `omega`,
`norm_num [L]`; the lemma list of a call that works is pruned. Returns the tactic text. -/
def proveOneCall (t : Expr) (ls : Array Name) (defs : Array Name := #[]) : MetaM (Option String) := do
  let ls := ls.filter fun l => !plumbingLemma l && !internalLemma l
  let gls ← ls.filterM grindAccepts
  let gdefs ← defs.filterM grindAccepts
  let mk (tac : String) (ls : Array Name) : String :=
    let items := ls.toList.map (fun n => "_root_." ++ n.toString)
    s!"intros; {tac}{if items.isEmpty then "" else " [" ++ ", ".intercalate items ++ "]"}"
  for (tac, withL, withD) in [("grind", true, false), ("simp", true, false), ("grind", true, true),
      ("simp", true, true), ("grind", false, false), ("simp", false, false), ("omega", false, false),
      ("norm_num", true, false)] do
    if withD && defs.isEmpty then continue
    let base := if tac == "grind" then gls else ls
    let l := if withL then base ++ (if withD then (if tac == "grind" then gdefs else defs) else #[]) else #[]
    if withL && l.isEmpty then continue
    if ← tryTac t (mk tac l) then
      let mut keep := l
      for x in l do
        let fewer := keep.filter (· != x)
        if ← tryTac t (mk tac fewer) then keep := fewer
      return some (mk tac keep)
  return none

/-- A generalisation in common form: binders (shared variables, holes, premises) over a
conclusion, and each instance's value for each binder. `lctx` declares the holes and premises. -/
structure Gen where
  route : String
  lctx : LocalContext
  xs : Array Expr
  /-- `var` (a variable both instances share), `let`, `hole` or `prem` -/
  kinds : Array String
  concl : Expr
  v1 : Array Expr
  v2 : Array Expr
  holes : Nat

/-- The closure route for one pair. -/
def closurePair (c1 c2 : AUnit) : MetaM (Option Gen) := do
  let h1s ← closureHyps c1
  let h2s ← closureHyps c2
  let ((gt, prem), st) ← (do
    let gt ← au #[] c1.type c2.type
    let mut prem : Array (Expr × Expr × Expr) := #[]
    let mut used : Array Expr := #[]
    for h1 in h1s do
      if h2s.contains h1 then continue
      for h2 in h2s do
        if used.contains h2 || h1s.contains h2 then continue
        let saved ← get
        let n0 := saved.holes.size
        try
          let t ← au #[] (← inferType h1) (← inferType h2)
          if (← get).holes.size == n0 then
            prem := prem.push (t, h1, h2)
            used := used.push h2
            break
          else set saved
        catch _ => set saved
    return (gt, prem)).run {}
  if st.holes.isEmpty then return none
  -- the conclusion itself must not be a bare hole
  if let .fvar f := gt.getAppFn then
    if st.holes.any (·.fv == f) then return none
  let mut lctx ← getLCtx
  for h in st.holes do lctx := lctx.mkLocalDecl h.fv h.name h.type .default
  let mut ps := #[]
  for i in [0:prem.size] do
    let id ← mkFreshFVarId
    lctx := lctx.mkLocalDecl id (Name.mkSimple s!"h{i}") prem[i]!.1 .default
    ps := ps.push (mkFVar id)
  withLCtx lctx (← getLocalInstances) do
    let holesE := st.holes.map (mkFVar ·.fv)
    let outer ← closureFVars (#[gt] ++ prem.map (·.1) ++ st.holes.map (·.type)) (st.holes.map (·.fv))
    let kinds ← outer.mapM fun x => do
      return if (← x.fvarId!.getDecl).isLet then "let" else "var"
    return some { route := "closure", lctx := lctx, xs := outer ++ holesE ++ ps, kinds := kinds ++ st.holes.map (fun _ => "hole") ++ ps.map (fun _ => "prem"), concl := gt, v1 := outer ++ st.holes.map (·.v1) ++ prem.map (·.2.1), v2 := outer ++ st.holes.map (·.v2) ++ prem.map (·.2.2), holes := st.holes.size }

/-- The term route for one pair. -/
def termPair (c1 c2 : AUnit) : MetaM (Option Gen) := do
  let k1 : ProofAU.Cand := { decl := c1.decl, e := c1.e, type := c1.type, size := c1.size, key := "" }
  let k2 : ProofAU.Cand := { decl := c2.decl, e := c2.e, type := c2.type, size := c2.size, key := "" }
  let some r ← runPair k1 k2 | return none
  unless r.ok && r.siblingsOk do return none
  if r.holes.isEmpty then return none
  let mut lctx ← getLCtx
  for h in r.holes do lctx := lctx.mkLocalDecl h.fv h.name h.type .default
  withLCtx lctx (← getLocalInstances) do
    let kinds ← r.outer.mapM fun x => do
      return if (← x.fvarId!.getDecl).isLet then "let" else "var"
    return some { route := "term", lctx := lctx, xs := r.outer ++ r.holes.map (mkFVar ·.fv), kinds := kinds ++ r.holes.map (fun h => if h.isProp then "prem" else "hole"), concl := r.gt, v1 := r.outer ++ r.holes.map (·.v1), v2 := r.outer ++ r.holes.map (·.v2), holes := (r.holes.filter (!·.isProp)).size }

/-- Tidy a statement for reading, up to definitional equality: `(f ∘ g) x` is `f (g x)`,
β-redexes are reduced, and a natural-number literal that became a hole (`OfNat.ofNat x` with
`x : ℕ`) is the hole itself. -/
def tidyStmt (e : Expr) : MetaM Expr := do
  let e ← instantiateMVars e
  let e ← Core.transform e (post := fun x => do
    let x := x.headBeta
    if x.isAppOf ``Function.comp && x.getAppNumArgs ≥ 6 then
      let args := x.getAppArgs
      let f := args[3]!
      let g := args[4]!
      return .visit (mkAppN f (#[mkApp g args[5]!] ++ args.extract 6 args.size)).headBeta
    if x.isAppOfArity ``OfNat.ofNat 3 then
      let args := x.getAppArgs
      if args[0]!.isConstOf ``Nat && (args[1]!.isFVar || args[1]!.isBVar) then
        return .done args[1]!
    return .continue)
  return e

/-- Occurrences of a free variable in an expression. -/
partial def countFVar (e : Expr) (f : FVarId) : Nat :=
  match e with
  | .fvar g => if g == f then 1 else 0
  | .app a b => countFVar a f + countFVar b f
  | .lam _ t b _ | .forallE _ t b _ => countFVar t f + countFVar b f
  | .letE _ t v b _ => countFVar t f + countFVar v f + countFVar b f
  | .mdata _ b => countFVar b f
  | .proj _ _ b => countFVar b f
  | _ => 0

/-- Local instances of a local context (its class-typed declarations). -/
def localInsts (lctx : LocalContext) : MetaM LocalInstances := withLCtx lctx {} do
  let mut out := #[]
  for d in lctx do
    if d.isImplementationDetail then continue
    try
      if let some c ← isClass? d.type then out := out.push { className := c, fvar := d.toExpr }
    catch _ => pure ()
  return out

/-- From a generalisation to a lemma (piece 2): tidy it (drop binders nothing uses and repeated
premises), prove it by one call, drop the premises the call does without, print it in source form
under the scope of `sc`, name it, and print each instance's use of it. -/
def finish (g : Gen) (c1 c2 : AUnit) (shared : LocalContext) (sc : DeclScope) : MetaM (Option Cand) := do
  withLCtx g.lctx (← getLocalInstances) do
  let env ← getEnv
  let occursIn (x : Expr) (es : Array Expr) : MetaM Bool := do
    for e in es do
      if (← instantiateMVars e).containsFVar x.fvarId! then return true
    return false
  -- 1. binders nothing uses, from the last; repeated premises
  let mut keep : Array Nat := (List.range g.xs.size).toArray
  for i' in [0:g.xs.size] do
    let i := g.xs.size - 1 - i'
    if g.kinds[i]! == "prem" then continue
    let later ← (keep.filter (· > i)).mapM fun j => inferType g.xs[j]!
    unless ← occursIn g.xs[i]! (later.push g.concl) do keep := keep.filter (· != i)
  let mut seenT : Array Expr := #[]
  for i in keep do
    if g.kinds[i]! != "prem" then continue
    let t ← inferType g.xs[i]!
    if ← seenT.anyM (fun t' => isDefEq t t') then keep := keep.filter (· != i)
    else seenT := seenT.push t
  -- every binder is explicit, so each instance applies the lemma to all its values, except
  -- instance binders, which are found by unification
  let rec explicit : Nat → Expr → Expr
    | n + 1, .forallE x t b bi =>
      .forallE x t (explicit n b) (if bi == .instImplicit then bi else .default)
    | n + 1, .letE x t v b nd => .letE x t v (explicit n b) nd
    | _, e => e
  let mk (ks : Array Nat) : MetaM Expr := do
    tidyStmt (explicit ks.size (← mkForallFVars (ks.map (g.xs[·]!)) g.concl (usedLetOnly := false)))
  let instB ← g.xs.mapM fun x => do return (← x.fvarId!.getDecl).binderInfo == .instImplicit
  let stmt ← mk keep
  check stmt
  unless ← isProp stmt do return none
  if stmt.hasFVar then return none
  -- 2. one call; premises it does without
  -- statements that say nothing: the conclusion is a hole, or a hole is a type or an instance
  if let .fvar f := (conclusion g.concl).getAppFn then
    if g.xs.any (·.fvarId! == f) then return none
  for i in keep do
    if g.kinds[i]! != "hole" then continue
    let t ← inferType g.xs[i]!
    if t.isSort || (← isClass? t).isSome then return none
  -- over-generalised statements: a hole that occurs once is any value at all in that place
  -- (`∑ i, x1 i = ∑ n, x3 n`); such statements are false as a rule, and trying to prove them
  -- costs the most
  let types ← keep.mapM fun j => do instantiateMVars (← inferType g.xs[j]!)
  let concl ← instantiateMVars g.concl
  for i in keep do
    if g.kinds[i]! != "hole" then continue
    let f := g.xs[i]!.fvarId!
    let n := types.foldl (fun acc e => acc + countFVar e f) (countFVar concl f)
    if n ≤ 1 then return none
  -- A statement a lemma-free call proves is shallow and not kept, and one whose instances use
  -- fewer than two lemmas cannot be non-trivial: neither is worth the search.
  let ls := instanceLemmas env c1.e c2.e
  let shallow0 := (← tryTac stmt "intros; grind") || (← tryTac stmt "intros; simp")
  let ls' := ls.filter fun l => !plumbingLemma l && !internalLemma l
  let pf ← if shallow0 || ls'.size < 2 then pure none
    else proveOneCall stmt ls (instanceDefs env c1.e c2.e)
  if let some p := pf then
    for i in keep do
      if g.kinds[i]! != "prem" then continue
      let fewer := keep.filter (· != i)
      let rest ← (fewer.filter (· > i)).mapM fun j => inferType g.xs[j]!
      if ← occursIn g.xs[i]! (rest.push g.concl) then continue
      if ← tryTac (← mk fewer) p then keep := fewer
  -- binders only a dropped premise used
  for i' in [0:g.xs.size] do
    let i := g.xs.size - 1 - i'
    if !keep.contains i || g.kinds[i]! == "prem" then continue
    let later ← (keep.filter (· > i)).mapM fun j => inferType g.xs[j]!
    unless ← occursIn g.xs[i]! (later.push g.concl) do keep := keep.filter (· != i)
  let stmt ← mk keep
  let shallow := shallow0 || (← tryTac stmt "intros; grind") || (← tryTac stmt "intros; simp")
  let used := match pf with
    | some p => ls.filter fun l => (p.splitOn ("_root_." ++ l.toString)).length > 1
    | none => #[]
  -- 3. source form and name
  let disp ← ppClosed stmt
  let source ← withLCtx {} {} <| withScope sc <| ppSrc stmt (asType := true)
  let name := nameFor env stmt
  -- 4. each instance's use: the lemma applied to its values for the binders
  let mut apps := #[]
  for (u, vs) in [(c1, g.v1), (c2, g.v2)] do
    let l := subLCtx shared u.scope
    let args ← withLCtx l (← localInsts l) <| withScope sc do
      let mut out := #[]
      for i in keep do
        let k := g.kinds[i]!
        if k == "let" || instB[i]! then continue
        let v := vs[i]!
        if k == "prem" then
          -- a hypothesis by name; else the instance's own proof of it, printed; else a call
          -- with that proof's lemmas
          let t ← if v.isFVar then ppSrc v else ppSrc v (maxLen := 400) (proofsShown := true)
          match t with
          | some t => out := out.push (paren t)
          | none =>
            let ls ← (lemmasDeep env v).filter (fun l => !plumbingLemma l && !internalLemma l)
              |>.filterM grindAccepts
            out := out.push (if ls.isEmpty then "(by grind)" else
              "(by grind [" ++ ", ".intercalate (ls.toList.map (s!"_root_.{·}")) ++ "])")
        else
          out := out.push ((← ppSrc v (maxLen := 300)).map paren |>.getD "_")
      return out
    apps := apps.push (" ".intercalate (name :: args.toList))
  let mut vals := #[]
  for i in keep do
    if g.kinds[i]! == "hole" then vals := vals.push (← ppStr g.v1[i]!, ← ppStr g.v2[i]!)
  let nprem := (keep.filter (g.kinds[·]! == "prem")).size
  return some { u1 := c1.id, u2 := c2.id, route := g.route, statement := tk disp 3000,
                proof := pf.getD "", lemmas := used, holes := (keep.filter (g.kinds[·]! == "hole")).size,
                premises := nprem, roundTrip := source.isSome, shallow,
                nontrivial := used.size ≥ 2, values := vals, name, source, apps }

def pairKindRank (a b : AUnit) : Nat :=
  match a.kind, b.kind with
  | "theorem", "theorem" => 0
  | "step", "step" => 0
  | "core", "core" => 0
  | "chain", "chain" => 0
  | "step", "sub" | "sub", "step" => 1
  | _, _ => 2

def runAll (env : Environment) (decls : Array Name) (cfg : CollectCfg) (maxPairs : Nat)
    (scopes : Std.HashMap Name DeclScope) (seconds : Nat := 900) : MetaM Json := do
  let t0 ← IO.monoMsNow
  let (units, lctx) ← collect env decls cfg
  withLCtx lctx {} do
    let mut byKey : Std.HashMap String (Array Nat) := {}
    for u in units do
      byKey := byKey.insert (key env u) ((byKey.getD (key env u) #[]).push u.id)
    let mut pairs : Array (Nat × Nat × Nat × Nat) := #[]
    for (_, ids) in byKey.toList do
      for a in [0:ids.size] do
        for b in [a+1:ids.size] do
          let c1 := units[ids[a]!]!
          let c2 := units[ids[b]!]!
          -- sibling theorems pair with each other only
          if (c1.kind == "theorem") != (c2.kind == "theorem") then continue
          if c1.size * 4 < c2.size || c2.size * 4 < c1.size then continue
          if c1.decl == c2.decl && (c1.e.occurs c2.e || c2.e.occurs c1.e || c1.e == c2.e) then continue
          if c1.kind == "sub" && c2.kind == "sub" && c1.decl == c2.decl then continue
          pairs := pairs.push (pairKindRank c1 c2, min c1.size c2.size, ids[a]!, ids[b]!)
    pairs := pairs.qsort fun x y => x.1 < y.1 || (x.1 == y.1 && x.2.1 > y.2.1)
    let mut out : Array Cand := #[]
    let mut seen : Std.HashSet String := {}
    let mut tried := 0
    let mut byRoute : Std.HashMap String Nat := {}
    -- every structured pair (rank 0: theorems, steps, cores, chains) first, then sub-terms
    let mut perRank : Std.HashMap Nat Nat := {}
    for (rk, _, _, _) in pairs do perRank := perRank.insert rk (perRank.getD rk 0 + 1)
    let mut stopped := false
    for (rk, _, ia, ib) in pairs do
      if tried ≥ maxPairs && rk > 0 then break
      -- a time budget: pairs are in order of promise, so the run stops where it is
      if (← IO.monoMsNow) - t0 > seconds * 1000 then stopped := true; break
      if tried % 100 == 0 then
        IO.eprintln s!"[au] {tried} of {pairs.size} pairs, {out.size} candidates, {((← IO.monoMsNow) - t0) / 1000} s"
      tried := tried + 1
      let c1 := units[ia]!
      let c2 := units[ib]!
      if (← IO.getEnv "PACLIB_AU_TRACE").isSome then
        IO.eprintln s!"pair {tried}: {c1.decl} {c1.kind} {c1.name} {c1.size} / {c2.decl} {c2.kind} {c2.name} {c2.size}"
      let saved ← saveState
      let lim {α} (x : MetaM (Option α)) : MetaM (Option α) :=
        withTheReader Core.Context (fun c => { c with maxHeartbeats := 200000 * 1000 }) (withCurrHeartbeats do
          let saved ← saveState
          tryCatchRuntimeEx x (fun e => do
            trace s!"failed: {tk (← e.toMessageData.toString) 300}"
            saved.restore; pure none))
      -- the lemma goes before the earlier instance's declaration, in its scope
      let sc := scopes.getD c1.decl (.anonymous, [])
      let viaFinish (g : Option Gen) : MetaM (Option Cand) := do
        match g with
        | some g => lim (finish g c1 c2 lctx sc)
        | none => pure none
      let mut r ← if c1.kind == "core" || c2.kind == "core" then pure none
        else viaFinish (← lim (termPair c1 c2))
      if r.all (·.proof == "") then
        if let some c ← viaFinish (← lim (closurePair c1 c2)) then
          if r.isNone || c.proof != "" then r := some c
      saved.restore
      if let some c := r then
        byRoute := byRoute.insert c.route (byRoute.getD c.route 0 + 1)
        -- the same statement from another pair is another pair of instances (kept for clusters)
        unless seen.contains s!"{c.statement}|{c.u1}|{c.u2}" do
          seen := seen.insert s!"{c.statement}|{c.u1}|{c.u2}"
          out := out.push c
    let unitJ (u : AUnit) : MetaM Json := do
      return Json.mkObj [("decl", toJson u.decl.toString), ("kind", toJson u.kind),
        ("name", toJson u.name), ("size", toJson u.size), ("type", toJson (← ppStr u.type 300)),
        ("step", toJson u.step), ("stepOcc", toJson u.stepOcc),
        ("line", match u.line with | some (i, n) => toJson [i, n] | none => Json.null),
        ("width", toJson u.width), ("ofStep", toJson u.ofStep)]
    let mut cj := #[]
    for c in out do
      cj := cj.push (Json.mkObj [
        ("u1", ← unitJ units[c.u1]!), ("u2", ← unitJ units[c.u2]!), ("route", toJson c.route),
        ("statement", toJson c.statement), ("proof", toJson c.proof),
        ("lemmas", toJson (c.lemmas.map toString)), ("holes", toJson c.holes),
        ("premises", toJson c.premises), ("roundTrip", toJson c.roundTrip),
        ("shallow", toJson c.shallow), ("nontrivial", toJson c.nontrivial),
        ("values", Json.arr (c.values.map fun (a, b) => Json.arr #[toJson a, toJson b])),
        ("name", toJson c.name), ("source", match c.source with | some t => toJson t | none => Json.null),
        ("apps", toJson c.apps)])
    let count (k : String) := (units.filter (·.kind == k)).size
    return Json.mkObj [
      ("units", Json.mkObj [("theorem", toJson (count "theorem")), ("step", toJson (count "step")),
                            ("sub", toJson (count "sub")), ("core", toJson (count "core")), ("chain", toJson (count "chain"))]),
      ("pairs", toJson pairs.size), ("tried", toJson tried), ("stoppedByTime", toJson stopped),
      ("seconds", toJson (((← IO.monoMsNow) - t0) / 1000)),
      ("pairsByRank", toJson (perRank.toList.map fun (k, v) => (k, v))),
      ("found", toJson (byRoute.toList.map fun (k, v) => (k, v))),
      ("candidates", Json.arr cj)]

/-- Elaborate the file, then compare the units of the given theorems (all of the file's own
theorems when none are given). -/
def run (path : System.FilePath) (module : Name) (opts : Options) (decls : Array Name)
    (cfg : CollectCfg) (maxPairs : Nat) (seconds : Nat := 900) : IO Json := do
  let src ← IO.FS.readFile path
  let opts := opts.set `Elab.async false |>.set `maxHeartbeats (400000 : Nat) |>.set `pp.maxSteps (4000 : Nat) |>.set `maxRecDepth (20000 : Nat)
  let inputCtx := Parser.mkInputContext src path.toString
  let (header, parserState, messages) ← Parser.parseHeader inputCtx
  let (env, messages) ← processHeader header opts messages inputCtx (trustLevel := 1024)
    (mainModule := module)
  if messages.hasErrors then throw (IO.userError s!"failed to import the header of {path}")
  let cmdState := Command.mkState env messages opts
  let mut st : Frontend.State := { commandState := cmdState, parserState, cmdPos := parserState.pos }
  -- the namespace and `open`s each declaration was elaborated under
  let mut scopes : Std.HashMap Name DeclScope := {}
  let mut known : Std.HashSet Name := {}
  repeat
    let (done, st') ← (Frontend.processCommand { inputCtx }).run st
    st := { st' with commandState := { st'.commandState with messages := {} } }
    let sc := st.commandState.scopes.head!
    for (n, _) in st.commandState.env.constants.map₂.toList do
      unless known.contains n do
        known := known.insert n
        scopes := scopes.insert n (sc.currNamespace, sc.openDecls)
    if done then break
  let env := st.commandState.env
  let decls := if !decls.isEmpty then decls else
    env.constants.map₂.foldl (init := #[]) fun acc n ci =>
      if ci matches .thmInfo _ && !n.isInternal && (declRangeExt.find? env n).isSome then acc.push n else acc
  let full := decls.map fun d =>
    if env.contains d then d else
      (env.constants.map₂.foldl (init := none) fun acc n _ =>
        if acc.isNone && n.toString.endsWith ("." ++ d.toString) then some n else acc).getD d
  let coreCtx : Core.Context := { fileName := path.toString, fileMap := default, options := opts,
                                  maxHeartbeats := 400000 * 1000, maxRecDepth := 20000 }
  let (j, _) ← ((runAll env full cfg maxPairs scopes seconds).run' {} {}).toIO coreCtx { env }
  -- declaration line ranges, for the rewriter
  let ranges := full.filterMap fun d => (declRangeExt.find? env d).map fun r =>
    (d.toString, Json.arr #[toJson r.range.pos.line, toJson r.range.endPos.line])
  return j.setObjVal! "decls" (Json.mkObj ranges.toList)

end Paclib.AU
