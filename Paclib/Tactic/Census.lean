import Paclib.Tactic.Generalize

/-!
# E1 Stage A: the have-factoring census

For one file, re-elaborate it and collect *candidate propositions* with their contexts and proofs:

* theorem statements (binders introduced),
* `have` / `obtain` steps (`have h : T := …`, `obtain ⟨…⟩ : T := …`),
* `calc` steps and compositions of up to 3 adjacent `=` steps.

Then, without rewriting anything:

1. **Closure test.** For every `have`/`obtain`/`calc` step: does one automation call close it in
   its original context? `grind [L]`, then `simp [L]`, with `L` the lemma constants of the step's
   original proof, at most `--heartbeats` (default 400,000) each.
2. **Nested steps.** Every step inside another step's proof, classified as *hoist* (uses nothing
   the outer proof introduced), *hoist under ∀* (uses at most 4 such variables), or *lift* (the
   outer step becomes a lemma).
3. **Anti-unification.** Candidates at different positions are anti-unified pairwise (within a
   head bucket). Free variables are atoms; differing subterms become holes (at most 3). A
   generalization is *non-trivial* if it is not a bare relation of holes and its two instances'
   proofs use at least 2 distinct lemma constants. Generalizations are clustered by their shape;
   each cluster is proved once, by (a) abstracting one instance's proof over the hole values (and
   the hypotheses that mention them, which become hypotheses of the lemma) and re-checking it, or
   (b) `intros; grind [L]` / `intros; simp [L]` on the same statement. Coverage of the other
   instance (its statement is an instance of the lemma's conclusion) is checked by unification.

Output: one JSON object per file (see `Census.run`).
-/

namespace Paclib.Census

open Lean Meta Elab Term

/-! ## Candidates -/

structure Cand where
  id : Nat
  kind : String
  decl : Name
  /-- Source range of the step (or the declaration). -/
  rng : Nat × Nat
  line : Nat
  ctx : ContextInfo
  lctx : LocalContext
  type : Expr
  proof : Option Expr
  lemmas : Array Name
  /-- Id of the enclosing step, if this step is nested in another step's proof. -/
  nestedIn : Option Nat := none
  text : String := ""

def trunc (s : String) (n : Nat) : String := String.ofList (s.toList.take n)

/-- Plumbing constants that do not count as "lemmas used". -/
def stopRoots : List String :=
  ["Eq", "HEq", "Iff", "congr", "congrArg", "congrFun", "of_eq_true", "of_eq_false", "eq_self",
   "eq_true", "eq_false", "propext", "id", "trivial", "True", "False", "absurd", "Not", "And", "Or",
   "Exists", "letFun", "Function", "implies_congr", "forall_congr", "Classical", "Decidable", "rfl",
   "ne_eq", "not_false_eq_true", "and_self", "Lean", "Ne", "PUnit", "Unit", "Subtype", "dite_congr",
   "ite_congr", "eq_comm", "cast", "Bool", "Std", "instDecidableEqNat", "funext", "Quot", "Exists.intro",
   "of_decide_eq_true", "Nat.le.refl", "le_refl", "le_rfl", "forall_const", "implies_true",
   "Mathlib", "Aesop", "Linarith", "Mathlib.Tactic", "Batteries"]

def isPlumbing (n : Name) : Bool :=
  n.isInternal || (match n.getRoot with
    | .str _ s => stopRoots.contains s
    | _ => false) || stopRoots.contains n.toString ||
  (n.toString.splitOn "_proof_").length > 1 || (n.toString.splitOn "_simp_").length > 1 ||
  (n.toString.splitOn "match_").length > 1 || (n.toString.splitOn "._").length > 1

/-- Theorem constants of `e` that count as lemmas (most frequent first, at most `cap`). -/
def lemmaConsts (env : Environment) (e : Expr) (cap : Nat := 30) : Array Name := Id.run do
  let mut counts : Std.HashMap Name Nat := {}
  for c in e.getUsedConstants do
    if isPlumbing c then continue
    match env.find? c with
    | some (.thmInfo _) => counts := counts.insert c (counts.getD c 0 + 1)
    | _ => pure ()
  -- getUsedConstants is a set; keep a stable order by name
  let arr := counts.toArray.map (·.1) |>.qsort (fun a b => a.toString < b.toString)
  return arr.extract 0 cap

/-- A constant's value; theorems included (`value?` leaves them out). -/
def valueOf (ci : ConstantInfo) : Option Expr :=
  match ci with
  | .thmInfo t => some t.value
  | _ => ci.value? (allowOpaque := true)

/-- `lemmaConsts`, also looking inside the auxiliary theorems in which tactics such as `grind` hide
their proofs (Stage B, where most proofs are `grind` calls). -/
def lemmaConstsDeep (env : Environment) (e : Expr) (cap : Nat := 30) : Array Name := Id.run do
  let mut todo := #[e]
  let mut seen : Std.HashSet Name := {}
  let mut out : Array Name := #[]
  let mut fuel := 50
  while !todo.isEmpty && fuel > 0 do
    fuel := fuel - 1
    let x := todo.back!
    todo := todo.pop
    for l in lemmaConsts env x 200 do
      let ls := l.toString
      let internal := (ls.splitOn ".Internal.").length > 1 || (ls.splitOn "hcongr").length > 1 ||
        (ls.splitOn "Grind").length > 1 || l.isInternalDetail
      if !internal && !Meta.isInstanceCore env l && !out.contains l then out := out.push l
    for c in x.getUsedConstants do
      let s := c.toString
      if seen.contains c then continue
      if (s.splitOn "_proof_").length > 1 || (s.splitOn "_auxLemma").length > 1 then
        seen := seen.insert c
        if let some v := (env.find? c).bind valueOf then todo := todo.push v
  return out.extract 0 cap

/-! ## Syntax helpers -/

def slice (s : String) (a b : Nat) : String := String.Pos.Raw.extract s ⟨a⟩ ⟨b⟩

def lineOf (fm : FileMap) (a : Nat) : Nat := (fm.toPosition ⟨a⟩).line

partial def firstAtom (stx : Syntax) : String :=
  match stx with
  | .atom _ v => v
  | .node _ _ args => (args.toList.map firstAtom).find? (· != "") |>.getD ""
  | _ => ""

def within (inner outer : Nat × Nat) : Bool :=
  outer.1 ≤ inner.1 && inner.2 ≤ outer.2 && inner != outer

/-- `have`, `obtain`, `suffices` tactics (by their first token). -/
def isStepStx (stx : Syntax) : Bool :=
  stx.isOfKind `null == false && ["have", "obtain", "suffices", "have'"].contains (firstAtom stx) &&
    !stx.getKind.toString.startsWith "Lean.Parser.Term" && !(stx.getKind == `Lean.Parser.Tactic.tacticSeq1Indented)

def isCalcStx (stx : Syntax) : Bool :=
  stx.getKind == ``Lean.calcTactic || stx.getKind == ``Lean.calc

partial def findNodes (p : Syntax → Bool) (stx : Syntax) (acc : Array Syntax := #[]) : Array Syntax :=
  let acc := if p stx then acc.push stx else acc
  stx.getArgs.foldl (fun acc s => findNodes p s acc) acc

/-- The term after the first `:=` atom (at any depth, stopping at the first one found). -/
partial def afterAssign? (stx : Syntax) : Option Syntax :=
  let args := stx.getArgs
  let rec go (i : Nat) : Option Syntax :=
    if h : i < args.size then
      let a := args[i]
      if a.isAtom && a.getAtomVal == ":=" then args[i+1]?
      else match afterAssign? a with
        | some r => some r
        | none => go (i + 1)
    else none
  go 0

/-- The type in the first `typeSpec` (`: T`), or the term after a `:` atom. -/
partial def typeSpec? (stx : Syntax) : Option Syntax :=
  if stx.getKind == ``Lean.Parser.Term.typeSpec then stx[1]? else
  let args := stx.getArgs
  let rec go (i : Nat) : Option Syntax :=
    if h : i < args.size then
      let a := args[i]
      if a.isAtom && a.getAtomVal == ":" then args[i+1]?
      else if a.isAtom && a.getAtomVal == ":=" then none
      else match typeSpec? a with
        | some r => some r
        | none => go (i + 1)
    else none
  go 0

def rangeOf (stx : Syntax) : Option (Nat × Nat) :=
  match stx.getPos? (canonicalOnly := true), stx.getTailPos? (canonicalOnly := true) with
  | some a, some b => some (a.byteIdx, b.byteIdx)
  | _, _ => none

/-! ## Collecting candidates from a command's info nodes -/

structure Nodes where
  terms : Std.HashMap (Nat × Nat) (ContextInfo × TermInfo) := {}
  tacs : Std.HashMap (Nat × Nat) (ContextInfo × TacticInfo) := {}
  /-- Outermost tactic node starting at each position. -/
  tacsAt : Std.HashMap Nat ((Nat × Nat) × ContextInfo × TacticInfo) := {}
  steps : Array (ContextInfo × TacticInfo) := #[]
  /-- The outermost `by` block of each declaration (its `mctxAfter` has every assignment). -/
  roots : Std.HashMap Name (ContextInfo × TacticInfo) := {}

def indexNodes (nodes : Array (ContextInfo × Info)) : Nodes := Id.run do
  let mut n : Nodes := { terms := {}, tacs := {}, tacsAt := {}, steps := #[], roots := {} }
  for (ctx, info) in nodes do
    match info with
    | .ofTermInfo ti =>
      if let some r := rangeOf ti.stx then
        unless n.terms.contains r do n := { n with terms := n.terms.insert r (ctx, ti) }
    | .ofTacticInfo ti =>
      if let some r := rangeOf ti.stx then
        unless n.tacs.contains r do n := { n with tacs := n.tacs.insert r (ctx, ti) }
        let better := match n.tacsAt.get? r.1 with
          | some (r', _, _) => r.2 > r'.2
          | none => true
        if better && !ti.goalsBefore.isEmpty then n := { n with tacsAt := n.tacsAt.insert r.1 (r, ctx, ti) }
      if isStepStx ti.stx || isCalcStx ti.stx then
        n := { n with steps := n.steps.push (ctx, ti) }
      if ti.stx.getKind == ``Lean.Parser.Term.byTactic then
        if let some d := ctx.parentDecl? then
          unless n.roots.contains d do n := { n with roots := n.roots.insert d (ctx, ti) }
    | _ => pure ()
  return n

/-- Instantiate `e` with the first of the given metavariable contexts that leaves no mvar. -/
def instWith (ctx : ContextInfo) (lctx : LocalContext) (mctxs : List MetavarContext) (e : Expr) :
    IO (Option Expr) := do
  for m in mctxs do
    let r ← try
        ({ ctx with mctx := m } : ContextInfo).runMetaM lctx do
          let v ← instantiateMVars e
          return if v.hasExprMVar || v.hasSorry then none else some v
      catch _ => pure none
    if r.isSome then return r
  return none

/-- The elaborated proof (and its local context) of a proof syntax node. -/
def proofOf (n : Nodes) (stx : Syntax) (mctxs : List MetavarContext) :
    IO (Option (ContextInfo × LocalContext × Option Expr × Option Expr)) := do
  let some r := rangeOf stx | return none
  if stx.getKind == ``Lean.Parser.Term.byTactic then
    -- the `by` node itself, or (when `have … := by` moved the block into `case body`) the
    -- outermost tactic node at the start of its tactic sequence
    let inner := (stx[1]? >>= rangeOf).map (·.1)
    let some (ctx, ti) := n.tacs.get? r <|> (inner >>= n.tacsAt.get?).map (·.2) | return none
    let some g := ti.goalsBefore.head? | return none
    let some d := ti.mctxBefore.findDecl? g | return none
    let ty ← instWith ctx d.lctx [ti.mctxBefore] d.type
    let pf ← instWith ctx d.lctx (ti.mctxAfter :: mctxs) (mkMVar g)
    return some ({ ctx with mctx := ti.mctxAfter }, d.lctx, ty, pf)
  else
    let some (ctx, ti) := n.terms.get? r | return none
    let pf ← instWith ctx ti.lctx (ctx.mctx :: mctxs) ti.expr
    let ty ← match ti.expectedType? with
      | some t => instWith ctx ti.lctx (ctx.mctx :: mctxs) t
      | none => pure none
    return some (ctx, ti.lctx, ty, pf)

/-! ## Anti-unification (syntactic; free variables are atoms) -/

structure AUSt where
  holes : Array (Expr × Expr) := #[]
  bad : Bool := false

def explicitMask (env : Environment) (c : Name) (n : Nat) : Array Bool := Id.run do
  let some ci := env.find? c | return Array.replicate n true
  let mut t := ci.type
  let mut out := #[]
  for _ in [0:n] do
    match t with
    | .forallE _ _ b bi => out := out.push bi.isExplicit; t := b
    | _ => out := out.push true
  return out

partial def au (env : Environment) (a b : Expr) : StateM AUSt Expr := do
  let a := a.consumeMData
  let b := b.consumeMData
  if a == b then return a
  let hole : StateM AUSt Expr := do
    if a.hasLooseBVars || b.hasLooseBVars then
      modify fun s => { s with bad := true }
      return a
    let st ← get
    match st.holes.findIdx? (fun (x, y) => x == a && y == b) with
    | some i => return Generalize.mkPlaceholder i
    | none =>
      set { st with holes := st.holes.push (a, b) }
      return Generalize.mkPlaceholder st.holes.size
  match a, b with
  | .forallE n d1 b1 bi, .forallE _ d2 b2 _ => return .forallE n (← au env d1 d2) (← au env b1 b2) bi
  | .lam n d1 b1 bi, .lam _ d2 b2 _ => return .lam n (← au env d1 d2) (← au env b1 b2) bi
  | .app .., .app .. =>
    let fa := a.getAppFn
    let fb := b.getAppFn
    let xs := a.getAppArgs
    let ys := b.getAppArgs
    if xs.size != ys.size then return ← hole
    let sameHead := match fa, fb with
      | .const c _, .const d _ => c == d
      | .fvar x, .fvar y => x == y
      | _, _ => false
    if !sameHead then return ← hole
    let mask := match fa with
      | .const c _ => explicitMask env c xs.size
      | _ => Array.replicate xs.size true
    let mut args := #[]
    for i in [0:xs.size] do
      if mask[i]! then args := args.push (← au env xs[i]! ys[i]!)
      else args := args.push xs[i]!
    return mkAppN fa args
  | _, _ => hole

/-- Head key for bucketing: the head constant, and for a relation the head of its first explicit
argument. -/
def headKey (env : Environment) (e : Expr) : String :=
  let e := e.consumeMData
  let f := e.getAppFn
  match f with
  | .const c _ =>
    let xs := e.getAppArgs
    let mask := explicitMask env c xs.size
    let firstExplicit := (List.range xs.size).find? (fun i => mask[i]!)
    let sub := match firstExplicit with
      | some i => match xs[i]!.getAppFn.consumeMData with
        | .const d _ => d.toString
        | .fvar _ => "fvar"
        | _ => "other"
      | none => ""
    s!"{c}/{sub}"
  | .forallE .. => "forall"
  | .fvar _ => "fvar"
  | _ => "other"

/-- A bare relation of holes, or a hole: no structure to share. -/
def bareRelation (env : Environment) (g : Expr) : Bool :=
  (Generalize.placeholder? g).isSome ||
  (match g.getAppFn with
   | .const c _ =>
     let xs := g.getAppArgs
     let mask := explicitMask env c xs.size
     (List.range xs.size).all fun i => !mask[i]! || (Generalize.placeholder? xs[i]!).isSome
   | _ => false)

/-! ## Running tactics in a candidate's context -/

def localInstancesOf (lctx : LocalContext) : MetaM LocalInstances := do
  withLCtx lctx #[] do
    let mut out : LocalInstances := #[]
    for d in lctx do
      if d.isImplementationDetail then continue
      if let some c ← isClass? d.type then out := out.push { className := c, fvar := d.toExpr }
    return out

/-- The universe parameters of a goal: printed statements may name them (`ZFSet.{u_1}`). -/
def levelNamesOf (lctx : LocalContext) (type : Expr) : MetaM (List Name) := do
  let mut s := collectLevelParams {} (← instantiateMVars type)
  for d in lctx do s := collectLevelParams s (← instantiateMVars d.type)
  return s.params.toList

/-- Run tactic `text` on goal `type` in `lctx`. True iff it closes the goal without errors (and without `sorry`, unless `stubs`). -/
def closes (ctx : ContextInfo) (lctx : LocalContext) (type : Expr) (text : String)
    (heartbeats : Nat) (stubs : Bool := false) : IO (Bool × String) := do
  let env := ctx.env
  if (← IO.getEnv "PACLIB_HF_DEBUG").isSome then IO.eprintln s!"[closes] {(text.replace "\n" " ").take 120}"
  if (← IO.getEnv "PACLIB_HF_DEBUG") == some "2" then IO.eprintln text
  let stx ← match Parser.runParserCategory env `tactic text with
    | .ok s => pure s
    | .error e => return (false, s!"parse: {e}")
  try
    ctx.runMetaM lctx do
      let insts ← localInstancesOf lctx
      withLCtx lctx insts do
        withTheReader Core.Context (fun c => { c with maxHeartbeats := heartbeats * 1000 }) do
          Core.withCurrHeartbeats do
            let g ← mkFreshExprMVar type
            let msgs ← Core.getMessageLog
            Core.resetMessageLog
            let levels ← levelNamesOf lctx type
            try
              let rest ← Term.TermElabM.run' (ctx := { declName? := ctx.parentDecl? }) do
                Term.withLevelNames levels <| Term.withoutErrToSorry do
                  Tactic.run g.mvarId! (Tactic.evalTactic stx)
              let log ← Core.getMessageLog
              if log.hasErrors then
                let m ← (log.toList.filter (·.severity == .error)).head!.toString
                return (false, "error: " ++ trunc m (if (← IO.getEnv "PACLIB_HF_DEBUG").isSome then 3000 else 200))
              if !rest.isEmpty then return (false, "goals left")
              if stubs then return (true, "")
              let v ← instantiateMVars g
              if v.hasSorry || v.hasExprMVar then return (false, "sorry or mvars")
              return (true, "")
            finally Core.setMessageLog msgs
  catch ex => return (false, trunc (toString ex) 200)

def nameList (ls : Array Name) : String :=
  ", ".intercalate (ls.toList.map fun n => "_root_." ++ n.toString)

def withLemmas (tac : String) (ls : Array Name) : String :=
  if ls.isEmpty then tac else s!"{tac} [{nameList ls}]"

/-- The lemmas of `ls` that `grind` accepts as parameters (some have no usable E-matching pattern,
and one such lemma makes the whole call fail). Tested once each, on the goal `True`. -/
def grindable (cache : IO.Ref (Std.HashMap Name Bool)) (ctx : ContextInfo) (ls : Array Name) :
    IO (Array Name) := do
  let mut out := #[]
  for l in ls do
    let ok ← match (← cache.get).get? l with
      | some b => pure b
      | none => do
        let (b, _) ← closes ctx {} (mkConst ``True) (withLemmas "grind" #[l]) 20000
        cache.modify (·.insert l b)
        pure b
    if ok then out := out.push l
  return out

/-! ## Generalization: lift an instance's proof over the hole values -/

/-- Replace `v` by `y` in `e` (an fvar by `replaceFVar`, anything else by `kabstract`). -/
def replaceVal (e v y : Expr) : MetaM Expr := do
  if v.isFVar then return e.replaceFVar v y
  let a ← kabstract e v
  return a.instantiate1 y

structure Lifted where
  type : Expr
  proof : Option Expr
  hyps : Nat
  params : Nat
  deriving Inhabited

/-- Build the lifted statement (and proof, if it checks) of instance `c` with hole values `vs`.
Runs in `c`'s context. -/
def lift (c : Cand) (vs : Array Expr) (heartbeats : Nat) : IO (Option Lifted × String) := do
  let some p := c.proof | return (none, "no proof term")
  try
    c.ctx.runMetaM c.lctx do
      let insts ← localInstancesOf c.lctx
      withLCtx c.lctx insts do
      withTheReader Core.Context (fun cc => { cc with maxHeartbeats := heartbeats * 1000 }) do
      Core.withCurrHeartbeats do
        -- replace compound values before variables (a variable may occur inside a compound value)
        let order := (Array.range vs.size).qsort fun i j =>
          (!vs[i]!.isFVar && vs[j]!.isFVar) || (vs[i]!.isFVar == vs[j]!.isFVar && vs[i]!.approxDepth > vs[j]!.approxDepth)
        let vs := order.map (vs[·]!)
        let tys ← vs.mapM inferType
        let names := (Array.range vs.size).map fun i => Name.mkSimple s!"y{i+1}"
        withLocalDeclsDND (names.zip tys) fun ys => do
          let mut t := c.type
          let mut pf0 := p
          for i in [0:vs.size] do
            t ← replaceVal t vs[i]! ys[i]!
            pf0 ← replaceVal pf0 vs[i]! ys[i]!
          let used := (collectFVars {} pf0).fvarIds
          -- hypotheses the proof uses whose types mention a hole value
          let mut hypDecls : Array (Name × Expr) := #[]
          let mut replaced : Array FVarId := #[]
          for d in c.lctx do
            if !used.contains d.fvarId || d.isImplementationDetail then continue
            if !(← isProp d.type) then continue
            let mut ht := d.type
            for i in [0:vs.size] do ht ← replaceVal ht vs[i]! ys[i]!
            if ht != d.type then
              hypDecls := hypDecls.push (d.userName, ht)
              replaced := replaced.push d.fvarId
          withLocalDeclsDND hypDecls fun hs => do
            let mut pf := pf0
            for i in [0:replaced.size] do pf := pf.replaceFVar (mkFVar replaced[i]!) hs[i]!
            -- the other free variables become parameters, in context order
            let mut fvs := (collectFVars {} pf).fvarIds ++ (collectFVars {} t).fvarIds
            for h in hs do fvs := fvs ++ (collectFVars {} (← inferType h)).fvarIds
            let mut seen : Std.HashSet FVarId := {}
            let mut todo := fvs
            while !todo.isEmpty do
              let f := todo.back!
              todo := todo.pop
              if seen.contains f then continue
              seen := seen.insert f
              if let some d := c.lctx.find? f then
                todo := todo ++ (collectFVars {} d.type).fvarIds
                if let some v := d.value? then todo := todo ++ (collectFVars {} v).fvarIds
            let params := c.lctx.foldl (init := #[]) fun acc d =>
              if seen.contains d.fvarId && !replaced.contains d.fvarId && !d.isImplementationDetail
              then acc.push d.toExpr else acc
            let ys' := ys.filter fun y => seen.contains y.fvarId! || true
            let all := params ++ ys' ++ hs
            let lt ← mkForallFVars all t
            let lp ← mkLambdaFVars all pf
            let ok ← try
                Meta.check lp
                isDefEq (← inferType lp) lt
              catch _ => pure false
            let lt ← instantiateMVars lt
            if lt.hasLooseBVars || lt.hasFVar then return (none, "statement not closed")
            return (some { type := lt, proof := if ok then some lp else none, hyps := hs.size,
                           params := params.size }, if ok then "" else "proof does not re-check")
  catch ex => return (none, trunc (toString ex) 200)

/-- Is `c`'s statement an instance of the conclusion of the closed statement `lt`? -/
def covers (c : Cand) (lt : Expr) : IO Bool := do
  try
    c.ctx.runMetaM c.lctx do
      let insts ← localInstancesOf c.lctx
      withLCtx c.lctx insts do
        let (_, _, concl) ← forallMetaTelescope lt
        isDefEq concl c.type
  catch _ => return false

/-- Text that names auxiliary declarations made while elaborating a proof (`foo._proof_2`,
`foo._simp_3`, …): they do not exist when the text is elaborated again. -/
def hasAuxNames (t : String) : Bool :=
  ["._proof_", "._simp_", "._auxLemma", "._unary", "_private.", "._closed"].any (fun a => (t.splitOn a).length > 1)

/-- Replace each `⋯` (an elided proof) by `(by grind)`: proofs are irrelevant, so any proof of
the same proposition will do. -/
def fillProofs (t : String) : String := t.replace "⋯" "(by grind)"

/-- One line, proofs shown, for text that is pasted back into a file. When a shown proof names
an auxiliary declaration, proofs are elided and each is re-proved by `grind`. -/
def ppPaste (ctx : ContextInfo) (lctx : LocalContext) (e : Expr) (mvars : Bool := false)
    (strict : Bool := false) : IO (Option String) := do
  try
    ctx.runMetaM lctx do
     withLCtx lctx (← localInstancesOf lctx) do
      -- binder types taken from a goal's context may still name assigned metavariables
      let e ← instantiateMVars e
      -- strict (statements pasted as `have` types): `let` values keep their types
      let letT : Options → Options := if strict && (e.find? (·.isLet)).isSome
        then (fun o => o.setBool `pp.letVarTypes true) else id
      let render (extra0 : Options → Options) : MetaM (Option String) := do
        let extra := fun o => extra0 (letT o)
        let full ← withOptions (fun o => extra (o.setBool `pp.proofs true |>.setBool `pp.mvars mvars)) do
          return (← PrettyPrinter.ppExpr e).pretty 100000
        let el ← withOptions (fun o => extra (o.setBool `pp.proofs false |>.setBool `pp.mvars mvars)) do
          return (← PrettyPrinter.ppExpr e).pretty 100000
        -- shown proofs are used unless they name auxiliary declarations or are long
        if !hasAuxNames full && full.length ≤ el.length + 60 then return some full
        let t := fillProofs el
        return if hasAuxNames t then none else some t
      -- the printed text must elaborate back to `e` (approved 2026-12-16: print coercions
      -- explicitly where the default printing does not round-trip)
      let roundTrips (s : String) : MetaM Bool := withoutModifyingState do
       -- local instances (an `obtain ⟨enc⟩ := nonempty_encodable I`) are instances here too
       withLCtx lctx (← localInstancesOf lctx) do
        match Parser.runParserCategory (← getEnv) `term s with
        | .error _ => return false
        | .ok stx =>
          try
            let levels ← levelNamesOf lctx e
            let e' ← (Term.withLevelNames levels do
              let x ← Term.elabTerm stx none
              Term.synthesizeSyntheticMVarsNoPostponing
              instantiateMVars x).run'
            if e'.hasExprMVar then return false
            isDefEq e' e
          catch _ => return false
      -- `pp.analyze` can take all memory on a large term
      let big := e.sizeWithoutSharing > 3000
      if (← IO.getEnv "PACLIB_HF_DEBUG").isSome then
        IO.eprintln s!"[ppPaste] size {e.sizeWithoutSharing} mvars {e.hasMVar}"
      let some b ← render id | return none
      if e.hasMVar || (← IO.getEnv "PACLIB_NO_ROUNDTRIP").isSome then return some b
      if ← roundTrips b then return some b
      for f in [fun (o : Options) => o.setBool `pp.coercions false,
                fun (o : Options) => o.setBool `pp.funBinderTypes true,
                fun (o : Options) => (o.setBool `pp.funBinderTypes true).setBool `pp.coercions false,
                fun (o : Options) => if big then o else o.setBool `pp.analyze true,
                fun (o : Options) => o.setBool `pp.numericTypes true,
                fun (o : Options) => (o.setBool `pp.numericTypes true).setBool `pp.coercions false] do
        if let some t ← render f then
          if ← roundTrips t then return some t
      if strict then
        for f in [fun (o : Options) => ((o.setBool `pp.numericTypes true).setBool `pp.funBinderTypes true).setBool `pp.piBinderTypes true,
                  fun (o : Options) => (((o.setBool `pp.numericTypes true).setBool `pp.funBinderTypes true).setBool `pp.piBinderTypes true).setBool `pp.coercions.types true,
                  fun (o : Options) => if big then o else (o.setBool `pp.analyze true).setBool `pp.numericTypes true,
                  -- last resort: every argument shown (an implicit the elaborator cannot infer back)
                  fun (o : Options) => if big then o else (o.setBool `pp.explicit true).setBool `pp.proofs false] do
          if let some t ← render f then
            if ← roundTrips t then return some t
        return none
      return some b
  catch _ => return none

/-- One line, proofs shown: for text that is pasted back into a file. -/
def ppWide (ctx : ContextInfo) (lctx : LocalContext) (e : Expr) : IO String := do
  match ← ppPaste ctx lctx e with
  | some t => return t
  | none => return toString e

def ppIn (ctx : ContextInfo) (lctx : LocalContext) (e : Expr) : IO String := do
  try ctx.runMetaM lctx do return toString (← ppExpr e)
  catch _ => return toString e

/-! ## The census of one file -/

structure Cfg where
  /-- In the units of the `maxHeartbeats` option (×1000 internal heartbeats). -/
  heartbeats : Nat := 400000
  maxProve : Nat := 300
  /-- Budget for route (b) and the shallowness check (same units as `heartbeats`). -/
  proveHeartbeats : Nat := 100000
  closure : Bool := true
  /-- Also find a one-call proof (pruned lemma list) for each proved, covered cluster (Stage B). -/
  calls : Bool := false

def jsonRange (src : String) (r : Nat × Nat) : Json :=
  let fm := FileMap.ofString src
  Json.mkObj [("line", lineOf fm (r.1)), ("endLine", lineOf fm (r.2))]

/-- Collect the candidates of one command. -/
def collect (env : Environment) (nodes : Array (ContextInfo × Info)) (src : String) (fm : FileMap)
    (newThms : Array Name) (startId : Nat) (deep : Bool := false) : IO (Array Cand) := do
  let lemmaConsts := fun (env : Environment) (e : Expr) => if deep then lemmaConstsDeep env e else lemmaConsts env e
  let n := indexNodes nodes
  let mut out : Array Cand := #[]
  let mut nextId := startId
  let rootM : Name → List MetavarContext := fun d => match n.roots.get? d with
    | some (_, ti) => [ti.mctxAfter]
    | none => []
  -- theorem statements
  for thm in newThms do
    let some ci := env.find? thm | continue
    let some (ctx0, _) := nodes[0]? | continue
    let ctx := { ctx0 with env, ngen := { namePrefix := `census ++ (Name.mkNum .anonymous nextId) } }
    let r ← try
        ctx.runMetaM {} do
          forallTelescope ci.type fun xs body => do
            let pf := (if deep then valueOf ci else ci.value?).map fun v => v.beta xs
            return some ((← getLCtx), body, pf)
      catch _ => pure none
    let some (lctx, body, pf) := r | continue
    let pos := (match n.roots.get? thm with
      | some (_, ti) => rangeOf ti.stx
      | none => none).getD (0, 0)
    out := out.push { id := nextId, kind := "theorem", decl := thm, rng := pos, line := lineOf fm (pos.1),
                      ctx, lctx, type := body, proof := pf,
                      lemmas := pf.map (lemmaConsts env) |>.getD #[] }
    nextId := nextId + 1
  -- have / obtain steps
  let mut stepRanges : Array ((Nat × Nat) × Nat) := #[]
  let mut seenStarts : Std.HashSet Nat := {}
  for (ctx, ti) in n.steps do
    let k := ti.stx.getKind
    let some decl := ctx.parentDecl? | continue
    let some rng := rangeOf ti.stx | continue
    if seenStarts.contains rng.1 then continue
    seenStarts := seenStarts.insert rng.1
    let line := lineOf fm (rng.1)
    let text := (slice src rng.1 rng.2)
    if isCalcStx ti.stx then
      -- calc steps: `term := proof`
      let steps := findNodes (fun s => s.getKind == ``Lean.calcFirstStep || s.getKind == ``Lean.calcStep) ti.stx
      let mut prev : Array (Expr × Option Expr) := #[]
      let mut prevC : Array (ContextInfo × LocalContext) := #[]
      let mut prevR : Array (Nat × Nat) := #[]
      for st in steps do
        let some pfStx := afterAssign? st | continue
        let some relStx := st[0]? | continue
        let some relRng := rangeOf relStx | continue
        let some srng := rangeOf st | continue
        let relTy ← match n.terms.get? relRng with
          | some (c, t) => instWith c t.lctx (c.mctx :: ti.mctxAfter :: rootM decl) t.expr
          | none => pure none
        let some (pctx, plctx, ety, pf) ← proofOf n pfStx (ti.mctxAfter :: rootM decl) | continue
        let some ty := relTy <|> ety | continue
        out := out.push { id := nextId, kind := "calc", decl, rng := srng, line := lineOf fm (srng.1),
                          ctx := pctx, lctx := plctx, type := ty, proof := pf,
                          lemmas := pf.map (lemmaConsts env) |>.getD #[],
                          text := (slice src srng.1 srng.2) }
        nextId := nextId + 1
        prev := prev.push (ty, pf)
        prevC := prevC.push (pctx, plctx)
        prevR := prevR.push srng
      -- compositions of 2 and 3 adjacent `=` steps
      for len in [2, 3] do
        for i in [0:prev.size] do
          if i + len > prev.size then continue
          let seg := prev.extract i (i + len)
          let some (c0, l0) := prevC[i]? | continue
          let r ← try
              c0.runMetaM l0 do
                let mut acc := seg[0]!.1
                let mut accP := seg[0]!.2
                for j in [1:seg.size] do
                  let (t, p) := seg[j]!
                  let some (_, a, _) := acc.eq? | return none
                  let some (_, _, c) := t.eq? | return none
                  let newT ← mkEq a c
                  accP ← match accP, p with
                    | some p1, some p2 => (do return some (← mkEqTrans p1 p2)) <|> pure none
                    | _, _ => pure none
                  acc := newT
                return some (acc, accP)
            catch _ => pure none
          if let some (t, p) := r then
            out := out.push { id := nextId, kind := s!"calc{len}", decl, rng := (prevR[i]!.1, prevR[i + len - 1]!.2),
                              line := lineOf fm (prevR[i]!.1), ctx := c0, lctx := l0, type := t, proof := p,
                              lemmas := p.map (lemmaConsts env) |>.getD #[] }
            nextId := nextId + 1
      continue
    -- have / obtain
    let some pfStx := afterAssign? ti.stx | continue
    -- the step's own extent: up to the end of its proof (the info node of a `have` tactic can be
    -- its expansion `have … := …; ?_`, which spans the rest of the block)
    let rng := match rangeOf pfStx with
      | some (_, e) => (rng.1, e)
      | none => rng
    let text := slice src rng.1 rng.2
    let some (pctx, plctx, ety, pf) ← proofOf n pfStx (ti.mctxAfter :: rootM decl) | continue
    let tyStx? := typeSpec? ti.stx
    let ty ← match tyStx? >>= rangeOf >>= n.terms.get? with
      | some (c, t) => instWith c t.lctx (c.mctx :: ti.mctxAfter :: rootM decl) t.expr
      | none => pure none
    let some ty := ty <|> ety | continue
    let kind := match firstAtom ti.stx with
      | "obtain" => "obtain" | "suffices" => "suffices" | _ => "have"
    out := out.push { id := nextId, kind, decl, rng, line, ctx := pctx, lctx := plctx, type := ty,
                      proof := pf, lemmas := pf.map (lemmaConsts env) |>.getD #[], text }
    stepRanges := stepRanges.push (rng, nextId)
    nextId := nextId + 1
  -- nesting: the innermost enclosing have/obtain step of each candidate
  let owners := stepRanges
  out := out.map fun c =>
    if c.kind == "theorem" then c else
    let encl := owners.filter (fun (r, i) => within c.rng r && i != c.id)
    match encl.foldl (init := none) (fun (best : Option ((Nat × Nat) × Nat)) x =>
        match best with
        | none => some x
        | some b => if within x.1 b.1 then some x else some b) with
    | some (_, i) => { c with nestedIn := some i }
    | none => c
  -- Stage B: compositions of 2 and 3 consecutive main-chain `=` steps (`a = b`, `b = c`), the
  -- counterpart of the `calc` compositions once `calc` blocks have become steps
  if deep then
    let mains := (out.filter fun c => c.kind == "have" && c.nestedIn.isNone && c.proof.isSome).qsort
      (fun x y => x.rng.1 < y.rng.1)
    for len in [2, 3] do
      for i in [0:mains.size] do
        if i + len > mains.size then continue
        let seg := mains.extract i (i + len)
        let some first := seg[0]? | continue
        let some last := seg[seg.size - 1]? | continue
        if !seg.all (·.decl == first.decl) then continue
        let r ← try
            last.ctx.runMetaM last.lctx do
              let some p0 := first.proof | return none
              let mut acc ← instantiateMVars first.type
              let mut accP := p0
              for j in [1:seg.size] do
                let some sj := seg[j]? | return none
                let some pj := sj.proof | return none
                let t ← instantiateMVars sj.type
                let some (_, a, b) := acc.consumeMData.eq? | return none
                let some (_, b', c) := t.consumeMData.eq? | return none
                if b != b' then return none
                accP ← mkEqTrans accP pj
                acc ← mkEq a c
              return some (acc, accP)
          catch _ => pure none
        if let some (t, p) := r then
          out := out.push { id := nextId, kind := s!"chain{len}", decl := last.decl,
                            rng := (first.rng.1, last.rng.2), line := first.line, ctx := last.ctx,
                            lctx := last.lctx, type := t, proof := some p, lemmas := lemmaConsts env p }
          nextId := nextId + 1
  return out

end Paclib.Census

namespace Paclib.Census

open Lean Meta Elab

/-! ## H-form (syntactic) -/

def automation : List String :=
  ["grind", "grind?", "simp", "simp?", "simp_all", "simp_all?", "omega", "ring", "ring_nf", "linarith",
   "nlinarith", "positivity", "norm_num", "decide", "rw", "rwa", "aesop", "exact?", "tauto", "trivial",
   "rfl", "simpa", "exact_mod_cast", "norm_cast", "push_cast", "gcongr", "bound", "fun_prop", "continuity",
   "measurability", "contradiction", "assumption", "subst", "infer_instance", "native_decide", "field_simp",
   "linear_combination", "polyrith", "abel", "group", "noncomm_ring", "exact", "apply", "refine", "use",
   "exists", "constructor", "left", "right", "nlinarith!", "ext", "congr", "funext", "lia"]

def firstWord (s : String) : String :=
  ((String.ofList (s.toList.dropWhile Char.isWhitespace)).splitOn " ").head!.splitOn "\n" |>.head! |>.replace "[" "" |>.replace "(" ""

/-- Tactics of a `by` block (top level of its sequence). A block that is one `classical` or
`open … in` wrapper is read through: its body is the sequence. -/
partial def mainSeq (by_ : Syntax) : Array Syntax :=
  let seq := findNodes (fun s => s.getKind == ``Lean.Parser.Tactic.tacticSeq1Indented ||
    s.getKind == ``Lean.Parser.Tactic.tacticSeqBracketed) by_
  match seq[0]? with
  | none => #[]
  | some sq =>
    let items := (if sq.getKind == ``Lean.Parser.Tactic.tacticSeqBracketed then sq[1] else sq[0]).getSepArgs
    if items.size == 1 && (firstAtom items[0]! == "classical" || firstAtom items[0]! == "open") then
      let it := items[0]!
      let inner := mainSeq (it.setArg 0 Syntax.missing)
      -- only when the body found runs to the wrapper's end (it is the wrapper's own body)
      match inner.back? >>= rangeOf, rangeOf it with
      | some (_, e1), some (_, e2) => if e1 == e2 && !inner.isEmpty then inner else items
      | _, _ => items
    else items

def seqItems (src : String) (by_ : Syntax) : Array String :=
  (mainSeq by_).map fun it => ((rangeOf it).map fun (a, b) => slice src a b).getD ""

/-- One closing call: optional `intro`/`rintro`, then one automation call (or a short `exact`),
`;`/`<;>` not allowed. -/
def oneCall (items : Array String) : Bool :=
  let items := items.filter (fun t => !(firstWord t == "intro" || firstWord t == "rintro" || firstWord t == "intros"))
  items.size == 1 && (let t := String.ofList ((items[0]!.toList.dropWhile Char.isWhitespace).reverse.dropWhile Char.isWhitespace).reverse
    let w := firstWord t
    !((t.splitOn ";").length > 1) && !((t.splitOn "<;>").length > 1) &&
    -- a single call that spans lines is one call (the owner's decisions of 2026-12-16 and 2026-12-18)
    automation.contains w && (if w == "exact" || w == "apply" || w == "refine" || w == "use" then t.length ≤ 106 else true))

/-- Words whose argument is a proof term (the owner's decisions, 2026-12-16/17: a `refine`/`exact`
term with `(by …)` sub-terms of one call each is one call, however long). -/
def termWords : List String := ["exact", "refine", "refine'", "apply", "use", "exists", "exacts"]

mutual
/-- Every `by` block inside `stx` (outermost ones) is one call. -/
partial def nestedBysOk (src : String) (stx : Syntax) : Bool :=
  if stx.getKind == ``Lean.Parser.Term.byTactic then oneCallStx src (mainSeq stx)
  else stx.getArgs.all (nestedBysOk src)

/-- One call, read from the syntax: `oneCall`, or one `exact`/`refine`/… term (after optional
`intro`s) whose `by` sub-terms are each one call. -/
partial def oneCallStx (src : String) (items : Array Syntax) : Bool :=
  let text (it : Syntax) := ((rangeOf it).map fun (a, b) => slice src a b).getD ""
  if oneCall (items.map text) then true else
  let rest := items.filter fun it =>
    let w := firstWord (text it)
    !(w == "intro" || w == "rintro" || w == "intros")
  match rest with
  | #[it] =>
    termWords.contains (firstWord (text it)) &&
      it.getKind != `Lean.Parser.Tactic.«tactic_<;>_» && it.getArgs.all (nestedBysOk src)
  | _ => false
end

/-- A term proof (`:= t`) is one call when its `by` sub-terms are. -/
def termProofOk (src : String) (p : Syntax) : Bool := nestedBysOk src p

/-- Tactics that split the goal into cases (the owner's amendment: a split whose every arm is
one call counts as one call). -/
def splitWords : List String :=
  ["cases", "rcases", "induction", "interval_cases", "fin_cases", "split_ifs", "by_cases", "obtain",
   "match", "split", "cases'", "induction'", "rcases'", "mod_cases", "omega_nat"]

def trimS (s : String) : String :=
  String.ofList ((s.toList.dropWhile Char.isWhitespace).reverse.dropWhile Char.isWhitespace).reverse

/-- Tactics that leave the goal's pieces as new goals: `refine f ?_ ?_` or `apply f`, followed by one
bullet per goal, each one call (the owner's rule of 2026-12-19, like a case split). -/
def goalWords : List String := ["refine", "refine'", "apply"]

/-- `split <;> call` (one or more splits, then one call). -/
def splitThenCall (t : String) : Bool :=
  let parts := (trimS t).splitOn "<;>"
  parts.length ≥ 2 &&
    (parts.dropLast.all fun p => splitWords.contains (firstWord p) && !((p.splitOn ";").length > 1)) &&
    oneCall #[parts.getLast!]

/-- An arm: steps (each with a one-call proof), then one call. -/
def armChainOk (src : String) (items : Array Syntax) : Bool :=
  let text (it : Syntax) := ((rangeOf it).map fun (a, b) => slice src a b).getD ""
  match items.back? with
  | none => false
  | some lst =>
    oneCallStx src #[lst] &&
      (items.pop.all fun it =>
        let w := firstWord (text it)
        if w == "have" || w == "obtain" || isStepStx it then
          match afterAssign? it with
          | some p => if p.getKind == ``Lean.Parser.Term.byTactic then oneCallStx src (mainSeq p)
                      else termProofOk src p
          | none => false
        else w == "intro" || w == "rintro" || w == "set" || w == "let")

/-- A split tactic with `| c => …` arms, each arm one call. -/
def splitArmsOneCall (src : String) (it : Syntax) : Bool :=
  splitWords.contains (firstWord (((rangeOf it).map fun (a, b) => slice src a b).getD "")) &&
  let alts := findNodes (fun s => s.getKind == ``Lean.Parser.Tactic.inductionAlt ||
    s.getKind == ``Lean.Parser.Term.matchAlt) it
  !alts.isEmpty && alts.all fun a =>
    let seqs := findNodes (fun s => s.getKind == ``Lean.Parser.Tactic.tacticSeq1Indented ||
      s.getKind == ``Lean.Parser.Tactic.tacticSeqBracketed) a
    match seqs[0]? with
    | none =>
      -- a term arm (`| c => e`): short is fine
      match a.getArgs.back? >>= rangeOf with
      | some (x, y) => (slice src x y).length ≤ 106
      | none => false
    | some sq =>
      let items := (if sq.getKind == ``Lean.Parser.Tactic.tacticSeqBracketed then sq[1] else sq[0]).getSepArgs
      -- steps that use `ih` or the constructor's arguments sit inside their arm (2026-12-16)
      armChainOk src items

/-- A bullet `· tac…` whose body is one call. -/
def bulletOneCall (src : String) (it : Syntax) : Bool :=
  let t := trimS (((rangeOf it).map fun (a, b) => slice src a b).getD "")
  (t.startsWith "·" || t.startsWith ". ") &&
  (oneCall (seqItems src it) || (seqItems src it).size == 1 && splitThenCall (seqItems src it)[0]! ||
    armChainOk src (mainSeq it))

/-- After leading `intro`s: a case split whose arms are one call each (`| c => call` arms,
`split <;> call`, or one bullet per goal), the owner's rule (7) of 2026-12-18. -/
def introsThenSplit (src : String) (items : Array Syntax) : Bool :=
  let text (it : Syntax) := ((rangeOf it).map fun (a, b) => slice src a b).getD ""
  let isIntroW (it : Syntax) := let w := firstWord (text it); w == "intro" || w == "intros" || w == "rintro"
  let rest := items.toList.dropWhile isIntroW |>.toArray
  match rest[0]? with
  | none => false
  | some it =>
    let w := firstWord (text it)
    (splitWords.contains w || goalWords.contains w && rest.size ≥ 2) &&
      -- a lone split that closes the goal (no arms left, e.g. `cases h` on an impossible case)
      ((rest.size == 1 && (splitArmsOneCall src it || splitThenCall (text it) ||
          (findNodes (fun s => s.getKind == ``Lean.Parser.Tactic.inductionAlt) it).isEmpty)) ||
       (rest.size ≥ 2 && !(((text it).splitOn "<;>").length > 1) && (rest.extract 1 rest.size).all (bulletOneCall src)))

def stepProofOk (src : String) (stx : Syntax) : Bool :=
  match afterAssign? stx with
  | none => false
  | some p =>
    if p.getKind == ``Lean.Parser.Term.byTactic then
      let items := seqItems src p
      oneCall items || oneCallStx src (mainSeq p) || (items.size == 1 && splitThenCall items[0]!) ||
        introsThenSplit src (mainSeq p) ||
        (items.size == 1 && (findNodes (fun s => s.getKind == ``Lean.Parser.Tactic.tacticSeq1Indented) p)[0]?.any
          (fun sq => sq[0].getSepArgs.size == 1 && splitArmsOneCall src sq[0].getSepArgs[0]!))
    else (match rangeOf p with
      | some (a, b) => (slice src a b).length ≤ 100
      | none => false) || termProofOk src p

/-! ## H-form, the owner's definition of 2026-12-20

A proof is a list of steps (`have`, `let`, `set`, `intro`, `replace`, and `rintro` that only names
things), then the proof of the goal (`show T` and any tactics). An `obtain` or `choose` stands in the
proof of the goal, with one tactic after it (the owner, 2026-12-27; SPEC §6.3). A step's own
proof and the proof of the goal are *leaf proofs*: tactics that work on the goal, with no steps of
their own, no tactic that rewrites a hypothesis and leaves the goal open (`simp at h`, `rw … at h`,
`specialize h`: those become steps), and every arm of a split and every bullet one `exact` (every
other arm or bullet becomes a step, the owner, 2026-12-28). Tactics that change hypotheses and the goal together and cannot be
split (`subst`, `cases h`, `simp_all`, `contrapose`) are goal tactics. The old definition (one call
per step, §13–§23 of docs/E1.md) is kept as the strict level. -/

/-- Words that make a step (a hypothesis or definition added to the context). -/
def contextWords : List String :=
  ["have", "haveI", "have'", "let", "letI", "set", "replace"]

/-- No `|` in a pattern: `obtain`, `rcases` or `rintro` only unpacks, and does not split. -/
def unpackOnly (t : String) : Bool := !((t.splitOn "|").length > 1)

/-- The text outside all brackets. -/
def outsideBrackets (t : String) : String := Id.run do
  let mut depth := 0
  let mut out := ""
  for c in t.toList do
    if "([{⟨".contains c then depth := depth + 1
    else if ")]}⟩".contains c then depth := depth - 1
    else if depth == 0 then out := out.push c
  return out

/-- `intro x`, or a `rintro` that only names or unpacks things. `rintro rfl` is a `subst`, as `obtain rfl := h` is, and `rintro (h | h)` is a split
(SPEC §6.2, §6.3). -/
def onlyIntros (t : String) : Bool :=
  match firstWord t with
  | "intro" | "intros" => true
  | "rintro" => unpackOnly t && !(splitWordsOf (outsideBrackets t)).contains "rfl"
  | _ => false
where
  splitWordsOf (t : String) : List String := (t.replace "\n" " ").splitOn " "

/-- A tactic that rewrites a hypothesis (`at h`, not only `at ⊢`). -/
def atHyp (t : String) : Bool :=
  match (t.replace "\n" " ").splitOn " at " with
  | [_] => false
  | parts =>
    let tgt := trimS parts.getLast!
    !(tgt == "⊢" || tgt.isEmpty)

/-- The outermost tactic sequences inside `stx`, each with whether it is an arm or a bullet
(`| c => …`, `· …`, `case c => …`, `next => …`) rather than a `by` block. -/
partial def innerSeqs (stx : Syntax) (arm : Bool := false) (acc : Array (Syntax × Bool) := #[]) :
    Array (Syntax × Bool) :=
  let k := stx.getKind
  if k == ``Lean.Parser.Tactic.tacticSeq1Indented || k == ``Lean.Parser.Tactic.tacticSeqBracketed then
    acc.push (stx, arm)
  else
    let arm' := if k == ``Lean.Parser.Term.byTactic then false
      else if k == ``Lean.Parser.Tactic.inductionAlt || k == ``Lean.Parser.Term.matchAlt ||
          ["·", ".", "case", "case'", "next"].contains (firstAtom stx) then true
      else arm
    stx.getArgs.foldl (fun acc c => innerSeqs c arm' acc) acc

def seqOf (sq : Syntax) : Array Syntax :=
  (if sq.getKind == ``Lean.Parser.Tactic.tacticSeqBracketed then sq[1] else sq[0]).getSepArgs

/-- The text of a tactic without its arms, bullets and `by` blocks. -/
def ownText (src : String) (it : Syntax) : String := Id.run do
  let some (a, b) := rangeOf it | return ""
  let rs := ((it.getArgs.foldl (fun acc c => innerSeqs c false acc) #[]).filterMap fun (sq, _) => rangeOf sq).qsort
    (fun p q => p.1 < q.1)
  let mut out := ""
  let mut pos := a
  for (x, y) in rs do
    if x < pos then continue
    out := out ++ slice src pos x
    pos := y
  return out ++ slice src pos b

/-- A tactic that takes the witness out of an existential (or the parts out of a pair) and does not split:
`obtain ⟨x, hx⟩ := h`, `rcases h with ⟨x, hx⟩`, `have ⟨x, hx⟩ := h`, `rintro ⟨x, hx⟩`, `choose f hf using h`. It stands below the `show`, and the steps
that need the witness are stated for every `x` with `P x` (the owner, 2026-12-27). `obtain rfl := h` is a `subst`. -/
def unpacks (src : String) (it : Syntax) : Bool :=
  let t := trimS ((ownText src it).replace "\n" " ")
  let w := firstWord t
  let rest := trimS (String.ofList (t.toList.drop w.length))
  match w with
  | "obtain" => unpackOnly t && !(rest.startsWith "rfl")
  | "rcases" => unpackOnly t && !(rest.endsWith " with rfl")
  | "rintro" => onlyIntros t && (rest.splitOn "⟨").length > 1
  | "have" => rest.startsWith "⟨"
  | "choose" | "choose!" => true
  | _ => false

/-- `obtain PAT : T := e` states a new existence `T`, which is a step of its own. -/
def obtainStates (it : Syntax) : Bool :=
  it.getKind == ``Lean.Parser.Tactic.obtain && it[2].getNumArgs > 0

/-- The tactics of `exact by …`, also with brackets around the `by`. -/
def exactBy? (it : Syntax) : Option Syntax := do
  guard (it.getKind == ``Lean.Parser.Tactic.exact)
  let mut e := it[1]
  while e.getKind == ``Lean.Parser.Term.paren do e := e[1]
  guard (e.getKind == ``Lean.Parser.Term.byTactic)
  (findNodes (fun s => s.getKind == ``Lean.Parser.Tactic.tacticSeq1Indented || s.getKind == ``Lean.Parser.Tactic.tacticSeqBracketed) e)[0]?

/-! ### What the `exact` of an arm may be

It applies one step, hypothesis or lemma to things that have names: `exact foo x hx`. A proof that is built inside, be it a `fun`, a `by` block or only
`h x hx` in `foo x (h x hx)`, is a fact without a name, and gets its own `have` (the owner, 2026-12-28; SPEC §6.3). -/

/-- The places of the terms that are proofs, in the file. -/
abbrev Proofs := Std.HashSet (Nat × Nat)

/-- Terms that build something from tactics or cases, whatever stands in them. -/
def buildsTerm (k : SyntaxNodeKind) : Bool :=
  [``Lean.Parser.Term.byTactic, ``Lean.Parser.Term.match, ``Lean.Parser.Term.let, ``Lean.Parser.Term.have, ``Lean.Parser.Term.show,
    ``Lean.Parser.Term.suffices, ``Lean.calc, ``termIfThenElse, ``termDepIfThenElse].contains k

/-- `(e)`, `(e : T)` as `e`. -/
partial def noParens (e : Syntax) : Syntax :=
  if e.getKind == ``Lean.Parser.Term.paren || e.getKind == ``Lean.Parser.Term.typeAscription then noParens e[1] else e

/-- A `by` block, or a term that Lean read as a proof. -/
def isProofIn (ps : Proofs) (e : Syntax) : Bool :=
  e.getKind == ``Lean.Parser.Term.byTactic || ((rangeOf e).map ps.contains).getD false

/-- `e.1`, `e.mp`: the parts of `e`, and the ways to use an equivalence. -/
def isPart (e : Syntax) : Bool :=
  e.getKind == ``Lean.Parser.Term.proj && (e[2].getKind == fieldIdxKind || e[2].getId == `mp || e[2].getId == `mpr)

/-- A term with a name: a name, a part `h.1` of it, a pair `⟨h, h'⟩` of such terms, or an object (not a proof) without a proof built in it. A name such
as `h.symm` or `hp.two_le` stands for a lemma applied to `h`, and is in `ps`. -/
partial def hasName (ps : Proofs) (e : Syntax) : Bool :=
  let e := noParens e
  let k := e.getKind
  if e.isIdent then !isProofIn ps e
  else if e.isAtom || e.getNumArgs == 0 then true
  else if k == ``Lean.Parser.Term.anonymousCtor then e.getArgs.all (hasName ps)
  else if k == ``Lean.Parser.Term.dotIdent || k == ``Lean.Parser.Term.hole || k == ``Lean.Parser.Term.explicit then true
  else if isPart e then hasName ps e[0]
  else !isProofIn ps e && e.getArgs.all (hasName ps)

/-- The proofs built in `e`, which stands inside the `exact` of an arm. -/
partial def builtIn (ps : Proofs) (e : Syntax) : Array Syntax :=
  let e' := noParens e
  if hasName ps e' then #[]
  else if e'.getKind != ``Lean.Parser.Term.anonymousCtor && isProofIn ps e' then #[e]
  else e'.getArgs.foldl (fun acc a => acc ++ builtIn ps a) #[]

/-- The facts that the term `e` of an arm's `exact` builds inside, or `none` if `e` is a `by` block, a `match`, … itself. The `fun`s at the start
are the arm's `intro`s. -/
partial def builtFacts? (ps : Proofs) (e : Syntax) : Option (Array Syntax) :=
  let e := noParens e
  let k := e.getKind
  if e.isIdent then some #[]
  else if k == ``Lean.Parser.Term.fun then
    if e[1].getKind == ``Lean.Parser.Term.basicFun then builtFacts? ps e[1][3] else none
  else if buildsTerm k then none
  else if k == ``Lean.Parser.Term.app then (builtFacts? ps e[0]).map (· ++ e[1].getArgs.flatMap (builtIn ps))
  else if k == ``«term_<|_» || k == ``«term_$__» then (builtFacts? ps e[0]).map (· ++ builtIn ps e[2])
  else if isPart e then builtFacts? ps e[0]
  else some (e.getArgs.flatMap (builtIn ps))

/-- The places of the proofs among the terms of `nodes` in the range `r`. A single name is one of them if it is a lemma applied to a variable or a
hypothesis (`h.symm`). -/
def proofsIn (nodes : Array (ContextInfo × Info)) (r : Nat × Nat) : IO Proofs := do
  let mut out : Proofs := {}
  for (ctx, i) in nodes do
    let .ofTermInfo ti := i | continue
    if ti.stx.isAtom then continue
    let some (a, b) := rangeOf ti.stx | continue
    if a < r.1 || r.2 < b || out.contains (a, b) then continue
    if ti.stx.isIdent && (ti.stx.getId.isAtomic || (ti.lctx.findFromUserName? ti.stx.getId.getRoot).isNone) then continue
    let isP ← try ctx.runMetaM ti.lctx (do
        let e := (← instantiateMVars ti.expr).consumeMData
        if ti.stx.isIdent && (e.isFVar || (← getEnv).isProjectionFn (e.getAppFn.constName?.getD .anonymous)) then return false
        Meta.isProof e)
      catch _ => pure false
    if isP then out := out.insert (a, b)
  return out

/-- The one `exact` that an arm is, after what opens it. -/
def armShape? (src : String) (items : Array Syntax) : Option Syntax :=
  match items.toList.dropWhile fun it => onlyIntros (ownText src it) || unpacks src it with
  | [it] => if it.getKind == ``Lean.Parser.Tactic.exact then some it else none
  | _ => none

/-- An arm or bullet that is done: after what opens it, one `exact` that builds no proof inside (or `rfl`). Everything else is a step for its goal,
and the arm becomes `exact s …` (SPEC §6.1, step 2). -/
def armDone (src : String) (ps : Proofs) (items : Array Syntax) : Bool :=
  match items.toList.dropWhile fun it => onlyIntros (ownText src it) || unpacks src it with
  | [it] =>
    let t := trimS ((((rangeOf it).map fun (a, b) => slice src a b).getD "").replace "\n" " ")
    t == "rfl" || (it.getKind == ``Lean.Parser.Tactic.exact && builtFacts? ps it[1] == some #[])
  | _ => false

/-- Why a leaf proof (the items of one tactic sequence) is not one, if it is not. `arm`: the
sequence is an arm or a bullet, which must be one `exact` (`armDone`). -/
partial def leafWhy (src : String) (fm : FileMap) (ps : Proofs) (items : Array Syntax) (arm : Bool) : Option String := Id.run do
  let text (it : Syntax) := ((rangeOf it).map fun (a, b) => slice src a b).getD ""
  let line (it : Syntax) := lineOf fm ((rangeOf it).map (·.1) |>.getD 0)
  -- `intro x; t` in an arm is one tactic, `refine fun x => …` (rule 4)
  let isIntro (it : Syntax) := onlyIntros (ownText src it)
  -- so is `obtain ⟨x, hx⟩ := h; t`, `h.elim fun x hx => …`
  let opens (it : Syntax) := isIntro it || unpacks src it
  if arm && (items.toList.dropWhile opens).length > 1 then
    return some s!"arm or bullet of several tactics (line {line items[0]!})"
  if arm && !armDone src ps items then
    if let some it := items.back? then
      if it.getKind == ``Lean.Parser.Tactic.exact && (exactBy? it).isNone then
        return some s!"arm or bullet whose `exact` builds a proof inside (line {line (((builtFacts? ps it[1]).bind (·[0]?)).getD it)})"
    return some s!"arm or bullet that is not an `exact` (line {line items[0]!})"
  -- what follows an `obtain` is about its witness: one tactic, the rest is a step for every such witness
  if let some k := items.findIdx? (unpacks src) then
    if ((items.toList.drop k).dropWhile opens).length > 1 then
      return some s!"several tactics after `{firstWord (text items[k]!)}` (line {line items[k]!})"
  for h : i in [0:items.size] do
    let it := items[i]
    let t := text it
    let w := firstWord t
    let last := i + 1 == items.size
    -- `obtain` with `|` is a split (rule 2)
    if obtainStates it then
      return some s!"`obtain` of a new existence, which is a step of its own (line {line it})"
    if contextWords.contains w && !unpacks src it then
      return some s!"nested step (line {line it})"
    if !last && (atHyp (ownText src it) || w == "specialize") then
      return some s!"hypothesis rewrite in a proof (line {line it})"
    -- the sequences inside this tactic: its arms, bullets and `by` blocks
    let inner := (it.getArgs.foldl (fun acc c => innerSeqs c (["·", ".", "case", "case'", "next"].contains (firstAtom it)) acc) #[])
    for (sq, a) in inner do
      if let some r := leafWhy src fm ps (seqOf sq) a then return some r
  return none

/-- A step at the top of a proof: `have`, `let`, `set`, `intro`, and `rintro` that only names. -/
def isTopStep (src : String) (it : Syntax) : Bool :=
  let w := firstWord (ownText src it)
  !unpacks src it &&
    (contextWords.contains w || onlyIntros (ownText src it))

/-- The new H-form check: steps, then a leaf proof of the goal. -/
def hformWhy (src : String) (fm : FileMap) (ps : Proofs) (items : Array Syntax) : Option String := Id.run do
  let text (it : Syntax) := ((rangeOf it).map fun (a, b) => slice src a b).getD ""
  let mut i := 0
  while h : i < items.size do
    let it := items[i]
    let t := text it
    let w := firstWord t
    -- `classical` at the start holds for the steps and the proof of the goal
    if w == "classical" then i := i + 1; continue
    if !isTopStep src it then break
    -- the step's proof is a leaf proof (a term's `by` blocks are)
    for (sq, a) in (it.getArgs.foldl (fun acc c => innerSeqs c false acc) #[]) do
      if let some r := leafWhy src fm ps (seqOf sq) a then return some ("in a step: " ++ r)
    i := i + 1
  if i == items.size then return some "no proof of the goal"
  -- an `obtain` with steps or the `show` after it
  let rest := items.extract i items.size
  if unpacks src rest[0]! || firstWord (text rest[0]!) == "obtain" then
    if let some it := rest.find? fun it => isTopStep src it && !["intro", "intros", "rintro"].contains (firstWord (text it)) ||
        firstWord (text it) == "show" then
      return some s!"`{firstWord (text rest[0]!)}` above {if firstWord (text it) == "show" then "the `show`" else "a step"} (line {
        lineOf fm ((rangeOf rest[0]!).map (·.1) |>.getD 0)})"
  return (leafWhy src fm ps (items.extract i items.size) false).map ("in the proof of the goal: " ++ ·)

/-- Whether the proof has steps and no `show` after them (§6.1, rule 5). `hformWhy` accepts such a proof. -/
def showMissing (src : String) (items : Array Syntax) : Bool := Id.run do
  let mut steps := false
  for it in items do
    let t := ((rangeOf it).map fun (a, b) => slice src a b).getD ""
    let w := firstWord t
    if w == "classical" then continue
    if isTopStep src it then
      steps := true
    else return steps && w != "show"
  return false

/-! ## Driver -/

def collectNodes (trees : PersistentArray InfoTree) : IO (Array (ContextInfo × Info)) := do
  let acc ← IO.mkRef #[]
  for t in trees do
    t.visitM' (preNode := fun ctx info _ => do acc.modify (·.push (ctx, info)); return true)
  acc.get

structure Stats where
  theorems : Nat := 0
  tacticTheorems : Nat := 0
  hform : Nat := 0
  steps : Std.HashMap String Nat := {}
  nested : Nat := 0
  hoist : Nat := 0
  hoistForall : Nat := 0
  liftOuter : Nat := 0
  closureTried : Nat := 0
  closedGrind : Nat := 0
  closedSimp : Nat := 0
  closedEither : Nat := 0

def run (path : System.FilePath) (module : Name) (opts : Options) (cfg : Cfg) : IO Json := do
  let t0 ← IO.monoMsNow
  let src ← IO.FS.readFile path
  let fm := FileMap.ofString src
  let opts := opts.set `Elab.async false |>.set `maxHeartbeats (400000 : Nat)
  let inputCtx := Parser.mkInputContext src path.toString
  let (header, parserState, messages) ← Parser.parseHeader inputCtx
  let (env, messages) ← processHeader header opts messages inputCtx (trustLevel := 1024)
    (mainModule := module)
  if messages.hasErrors then
    for m in messages.toList do IO.eprintln (← m.toString)
    throw (IO.userError s!"failed to import the header of {path}")
  let cmdState := { Command.mkState env messages opts with infoState := { enabled := true } }
  let mut st : Frontend.State := { commandState := cmdState, parserState, cmdPos := parserState.pos }
  let mut cands : Array Cand := #[]
  let mut stats : Stats := {}
  let mut hformRecs : Array Json := #[]
  let mut errs := 0
  let mut stmts : Array Json := #[]
  repeat
    let envBefore := st.commandState.env
    let (done, st') ← (Frontend.processCommand { inputCtx }).run st
    st := st'
    let envAfter := st.commandState.env
    let newThms := envAfter.constants.map₂.foldl (init := #[]) fun acc n ci =>
      if ci matches .thmInfo _ && !n.isInternal && !envBefore.constants.map₂.contains n then
        acc.push n else acc
    errs := errs + (st.commandState.messages.reportedPlusUnreported.toList.filter
      (·.severity == .error)).length
    if !newThms.isEmpty then
      let nodes ← collectNodes st.commandState.infoState.trees
      let cs ← collect envAfter nodes src fm newThms cands.size cfg.calls
      if (← IO.getEnv "PACLIB_CENSUS_DEBUG").isSome then
        for c in cs do IO.eprintln s!"[cand] {c.decl} {c.line} {c.kind} proof={c.proof.isSome} {c.lemmas}"
      cands := cands ++ cs
      -- H-form of each theorem with a tactic proof
      let idx := indexNodes nodes
      for thm in newThms do
        -- a fingerprint of the statement, to check that a rewrite did not change it
        if let some ci := envAfter.find? thm then
          stmts := stmts.push (Json.arr #[toString thm, s!"{ci.levelParams} {ci.type.hash} {(toString ci.type).hash}"])
        stats := { stats with theorems := stats.theorems + 1 }
        let some (_, root) := idx.roots.get? thm | continue
        stats := { stats with tacticTheorems := stats.tacticTheorems + 1 }
        let items := seqItems src root.stx
        let itemStx := mainSeq root.stx
        -- a `have` proved by a term is in H-form, with the `have`s inside its term (the owner,
        -- 2026-12-19): steps nested in a main-chain term proof are not counted as nested
        let termRegions : Array (Nat × Nat) := itemStx.filterMap fun it =>
          if isStepStx it || firstWord ((rangeOf it).map (fun (a, b) => slice src a b) |>.getD "") == "have" then
            match afterAssign? it with
            | some p => if p.getKind == ``Lean.Parser.Term.byTactic then none else rangeOf p
            | none => none
          else none
        let nestedHere := cs.any fun c => c.decl == thm && c.nestedIn.isSome &&
          !termRegions.any (fun r => r.1 ≤ c.rng.1 && c.rng.2 ≤ r.2)
        let mut ok := !nestedHere && !items.isEmpty
        let mut why := if nestedHere then "nested step" else ""
        let mut stop := false
        for i in [0:itemStx.size] do
          if stop then break
          let it := itemStx[i]!
          let k := it.getKind
          let last := i + 1 == itemStx.size
          let w := firstWord (items[i]?.getD "")
          -- a final case split whose arms are each one call (arms, `<;>`, or bullets after it)
          let rest := (List.range (itemStx.size - i - 1)).map (fun j => itemStx[i + 1 + j]!)
          let restBullets := !rest.isEmpty && rest.all (bulletOneCall src)
          if splitWords.contains w && (last || restBullets) &&
              (splitArmsOneCall src it || splitThenCall (items[i]!) || (restBullets && !((items[i]!.splitOn "<;>").length > 1))) then
            stop := true
          else if goalWords.contains w && restBullets && !((items[i]!.splitOn "<;>").length > 1) &&
              it.getArgs.all (nestedBysOk src) then
            stop := true
          else if isStepStx it || w == "have" || w == "obtain" then
            if !stepProofOk src it then ok := false; if why == "" then why := s!"step not one call (line {lineOf fm ((rangeOf it).map (·.1) |>.getD 0)})"
          else if w == "set" || w == "let" || w == "intro" || w == "rintro" || w == "intros" || w == "choose" then pure ()
          -- `show T` just before the final call (the owner's style for final lines)
          else if w == "show" && i + 2 == itemStx.size then pure ()
          else if last then
            let lastOk := if w == "show" then
                (match afterAssign? it <|> (findNodes (fun s => s.getKind == ``Lean.Parser.Term.byTactic) it)[0]? with
                 | some p => p.getKind != ``Lean.Parser.Term.byTactic || oneCallStx src (mainSeq p)
                 | none => true)
              else oneCallStx src #[it]
            if !lastOk then ok := false; if why == "" then why := "final step not one call"
          else
            ok := false; if why == "" then why := s!"non-step tactic `{w}`"
        -- the owner's definition of 2026-12-20; the one above is now the strict level
        let why2 := hformWhy src fm (← proofsIn nodes ((rangeOf root.stx).getD (0, 0))) itemStx
        if why2.isNone then stats := { stats with hform := stats.hform + 1 }
        let body := ((rangeOf root.stx).map fun (a, b) => slice src a b).getD ""
        let hasSorry : Bool := decide ((body.splitOn "sorry").length > 1)
        hformRecs := hformRecs.push (Json.mkObj [("theorem", toString thm), ("hform", why2.isNone),
          ("why", why2.getD ""), ("strict", ok), ("whyStrict", why), ("sorry", hasSorry),
          ("showMissing", showMissing src itemStx)])
    st := { st with commandState := { st.commandState with infoState := { enabled := true }, messages := {} } }
    if done then break
  -- step statistics, nesting
  let byId : Std.HashMap Nat Cand := cands.foldl (fun m c => m.insert c.id c) {}
  let mut nestedRecs : Array Json := #[]
  for c in cands do
    if c.kind == "theorem" || c.kind == "calc2" || c.kind == "calc3" || c.kind.startsWith "chain" then continue
    stats := { stats with steps := stats.steps.insert c.kind (stats.steps.getD c.kind 0 + 1) }
    if let some o := c.nestedIn then
      let some oc := byId.get? o | continue
      let outerF : Std.HashSet FVarId := oc.lctx.foldl (fun s d => s.insert d.fvarId) {}
      let mut used := (collectFVars {} c.type).fvarIds
      if let some p := c.proof then used := used ++ (collectFVars {} p).fvarIds
      let extra := (used.filter (!outerF.contains ·)).toList.eraseDups
      let cls := if extra.isEmpty then "hoist" else if extra.length ≤ 8 then "hoistForall" else "lift"
      stats := { stats with nested := stats.nested + 1,
                            hoist := stats.hoist + (if cls == "hoist" then 1 else 0),
                            hoistForall := stats.hoistForall + (if cls == "hoistForall" then 1 else 0),
                            liftOuter := stats.liftOuter + (if cls == "lift" then 1 else 0) }
      -- relative to the outermost enclosing step (the one in the main chain), for the rewriter
      let mut top := oc
      let mut guard := 0
      while top.nestedIn.isSome && guard < 50 do
        guard := guard + 1
        match top.nestedIn >>= byId.get? with
        | some t => top := t
        | none => break
      let topF : Std.HashSet FVarId := top.lctx.foldl (fun s d => s.insert d.fvarId) {}
      -- free variables used, closed under the types of the local hypotheses they mention
      let mut todo := used
      let mut closure : Array FVarId := #[]
      while !todo.isEmpty do
        let f := todo.back!
        todo := todo.pop
        if closure.contains f || topF.contains f then continue
        closure := closure.push f
        if let some d := c.lctx.find? f then todo := todo ++ (collectFVars {} d.type).fvarIds
      let ordered := c.lctx.foldl (init := #[]) fun acc d => if closure.contains d.fvarId then acc.push d else acc
      let mut extraJ : Array Json := #[]
      for d in ordered do
        extraJ := extraJ.push (Json.mkObj [("name", toString d.userName), ("type", ← ppIn c.ctx c.lctx d.type),
          ("isLet", d.isLet), ("isProp", ← (try c.ctx.runMetaM c.lctx (Meta.isProp d.type) catch _ => pure false))])
      nestedRecs := nestedRecs.push (Json.mkObj [("start", c.rng.1), ("stop", c.rng.2),
        ("outerStart", oc.rng.1), ("outerStop", oc.rng.2), ("topStart", top.rng.1), ("topStop", top.rng.2), ("topKind", top.kind),
        ("topExtra", Json.arr extraJ), ("decl", toString c.decl), ("line", c.line),
        ("kind", c.kind), ("outerLine", oc.line), ("class", cls), ("extra", extra.length)])
  -- closure test
  let mut closureRecs : Array Json := #[]
  let gcache ← IO.mkRef ({} : Std.HashMap Name Bool)
  if cfg.closure then
    for c in cands do
      if c.kind == "theorem" || c.kind == "calc2" || c.kind == "calc3" || c.kind.startsWith "chain" then continue
      let gl ← grindable gcache c.ctx c.lemmas
      let g ← closes c.ctx c.lctx c.type (withLemmas "grind" gl) cfg.heartbeats
      let s ← if g.1 then pure (false, "") else closes c.ctx c.lctx c.type (withLemmas "simp" c.lemmas) cfg.heartbeats
      stats := { stats with closureTried := stats.closureTried + 1,
                            closedGrind := stats.closedGrind + (if g.1 then 1 else 0),
                            closedSimp := stats.closedSimp + (if s.1 then 1 else 0),
                            closedEither := stats.closedEither + (if g.1 || s.1 then 1 else 0) }
      closureRecs := closureRecs.push (Json.mkObj [("decl", toString c.decl), ("line", c.line),
        ("kind", c.kind), ("lemmas", c.lemmas.size), ("grind", g.1), ("simp", s.1),
        ("grindErr", trunc g.2 120)])
  -- anti-unification
  let mut buckets : Std.HashMap String (Array Nat) := {}
  for i in [0:cands.size] do
    let some ci := cands[i]? | continue
    let k := headKey env ci.type
    buckets := buckets.insert k ((buckets.getD k #[]).push i)
  let overlap (a b : Nat × Nat) : Bool :=
    a == b || within a b || within b a || (a.1 < b.2 && b.1 < a.2)
  let mut pairs := 0
  let mut nontrivial := 0
  let mut clusters : Std.HashMap String (Array (Nat × Nat × Array (Expr × Expr))) := {}
  let mut order : Array String := #[]
  for (_, is) in buckets.toList do
    for x in [0:is.size] do
      for y in [x+1:is.size] do
        if pairs ≥ 300000 then break
        let some a := cands[is[x]!]? | continue
        let some b := cands[is[y]!]? | continue
        if a.decl == b.decl && overlap a.rng b.rng then continue
        pairs := pairs + 1
        let (g, s) := (au env a.type b.type).run {}
        if s.bad || s.holes.size > 3 || bareRelation env g then continue
        if (a.lemmas ++ b.lemmas).toList.eraseDups.length < 2 then continue
        nontrivial := nontrivial + 1
        let key := toString g
        if !clusters.contains key then order := order.push key
        clusters := clusters.insert key ((clusters.getD key #[]).push (a.id, b.id, s.holes))
  -- prove clusters, largest first
  -- most instances first, then fewest holes
  let ninst (k : String) : Nat := ((clusters.getD k #[]).foldl (fun acc (i, j, _) => acc.push i |>.push j) #[]).toList.eraseDups.length
  let nholes (k : String) : Nat := match (clusters.getD k #[])[0]? with
    | some (_, _, h) => h.size
    | none => 0
  let sorted := order.qsort fun k1 k2 => ninst k1 > ninst k2 || (ninst k1 == ninst k2 && nholes k1 < nholes k2)
  let mut clusterRecs : Array Json := #[]
  let mut provedA := 0
  let mut provedB := 0
  let mut coveredN := 0
  let mut renamingN := 0
  let mut deepN := 0
  for key in sorted.extract 0 cfg.maxProve do
    let ps := clusters.getD key #[]
    let (ia, ib, holes) := ps[0]!
    let some a := byId.get? ia | continue
    let some b := byId.get? ib | continue
    let isRen := holes.all fun (x, y) => x.isFVar && y.isFVar
    let insts := (ps.foldl (fun acc (i, j, _) => acc.push i |>.push j) #[]).toList.eraseDups
    let mut route := "none"
    let mut stmt := ""
    let mut stmtWide := ""
    let mut covered := false
    let mut reason := ""
    let mut hyps := 0
    let (la, ra) ← lift a (holes.map (·.1)) cfg.heartbeats
    let (lb, rb) ← if la.bind (·.proof) |>.isSome then pure (none, "") else lift b (holes.map (·.2)) cfg.heartbeats
    let pick := if la.bind (·.proof) |>.isSome then some (a, b, la.get!)
      else if lb.bind (·.proof) |>.isSome then some (b, a, lb.get!)
      else match la, lb with
        | some l, _ => some (a, b, l)
        | none, some l => some (b, a, l)
        | none, none => none
    match pick with
    | none => reason := s!"{ra} / {rb}"
    | some (src', other, l) =>
      stmt ← ppIn src'.ctx {} l.type
      stmtWide ← ppWide src'.ctx {} l.type
      hyps := l.hyps
      covered ← covers other l.type
      if l.proof.isSome then route := "a"
      else
        let ls := (a.lemmas ++ b.lemmas).toList.eraseDups.toArray
        let gl ← grindable gcache src'.ctx ls
        let g ← closes src'.ctx {} l.type ("(intros; " ++ withLemmas "grind" gl ++ ")") cfg.proveHeartbeats
        if g.1 then route := "b-grind"
        else
          let s ← closes src'.ctx {} l.type ("(intros; " ++ withLemmas "simp" ls ++ ")") cfg.proveHeartbeats
          if s.1 then route := "b-simp"
          else
            -- (c): an instance's own one-call proof, re-run on the generalized statement
            let calls := [a, b].filterMap fun c =>
              match c.text.splitOn ":= by " with
              | [_, t] => if (t.splitOn "\n").length == 1 then some t.trimAscii.toString else none
              | _ => none
            for t in calls do
              if route == "none" && cfg.calls then
                if (← closes src'.ctx {} l.type ("(intros; " ++ t ++ ")") cfg.proveHeartbeats).1 then
                  route := "c"
            if route == "none" then reason := (ra ++ " / " ++ trunc g.2 100)
    -- shallow: the lemma's statement is closed by one automation call with no lemma list
    let mut shallow := false
    if route != "none" && covered then
      if let some (src', _, l) := pick then
        let g ← closes src'.ctx {} l.type "(intros; grind)" cfg.proveHeartbeats
        shallow := g.1 || (← closes src'.ctx {} l.type "(intros; simp)" cfg.proveHeartbeats).1
    -- one-call proof text for the lemma (Stage B, piece 3)
    let mut call := ""
    if cfg.calls && route != "none" && covered then
      if let some (src', _, l) := pick then
        let pl := l.proof.map (lemmaConstsDeep env) |>.getD #[]
        let ls := (a.lemmas ++ b.lemmas ++ pl).toList.eraseDups.toArray
        let gl ← grindable gcache src'.ctx ls
        let search (ty : Expr) : IO String := do
          let ok (t : String) : IO Bool := do
            return (← closes src'.ctx {} ty ("(intros; " ++ t ++ ")") cfg.proveHeartbeats).1
          for (tac, base) in [("grind", gl), ("simp", ls)] do
            if ← ok (withLemmas tac base) then
              let mut keep := base
              for x in base do
                let fewer := keep.filter (· != x)
                if ← ok (withLemmas tac fewer) then keep := fewer
              return withLemmas tac keep
          return ""
        call ← search l.type
        if call == "" && route == "c" then
          for c in [a, b] do
            if call != "" then break
            match c.text.splitOn ":= by " with
            | [_, t] =>
              let t := t.trimAscii.toString
              if (t.splitOn "\n").length == 1 then
                if (← closes src'.ctx {} l.type ("(intros; " ++ t ++ ")") cfg.proveHeartbeats).1 then call := t
            | _ => pure ()
        -- drop hypotheses that mention none of the lemma's variables, when the call still proves it
        if call != "" then
          let reduced ← try
              src'.ctx.runMetaM {} do
                forallTelescope l.type fun xs body => do
                  let mut outs : Array Expr := #[]
                  for i in [0:xs.size] do
                    let x := xs[i]!
                    let d ← x.fvarId!.getDecl
                    let dependsOnVars := xs.any fun y => d.type.containsFVar y.fvarId!
                    let mut used := body.containsFVar x.fvarId!
                    for y in xs.extract (i + 1) xs.size do
                      if (← y.fvarId!.getDecl).type.containsFVar x.fvarId! then used := true
                    if (← isProp d.type) && !dependsOnVars && !used then
                      outs := outs.push (← mkForallFVars (xs.erase x) body)
                  return outs
            catch _ => pure #[]
          for r in reduced do
            let c ← search r
            if c != "" then
              call := c
              stmt ← ppIn src'.ctx {} r
              stmtWide ← ppWide src'.ctx {} r
              break
    if route != "none" && covered && !shallow then deepN := deepN + 1
    if route == "a" && covered then provedA := provedA + 1
    if route.startsWith "b" && covered then provedB := provedB + 1
    if covered then coveredN := coveredN + 1
    if isRen then renamingN := renamingN + 1
    let mut instJ : Array Json := #[]
    for i in insts do
      let some c := byId.get? i | continue
      let ty ← if cfg.calls then ppWide c.ctx c.lctx c.type else pure ""
      instJ := instJ.push (Json.mkObj [("decl", toString c.decl), ("kind", c.kind), ("line", c.line),
        ("start", c.rng.1), ("stop", c.rng.2), ("type", ty)])
    clusterRecs := clusterRecs.push (Json.mkObj [("pairs", ps.size), ("instances", Json.arr instJ),
      ("holes", holes.size), ("renaming", isRen), ("route", route), ("covered", covered),
      ("hyps", hyps), ("shallow", shallow), ("statement", stmt), ("reason", trunc reason 160), ("call", call),
      ("statementWide", stmtWide)])
  let stepsJ := Json.mkObj (stats.steps.toList.map fun (k, v) => (k, toJson v))
  return Json.mkObj [
    ("module", toString module), ("elabErrors", errs),
    ("seconds", toJson (Float.ofNat ((← IO.monoMsNow) - t0) / 1000)),
    ("theorems", stats.theorems), ("tacticTheorems", stats.tacticTheorems), ("hform", stats.hform),
    ("steps", stepsJ), ("candidates", cands.size),
    ("nested", stats.nested), ("hoist", stats.hoist), ("hoistForall", stats.hoistForall), ("liftOuter", stats.liftOuter),
    ("closureTried", stats.closureTried), ("closedGrind", stats.closedGrind), ("closedSimp", stats.closedSimp),
    ("closedEither", stats.closedEither),
    ("pairs", pairs), ("nontrivialPairs", nontrivial), ("clusters", order.size),
    ("clustersAttempted", toJson (min order.size cfg.maxProve)),
    ("provedA", provedA), ("provedB", provedB), ("covered", coveredN), ("renaming", renamingN), ("deep", deepN),
    ("clusterList", Json.arr clusterRecs), ("nestedList", Json.arr nestedRecs),
    ("closureList", Json.arr closureRecs), ("hformList", Json.arr hformRecs),
    ("statements", Json.arr stmts)]

end Paclib.Census
