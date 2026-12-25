import Paclib.Tactic.Extract

/-!
# Statement generalization (M4a, Stage B)

For a family of sibling theorems (found by `scripts/m4a/census.py`), build one general theorem
that each member follows from, prove it, and find a one-line proof of each member from it.

1. **Anti-unify the statements** (`Expr` level, n-ary). Equal subterms stay. Applications with the
   same head are compared argument by argument; implicit and instance arguments are not compared
   (the first member's are kept, and printing hides them, so elaboration infers them again, just as
   the paclib IR erases them). Applications with different constant heads but the same shape
   become a hole for the head (with its implicit arguments) and are compared on their explicit
   arguments. Anything else that differs becomes a hole; the same tuple of differing subterms is
   the same hole. A hole may depend only on the statement's leading implicit and instance binders
   (its *prefix*), and becomes an explicit universally quantified argument right after them.
2. **Hypotheses** (for holes whose values are constants, e.g. `Icc`/`Ico`): the lemmas each
   member's proof uses about its own hole constant are aligned across members by name (`mem_Icc`,
   `mem_Ico` → `mem_★`), instantiated against the member's hole value, and added to the member's
   statement as an extra premise; the statements with premises are anti-unified again, so a lemma
   becomes a hypothesis about the hole (`∀ a b x, x ∈ T₁ a b ↔ T₂ a x ∧ T₃ x b`). At most 3.
3. **Proof**, in order: the first member's own proof text with its hole constants and hypothesis
   lemmas renamed to the new arguments; then `simp_all`, `grind`, `aesop`, each with a heartbeat
   budget.
4. **Members**: the shortest of a few one-line terms (`PacGen.foo ..`, `PacGen.foo _ mem_Icc ..`,
   with explicit hole values, …) that elaborates against the member's own statement.

Everything is printed in the first member's scope (namespace and `open`s), so the text reads like
the file around it. `scripts/m4a/generalize.py` inserts the theorems into the files and compiles
them; nothing here is trusted until that compile succeeds.
-/

namespace Paclib.Generalize

open Lean Meta Elab Term

def holeName : Name := `Paclib.Generalize.hole

def mkPlaceholder (i : Nat) : Expr := mkApp (mkConst holeName) (mkRawNatLit i)

def placeholder? (e : Expr) : Option Nat :=
  if e.isAppOfArity holeName 1 then
    match e.appArg! with
    | .lit (.natVal n) => some n
    | _ => none
  else none

structure HoleInfo where
  /-- Values, one per member, abstracted over the first `k` prefix binders. -/
  vals : Array Expr
  k : Nat
  deriving Inhabited

structure AUState where
  holes : Array HoleInfo := #[]
  prefixLen : Nat := 0

structure AUCtx where
  opened : Array Expr := #[]
  nPrefix : Nat := 0
  inPrefix : Bool := true
  /-- Computing the type of a binder that may still belong to the prefix. -/
  inPrefixType : Bool := false

abbrev AUM := ReaderT AUCtx (StateRefT AUState MetaM)

def mkHole (vals : Array Expr) : AUM Expr := do
  let ctx ← read
  if ctx.inPrefixType then throwError "a hole in a type or instance parameter (class hole)"
  let pfx := ctx.opened.extract 0 ctx.nPrefix
  for v in vals do
    if v.hasLooseBVars then throwError "a hole under a binder"
  -- locally bound variables (not in the prefix) the values use, closed under their types:
  -- the hole becomes a function of them (a higher-order pattern `T x y`)
  let locals := ctx.opened.extract ctx.nPrefix ctx.opened.size
  let mut deps : Array Expr := #[]
  let mut todo := vals
  while !todo.isEmpty do
    let e := todo.back!
    todo := todo.pop
    for x in locals do
      if e.containsFVar x.fvarId! && !deps.contains x then
        deps := deps.push x
        todo := todo.push (← inferType x)
  let deps' := locals.filter deps.contains
  let vals ← vals.mapM fun v => mkLambdaFVars deps' v
  for v in vals do
    if v.hasAnyFVar (fun f => !pfx.any (·.fvarId! == f)) then
      throwError "a hole that depends on a bound variable"
  -- a hole whose values are all variables only renames them: the members state the same thing
  if vals.all (fun v => let b := v.getLambdaBody; b.isFVar || b.isBVar) then
    throwError "the members differ only by a renaming of variables (the same statement)"
  let abs := vals.map (·.abstract pfx)
  let st ← get
  -- the same hole if every value agrees up to instances (a lemma and a statement may reach the
  -- same constant through different instance paths)
  let mut same : Option Nat := none
  for i in [0:st.holes.size] do
    let h := st.holes[i]!
    if h.k != pfx.size || h.vals.size != abs.size then continue
    if h.vals == abs then same := some i; break
    let ok ← (withTransparency .instances do
      (Array.range abs.size).allM fun j =>
        let a := h.vals[j]!.instantiateRev pfx
        let b := abs[j]!.instantiateRev pfx
        if a.hasLooseBVars || b.hasLooseBVars then pure false else isDefEq a b : MetaM Bool)
    if ok then same := some i; break
  match same with
  | some i => return mkAppN (mkPlaceholder i) deps'
  | none =>
    set { st with holes := st.holes.push { vals := abs, k := pfx.size } }
    return mkAppN (mkPlaceholder st.holes.size) deps'

partial def go (es : Array Expr) : AUM Expr := do
  let e0 := es[0]!
  if es.all (· == e0) then return e0
  if (es.all (·.isForall)) || (es.all (·.isLambda)) then
    let isPi := e0.isForall
    let bi := e0.bindingInfo!
    let ctx ← read
    let maybePrefix := ctx.inPrefix && !bi.isExplicit
    -- binders inside a domain are never part of the statement's prefix
    let ty ← withReader (fun c => { c with inPrefixType := maybePrefix, inPrefix := false })
      (go (es.map (·.bindingDomain!)))
    -- the local is typed by the first member's domain (well typed); the generalized domain `ty`
    -- (which may contain placeholders) is put back into the binder afterwards
    let dom0 := e0.bindingDomain!
    let res : Expr ← withLocalDecl e0.bindingName! bi dom0 fun x => do
      let isPrefix := maybePrefix && (bi.isInstImplicit || !(← isProp dom0))
      if isPrefix then modify fun s => { s with prefixLen := max s.prefixLen (ctx.nPrefix + 1) }
      withReader (fun c => { c with opened := c.opened.push x, inPrefix := isPrefix,
                                     nPrefix := if isPrefix then c.nPrefix + 1 else c.nPrefix }) do
        let b ← go (es.map (·.bindingBody!.instantiate1 x))
        let r : Expr ← if isPi then mkForallFVars #[x] b else mkLambdaFVars #[x] b
        return if isPi then r.updateForall! bi ty r.bindingBody! else r.updateLambda! bi ty r.bindingBody!
    return res
  if es.all (·.isApp) then
    let fns := es.map (·.getAppFn)
    let argss := es.map (·.getAppArgs)
    let n := argss[0]!.size
    if argss.all (·.size == n) then
      let explicitAt (fn : Expr) : MetaM (Array Bool) := do
        let info ← getFunInfoNArgs fn n
        return (Array.range n).map fun i => (info.paramInfo[i]?.map (·.binderInfo.isExplicit)).getD true
      if fns.all (· == fns[0]!) then
        if let some ex ← (try some <$> explicitAt fns[0]! catch _ => pure none) then
          let mut args := #[]
          for i in [0:n] do
            let col := argss.map (·[i]!)
            args := args.push (← if ex[i]! then go col else pure col[0]!)
          return mkAppN fns[0]! args
      else if fns.all (·.isConst) then
        let exs ← fns.mapM fun f => (try some <$> explicitAt f catch _ => pure none)
        if exs.all (·.isSome) then
          let exs := exs.map (·.get!)
          let k := exs[0]!.toList.takeWhile (!·) |>.length
          if exs.all (fun ex => ex == exs[0]!) && k < n then
            let h ← mkHole (es.map fun e => mkAppN e.getAppFn (e.getAppArgs.extract 0 k))
            let mut args := #[]
            for i in [k:n] do
              let col := argss.map (·[i]!)
              args := args.push (← if exs[0]![i]! then go col else pure col[0]!)
            return mkAppN h args
  mkHole es

/-- Anti-unify closed types. Returns the generalization (closed, with placeholders), the holes
and the length of the prefix. -/
def antiUnify (types : Array Expr) : MetaM (Expr × Array HoleInfo × Nat) := do
  let (g, st) ← ((go types).run {}).run {}
  return (g, st.holes, st.prefixLen)

/-- Rename the universe parameters of each type to `u_1 … u_k`, in order. -/
def normalizeLevels (ci : ConstantInfo) : Expr :=
  let ps := ci.levelParams
  ci.type.instantiateLevelParams ps ((List.range ps.length).map fun i => Level.param (Name.mkSimple s!"u_{i+1}"))

/-- Leading binders that are not explicit and not propositions: the prefix of a statement. -/
def prefixLen (t : Expr) : MetaM Nat :=
  forallTelescope t fun xs _ => do
    let mut n := 0
    for x in xs do
      let d ← x.fvarId!.getDecl
      if d.binderInfo.isExplicit || (!d.binderInfo.isInstImplicit && (← isProp d.type)) then break
      n := n + 1
    return n

def subscript (n : Nat) : String :=
  String.ofList ((toString n).toList.map fun c => Char.ofNat (c.toNat - '0'.toNat + 0x2080))

structure Built where
  /-- The general statement, closed. -/
  stmt : Expr
  levelParams : List Name
  holes : Array HoleInfo
  nPrefix : Nat
  nHyps : Nat
  /-- The hole values of each member, instantiated in that member's statement. -/
  holeNames : Array Name

/-- Replace the placeholders of `g` by hole binders placed after the prefix. -/
def build (g : Expr) (holes : Array HoleInfo) (nPrefix nHyps : Nat) : MetaM Built := do
  let holeNames := (Array.range holes.size).map fun i => Name.mkSimple s!"T{subscript (i+1)}"
  let stmt ← forallBoundedTelescope g nPrefix fun pfx rest => do
    if pfx.size != nPrefix then throwError "prefix mismatch"
    let tys ← holes.mapM fun h => do
      let v := h.vals[0]!.instantiateRev (pfx.extract 0 h.k)
      let ty ← inferType v
      for w in h.vals do
        let w := w.instantiateRev (pfx.extract 0 h.k)
        unless ← isDefEq (← inferType w) ty do throwError "the members' hole values have different types"
      instantiateMVars ty
    let rec withHoles (i : Nat) (acc : Array Expr) : MetaM Expr := do
      if h : i < holes.size then
        withLocalDeclD holeNames[i]! tys[i]! fun x => withHoles (i + 1) (acc.push x)
      else
        let rest' := rest.replace fun e => (placeholder? e).map (acc[·]!)
        if rest'.find? (fun e => e.isConstOf holeName) |>.isSome then throwError "placeholder left"
        mkForallFVars (pfx ++ acc) rest'
    withHoles 0 #[]
  let stmt ← instantiateMVars stmt
  check stmt
  let lps := (collectLevelParams {} stmt).params.toList
  return { stmt, levelParams := lps, holes, nPrefix, nHyps, holeNames }

/-- Find a subterm of `e` (an application of constant `c`, with only bound-variable-free
implicit arguments in its first `k` arguments) and unify its first `k` arguments with `v`. -/
def unifyHead (e : Expr) (v : Expr) : MetaM Bool := do
  let c := v.getAppFn
  let k := v.getAppNumArgs
  let mut found : Array Expr := #[]
  let rec collect (t : Expr) (acc : Array Expr) : Array Expr :=
    let acc := if t.getAppFn.isConst && c.isConst && t.getAppFn.constName! == c.constName! &&
        t.getAppNumArgs ≥ k then
        let p := mkAppN t.getAppFn (t.getAppArgs.extract 0 k)
        if p.hasLooseBVars then acc else acc.push p
      else acc
    match t with
    | .app f a => collect a (collect f acc)
    | .forallE _ d b _ | .lam _ d b _ => collect b (collect d acc)
    | .mdata _ b => collect b acc
    | .letE _ t v b _ => collect b (collect v (collect t acc))
    | _ => acc
  found := collect e #[]
  for p in found do
    if ← isDefEq p v then return true
  return false

/-- Reorder the leading ∀-binders of a hypothesis by first use: data binders (whose types do not
mention the other binders) first, in the order they first occur, then the propositions in their
original order. `∀ {a b}, (Ioc b a).Nonempty ↔ b < a` becomes `∀ {b a}, (Ioc b a).Nonempty ↔ b < a`,
which anti-unifies with `∀ {a b}, (Ico a b).Nonempty ↔ a < b`. -/
def canonicalBinders (t : Expr) : MetaM Expr :=
  forallTelescope t fun xs body => do
    let mut data : Array Expr := #[]
    let mut props : Array Expr := #[]
    for x in xs do
      let ty ← inferType x
      if (← isProp ty) || ty.hasAnyFVar (fun f => xs.any (·.fvarId! == f)) then props := props.push x
      else data := data.push x
    -- first occurrence order over the props' types and the body
    let mut order : Array FVarId := #[]
    let scan := (← props.mapM fun p => inferType p).push body
    for e in scan do
      for f in (collectFVars {} e).fvarIds do
        if data.any (·.fvarId! == f) && !order.contains f then order := order.push f
    let sorted := order.filterMap (fun f => data.find? (·.fvarId! == f)) ++
      data.filter (fun x => !order.contains x.fvarId!)
    mkForallFVars (sorted ++ props) body

/-- Instantiate lemma `l`'s type for member statement context: its leading type and instance
binders become metavariables, solved by unifying an occurrence of the hole head with `v`. -/
def instantiateLemma (l : Name) (vs : Array Expr) : MetaM (Option Expr) := do
  let some ci := (← getEnv).find? l | return none
  let ty ← instantiateForall (← inferType (← mkConstWithFreshMVarLevels l)) #[] <|> pure ci.type
  -- count leading binders that are types or instances
  let k ← forallTelescope ty fun xs _ => do
    let mut n := 0
    for x in xs do
      let d ← x.fvarId!.getDecl
      if d.binderInfo.isExplicit then break
      if (← whnfD d.type).isSort || (← isClass? d.type).isSome then n := n + 1 else break
    return n
  let (ms, _, body) ← forallMetaBoundedTelescope ty k
  let mut ok := false
  for v in vs do
    if ← unifyHead body v then ok := true
  unless ok do return none
  for m in ms do
    let m := m.mvarId!
    if ← m.isAssigned then continue
    let mty ← instantiateMVars (← m.getType)
    if (← isClass? mty).isSome then
      match ← synthInstance? mty with
      | some i => m.assign i
      | none => return none
    else return none
  let r ← instantiateMVars body
  if r.hasMVar then return none
  return some (← canonicalBinders r)

/-! ## Driver -/

structure Member where
  name : Name
  module : Name
  ns : Name
  opens : List OpenDecl
  proof : String
  /-- Tokens of the proof: (start, stop, text, const?) with offsets relative to `proof`. -/
  toks : Array (Nat × Nat × String × Option Name)
  srcSize : Nat
  /-- Constants the proof uses: resolved identifiers of its tokens, and the lemmas its `simp`
  calls used (imported theorems carry no proof term to read them from). -/
  used : Array Name := #[]
  /-- Names of the locals in scope at the proof body (binders before the colon), `""` if
  inaccessible; `none` if unknown. -/
  scopeLocals : Option (Array String) := none
  deriving Inhabited

structure Family where
  id : Nat
  genName : Name
  members : Array Member

def scopeOf (j : Json) : Name × List OpenDecl :=
  let (ns, opens) := scopeOfJson j
  (if ns == `«[anonymous]» then .anonymous else ns, opens)

def Member.ofJson (j : Json) : Except String Member := do
  let (ns, opens) := scopeOf (← j.getObjVal? "scope")
  let toks ← (← j.getObjValAs? (Array Json) "toks").mapM fun t => do
    let a ← t.getArrVal? 0 >>= (·.getNat?)
    let b ← t.getArrVal? 1 >>= (·.getNat?)
    let s ← t.getArrVal? 2 >>= (·.getStr?)
    let c := (t.getArrVal? 3 >>= (·.getStr?)).toOption.map (·.toName)
    return (a, b, s, c)
  return { name := (← j.getObjValAs? String "name").toName, module := (← j.getObjValAs? String "module").toName,
           ns, opens, proof := ← j.getObjValAs? String "proof", toks,
           srcSize := ← j.getObjValAs? Nat "srcSize",
           used := ((j.getObjValAs? (Array String) "used").toOption.getD #[]).map (·.toName),
           scopeLocals := (j.getObjValAs? (Array String) "scopeLocals").toOption }

def Family.ofJson (j : Json) : Except String Family := do
  return { id := ← j.getObjValAs? Nat "id", genName := (← j.getObjValAs? String "genName").toName,
           members := ← (← j.getObjValAs? (Array Json) "members").mapM Member.ofJson }

def sourceSize (s : String) : Nat :=
  -- whitespace runs collapsed (comments are not produced by the printer)
  let parts := ((s.split Char.isWhitespace).toList.map (·.toString)).filter (!·.isEmpty)
  parts.foldl (· + ·.length) 0 + (parts.length - 1)

/-- Run in a namespace with `open`s (scoped notation activated). -/
def inScope {α : Type} (ns : Name) (opens : List OpenDecl) (x : TermElabM α) : TermElabM α := do
  let x' : CoreM α := do
    for o in opens do
      if let .simple n _ := o then activateScoped n
    (x.run' {} {}).run' {} {}
  let ctx ← readThe Core.Context
  withTheReader Core.Context (fun c => { c with currNamespace := ns, openDecls := opens }) do
    let _ := ctx
    x'

def parseTerm (s : String) : TermElabM Syntax := do
  match Parser.runParserCategory (← getEnv) `term s with
  | .ok stx => return stx
  | .error e => throwError "parse error: {e}"

def withNames {α : Type} (xs : Array Expr) (names : Array Name) (k : MetaM α) : MetaM α := do
  let mut lctx ← getLCtx
  for j in [0:xs.size] do
    if let some n := names[j]? then lctx := lctx.setUserName xs[j]!.fvarId! n
  withLCtx lctx (← getLocalInstances) k

/-- Elaborate `text` as a proof of `goal` with only its first `n` binders in scope, named `names`
(as in the source: the binders before the colon). -/
def elabMember (goal : Expr) (n : Nat) (names : Array Name) (text : String) (heartbeats : Nat) :
    TermElabM Unit := do
  let stx ← parseTerm text
  withTheReader Core.Context (fun c => { c with maxHeartbeats := heartbeats * 1000 }) do
    forallBoundedTelescope goal n fun xs body => do
      let mut lctx ← getLCtx
      for j in [0:xs.size] do
        if let some nm := names[j]? then lctx := lctx.setUserName xs[j]!.fvarId! nm
      withLCtx lctx (← getLocalInstances) do
        let msgs ← Core.getMessageLog
        Core.resetMessageLog
        try
          let e ← withoutErrToSorry do
            let e ← elabTermEnsuringType stx body
            synthesizeSyntheticMVarsNoPostponing
            instantiateMVars e
          let log ← Core.getMessageLog
          if log.hasErrors then
            throwError (String.intercalate "\n" (← log.toList.filter (·.severity == .error) |>.mapM (·.toString)))
          if e.hasSorry || e.hasMVar then throwError "sorry or metavariables in the proof"
        finally
          Core.setMessageLog msgs

/-- Elaborate `text` as a proof of `goal` (whose leading binders are introduced with their names).
Returns the closed proof. -/
def elabProof (goal : Expr) (text : String) (heartbeats : Nat) (nScope : Option Nat := none) :
    TermElabM Expr := do
  let stx ← parseTerm text
  withTheReader Core.Context (fun c => { c with maxHeartbeats := heartbeats * 1000 }) do
    forallBoundedTelescope goal nScope fun xs body => do
      let msgs ← Core.getMessageLog
      Core.resetMessageLog
      try
        let e ← withoutErrToSorry do
          let e ← elabTermEnsuringType stx body
          synthesizeSyntheticMVarsNoPostponing
          instantiateMVars e
        let log ← Core.getMessageLog
        if log.hasErrors then
          throwError (String.intercalate "\n" (← log.toList.filter (·.severity == .error) |>.mapM (·.toString)))
        if e.hasSorry || e.hasMVar then throwError "sorry or metavariables in the proof"
        mkLambdaFVars xs e
      finally
        Core.setMessageLog msgs

/-- Print the general theorem as a declaration in the current scope. -/
def declText (genName : Name) (b : Built) (proof : String) (nScope : Option Nat) : MetaM String := do
  forallBoundedTelescope b.stmt nScope fun xs body => do
    let mut s := s!"theorem _root_.{genName}"
    for x in xs do
      let d ← x.fvarId!.getDecl
      let ty ← ppExpr d.type
      let tyS := toString ty
      let n := d.userName.eraseMacroScopes
      s := s ++ match d.binderInfo with
        | .instImplicit => s!" [{tyS}]"
        | .implicit => s!" \{{n} : {tyS}}"
        | .strictImplicit => s!" ⦃{n} : {tyS}⦄"
        | .default => s!" ({n} : {tyS})"
    s := s ++ s!" :\n    {← ppExpr body} :=\n  {proof}"
    -- universes are written as `Type*`/`Sort*`, as Mathlib does
    return (List.range 9).foldl (fun acc i =>
      ((acc.replace s!"Type u_{i+1}" "Type*").replace s!"Sort u_{i+1}" "Sort*")) s

structure Result where
  id : Nat
  ok : Bool
  reason : String := ""
  stage : String := ""
  hypNote : String := ""
  holes : Array (Array String) := #[]
  hyps : Array (Array String) := #[]
  decl : String := ""
  proofMethod : String := ""
  sameFileDeps : Array String := #[]
  usedModules : Array String := #[]
  members : Array (Name × Bool × String × String) := #[]
  /-- 0 for the whole family; k ≥ 1 for the k-th subfamily after regrouping. -/
  sub : Nat := 0
  genName : String := ""

def Result.toJson (r : Result) : Json :=
  Json.mkObj [("id", r.id), ("sub", r.sub), ("genName", r.genName), ("ok", r.ok), ("reason", r.reason), ("stage", r.stage), ("hypNote", r.hypNote),
    ("holes", Lean.toJson r.holes), ("hyps", Lean.toJson r.hyps), ("decl", r.decl),
    ("proofMethod", r.proofMethod), ("sameFileDeps", Lean.toJson r.sameFileDeps),
    ("usedModules", Lean.toJson r.usedModules),
    ("members", Json.arr (r.members.map fun (n, ok, p, err) =>
      Json.mkObj [("name", toString n), ("ok", ok), ("proof", p), ("error", err)]))]

/-- Name templates for lemma alignment: `n` with the short name of `c` replaced by `★`. -/
def template (n c : Name) : Option String :=
  let short := match c with | .str _ x => x | _ => ""
  let s := toString n
  if short.length < 2 || !(s.splitOn short).length > 1 then
    let low := short.decapitalize
    if low != short && (s.splitOn low).length > 1 then some (s.replace low "☆") else none
  else some (s.replace short "★")

def generalize (fam : Family) (heartbeats : Nat) : TermElabM Result := do
  let env ← getEnv
  let ms := fam.members
  let m0 := ms[0]!
  let mut res : Result := { id := fam.id, ok := false, genName := toString fam.genName }
  let cis ← ms.mapM fun m => do
    let some ci := env.find? m.name | throwError "unknown member {m.name}"
    pure ci
  let types := cis.map normalizeLevels
  -- pass 1: statements only
  let (g1, holes1, np1) ← try antiUnify types
    catch ex => return { res with reason := ← ex.toMessageData.toString, stage := "anti-unify" }
  if holes1.isEmpty then
    return { res with reason := "no hole: the members state the same thing", stage := "same statement" }
  res := { res with holes := ← holes1.mapM fun h => h.vals.mapM fun v => return toString (← ppExpr v) }
  -- pass 2: hypotheses for constant-headed holes, aligned by lemma name
  let mut lemmaRows : Array (String × Array Name) := #[]
  for h in holes1 do
    let heads := h.vals.map (·.getAppFn)
    unless heads.all (·.isConst) do continue
    -- lemmas used by each member's proof that mention its own head constant
    let mut perMember : Array (Std.HashMap String Name) := #[]
    for i in [0:ms.size] do
      let c := heads[i]!.constName!
      let used := ms[i]!.used
      let mut tbl : Std.HashMap String Name := {}
      for l in used do
        if ms.any (·.name == l) then continue
        let some (.thmInfo li) := env.find? l | continue
        unless li.type.getUsedConstants.contains c do continue
        if let some t := template l c then
          unless tbl.contains t do tbl := tbl.insert t l
      perMember := perMember.push tbl
    -- the other members' counterparts: used by their proofs, or else looked up by name
    -- (member 0's lemma with the hole constant's short name replaced by the member's)
    let shortOf (i : Nat) : String := match heads[i]!.constName! with | .str _ x => x | _ => ""
    -- member 0's lemmas in the order its proof uses them
    let order := ms[0]!.used.filterMap fun l => perMember[0]!.toList.find? (·.2 == l) |>.map (·.1)
    for t in order do
      if lemmaRows.any (·.1 == t) then continue
      let mut row : Array Name := #[]
      for i in [0:ms.size] do
        if let some l := perMember[i]![t]? then row := row.push l
        else
          let cand := ((t.replace "★" (shortOf i)).replace "☆" (shortOf i).decapitalize).toName
          if let some (.thmInfo _) := env.find? cand then row := row.push cand
      if row.size == ms.size then lemmaRows := lemmaRows.push (t, row)
  lemmaRows := lemmaRows.extract 0 3
  if lemmaRows.isEmpty then res := { res with hypNote := "no lemma aligned across all members" }
  -- the members' statements with a subset of the instantiated lemmas as premises after the
  -- prefix; subsets are tried in order (all, then each one, then pairs, then none)
  let withRows (rows : Array (String × Array Name)) : TermElabM (Expr × Array HoleInfo × Nat) := do
    if rows.isEmpty then return (g1, holes1, np1)
    let mut withHyps : Array Expr := #[]
    for i in [0:ms.size] do
      let t := types[i]!
      let np ← prefixLen t
      let e ← forallBoundedTelescope t np fun pfx rest => do
        let vs := holes1.filterMap fun h =>
          if h.k ≤ pfx.size then some (h.vals[i]!.instantiateRev (pfx.extract 0 h.k)) else none
        let mut hs : Array Expr := #[]
        for (_, ls) in rows do
          match ← instantiateLemma ls[i]! vs with
          | some ht => hs := hs.push ht
          | none => throwError "lemma {ls[i]!} does not fit member {ms[i]!.name}"
        let rec withHs (j : Nat) (acc : Array Expr) : MetaM Expr := do
          if h : j < hs.size then
            withLocalDeclD (Name.mkSimple s!"H{subscript (j+1)}") hs[j] fun x => withHs (j + 1) (acc.push x)
          else mkForallFVars (pfx ++ acc) rest
        withHs 0 #[]
      withHyps := withHyps.push e
    if (← IO.getEnv "PACLIB_DEBUG").isSome then
      for e in withHyps do IO.eprintln s!"member with hypotheses: {← ppExpr e}"
    antiUnify withHyps
  let n := lemmaRows.size
  let idx := (List.range n).toArray
  let subsets : List (Array Nat) :=
    (if n > 0 then [idx] else []) ++ (if n > 1 then idx.toList.map (#[·]) else []) ++
    (if n > 2 then [#[0, 1], #[0, 2], #[1, 2]] else []) ++ [#[]]
  let tactics := ["by simp_all", "by grind", "by aesop"]
  let mut found : Option (Built × Array (String × Array Name) × String × String × Expr) := none
  let mut errs : Array String := #[]
  for sub in subsets do
    let rows := sub.map (lemmaRows[·]!)
    let b ← try
        let (g, hs, np) ← withRows rows
        if (← IO.getEnv "PACLIB_DEBUG").isSome then
          IO.eprintln s!"rows {rows.map (·.1)}: prefix {np}, holes {← hs.mapM fun h => h.vals.mapM fun v => return toString (← ppExpr v)} (k = {hs.map (·.k)})\n  {g}"
        build g hs np rows.size
      catch ex =>
        errs := errs.push s!"statement with {rows.size} hypotheses: {((← ex.toMessageData.toString).take 200).toString}"
        continue
    -- proofs: the first member's text with holes and lemmas renamed, then automation
    let renamed : String := Id.run do
      let mut map : Array (Name × String) := #[]
      for i in [0:b.holes.size] do
        let v := b.holes[i]!.vals[0]!
        if v.getAppFn.isConst then map := map.push (v.getAppFn.constName!, toString b.holeNames[i]!)
      for j in [0:rows.size] do
        map := map.push (rows[j]!.2[0]!, s!"H{subscript (j+1)}")
      let mut out := ""
      let mut pos := 0
      let p := m0.proof
      for (a, e, _, c?) in m0.toks do
        if let some c := c? then
          if let some (_, r) := map.find? (·.1 == c) then
            -- `Set.mem_Ioo.mpr` resolves to `Set.mem_Ioo`: keep the trailing `.mpr`
            let txt := String.Pos.Raw.extract p ⟨a⟩ ⟨e⟩
            let parts := txt.splitOn "."
            let cc := (toString c).splitOn "."
            let mut k := parts.length
            while k > 0 && parts.take k != cc.drop (cc.length - k) do k := k - 1
            let fields := if k == 0 then "" else String.join ((parts.drop k).map ("." ++ ·))
            out := out ++ (String.Pos.Raw.extract p ⟨pos⟩ ⟨a⟩) ++ r ++ fields
            pos := e
      out := out ++ String.Pos.Raw.extract p ⟨pos⟩ p.rawEndPos
      return out
    -- binders before the colon: the prefix, holes, hypotheses and member 0's in-scope binders
    let np0 ← prefixLen types[0]!
    let nScope : Option Nat := m0.scopeLocals.map fun ls =>
      b.nPrefix + b.holes.size + b.nHyps + (ls.size - np0)
    let cands := [("member proof", renamed)] ++ tactics.map fun t => ((t.drop 3).toString, t)
    for (meth, txt) in cands do
      try
        let v ← inScope m0.ns m0.opens (elabProof b.stmt txt heartbeats nScope)
        -- a proof must not use the members (it is inserted before them)
        if v.getUsedConstants.any fun c => ms.any (·.name == c) then throwError "uses a member"
        found := some (b, rows, meth, txt, v)
        break
      catch ex =>
        errs := errs.push s!"[{rows.size} hyps] {meth}: {((← ex.toMessageData.toString).take 200).toString}"
    if found.isSome then break
  let some (b, rowsUsed, meth, ptxt, pv) := found
    | return { res with reason := "no proof: " ++ String.intercalate " | " errs.toList, stage := "proof" }
  res := { res with hyps := rowsUsed.map fun (t, ls) => #[t] ++ ls.map toString,
                    holes := ← b.holes.mapM fun h => h.vals.mapM fun v => return toString (← ppExpr v) }
  -- add the general theorem
  let decl := Declaration.thmDecl { name := fam.genName, levelParams := b.levelParams, type := b.stmt, value := pv }
  try addDecl decl catch ex =>
    return { res with reason := s!"kernel: {← ex.toMessageData.toString}", stage := "kernel" }
  let np0 ← prefixLen types[0]!
  let nScope : Option Nat := m0.scopeLocals.map fun ls =>
    b.nPrefix + b.holes.size + b.nHyps + (ls.size - np0)
  let text ← inScope m0.ns m0.opens (declText fam.genName b ptxt nScope)
  let fmod := env.getModuleIdx? m0.module
  let deps := pv.getUsedConstants.filter fun c => (env.getModuleIdxFor? c) == fmod && fmod.isSome
  let mods := (pv.getUsedConstants ++ b.stmt.getUsedConstants).filterMap fun c =>
    (env.getModuleIdxFor? c).bind fun i => env.header.moduleNames[i.toNat]?
  res := { res with ok := true, decl := text, proofMethod := meth,
                    sameFileDeps := deps.map toString,
                    usedModules := (mods.toList.eraseDups.toArray.map toString) }
  -- members: `[fun x y =>] gen holeValues lemmas args`, where `args` are the member's explicit
  -- binders after its prefix: by name if in scope (before the colon), `‹_›` if inaccessible,
  -- introduced by `fun` if after the colon
  let gen := toString fam.genName
  for i in [0:ms.size] do
    let m := ms[i]!
    let goal := cis[i]!.type
    let r ← inScope m.ns m.opens <| forallTelescope goal fun xs _ => do
      let n := match m.scopeLocals with
        | some ls => if ls.size ≤ xs.size then ls.size else xs.size
        | none => xs.size
      let mut names : Array Name := #[]
      for j in [0:xs.size] do
        let d ← xs[j]!.fvarId!.getDecl
        if j < n then
          let fresh ← mkFreshUserName `x
          match m.scopeLocals.bind (·[j]?) with
          | some "" => names := names.push fresh
          | some l => names := names.push l.toName
          | none => names := names.push (if d.userName.hasMacroScopes then fresh else d.userName)
        else
          let u := d.userName
          names := names.push (if u.hasMacroScopes || u.isAnonymous then Name.mkSimple s!"x{subscript j}" else u)
      withNames xs names do
        let np ← prefixLen goal
        let mut funs : Array String := #[]
        let mut args : Array String := #[]
        for j in [np:xs.size] do
          let d ← xs[j]!.fvarId!.getDecl
          unless d.binderInfo.isExplicit do continue
          let nm := names[j]!
          if j ≥ n then funs := funs.push (toString nm)
          args := args.push (if nm.hasMacroScopes then "‹_›" else toString nm)
        let holeTxt ← b.holes.mapM fun h => do
          if h.k > n then return "_"
          let v ← instantiateMVars (h.vals[i]!.instantiateRev (xs.extract 0 h.k))
          return s!"({← ppExpr v})"
        let lemTxt ← rowsUsed.mapM fun (_, ls) => return toString (← unresolveNameGlobal ls[i]!)
        let pre := if funs.isEmpty then "" else s!"fun {String.intercalate " " funs.toList} => "
        let mk (hs : Array String) := pre ++ String.intercalate " " ([gen] ++ (hs ++ lemTxt ++ args).toList)
        return (n, names.extract 0 n, [mk (b.holes.map fun _ => "_"), mk holeTxt])
    let (n, names, forms) := r
    let mut done := false
    let mut lastErr := ""
    for f in forms do
      -- drop redundant parentheses around a constant: `(Set.Ioo)` → `Set.Ioo`
      let f := (f.splitOn " ").map (fun w =>
        if w.startsWith "(" && w.endsWith ")" && !(w.drop 1 |>.dropEnd 1 |>.toString).any (fun c => c == '(' || c == ')' || c == ' ') then (w.drop 1 |>.dropEnd 1).toString else w)
        |> String.intercalate " "
      try
        let _ ← inScope m.ns m.opens (elabMember goal n names f heartbeats)
        res := { res with members := res.members.push (m.name, true, f, "") }
        done := true
        break
      catch ex => lastErr := s!"{f}: {((← ex.toMessageData.toString).take 300).toString}"
    unless done do res := { res with members := res.members.push (m.name, false, "", lastErr) }
  return res

/-- Do the members' statements generalize (anti-unification with at most 3 holes, and the
general statement type-checks)? Cheap: no proofs. -/
def statementOk (ms : Array Member) : TermElabM Bool := do
  let env ← getEnv
  let some cis := ms.mapM (env.find? ·.name) | return false
  try
    let (g, holes, np) ← antiUnify (cis.map normalizeLevels)
    if holes.isEmpty || holes.size > 3 then return false
    let _ ← build g holes np 0
    return true
  catch _ => return false

/-- Generalize a family; if its statements do not generalize as a whole (a class hole, hole values
of different types, a hole over a bound variable), regroup the members greedily into subfamilies
whose statements do, and generalize each subfamily of 2 or more. -/
def generalizeAll (fam : Family) (heartbeats : Nat) : TermElabM (Array Result) := do
  if fam.members.size < 2 || (← statementOk fam.members) then
    return #[← generalize fam heartbeats]
  let whole ← generalize fam heartbeats
  let mut out : Array Result := #[{ whole with reason := s!"regrouped: {whole.reason}" }]
  let mut rest := fam.members
  let mut k := 0
  while rest.size ≥ 2 do
    let mut g := #[rest[0]!]
    for m in rest.extract 1 rest.size do
      if ← statementOk (g.push m) then g := g.push m
    rest := rest.filter fun m => !g.any (·.name == m.name)
    if g.size ≥ 2 then
      k := k + 1
      let r ← generalize { fam with members := g, genName := fam.genName.appendAfter s!"_{k}" } heartbeats
      out := out.push { r with sub := k }
  return out

end Paclib.Generalize
