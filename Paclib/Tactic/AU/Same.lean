import Paclib.Tactic.AU.Driver
import Paclib.Tactic.Naming.Rank

/-!
# A3: statements that are the same up to renaming variables

The owner's scope for the antiunifier (2026-12-24): find statements that are equal up to
relabelling variables, and factor each such group out into one lemma, with the shortest proof.
No constant becomes a variable (that is generalization, left for later), and there is no filter
on how deep or how long the lemma is.

The statements compared are

* each theorem's statement, and
* each H-form step `have s : T := p` (a main-chain step), lifted to the closed statement
  `∀ Γ, T`, where `Γ` is the variables and hypotheses that `T` and `p` use, in the order of the
  local context (`ProofAU.closureFVars`). Earlier steps are hypotheses, so a step that uses one
  takes it as a premise.

Each statement is first put in a canonical form (`canonical`): hypotheses with the same type are
merged into one, and the hypotheses (the binders whose type is a proposition) come after the
variables, sorted by their type. So the order in which hypotheses happen to sit in the context
does not count, and neither does a hypothesis the proof happened to have twice. The variables
keep their context order. Two statements are the same when their canonical forms are
alpha-equivalent (`Expr` equality, which ignores binder names), after metadata is removed.
A lifted step that only restates one of its hypotheses (`∀ Γ, h → h`) is left out: it is an
alias, not a fact.

The output lists the groups of two or more, with, for each member, what the rewriter needs: the
declaration, the step, the arguments of a call (the names of `Γ` in the member's own context) and
the names to introduce when the member's proof becomes the lemma's.

**Names** (A4). Each group carries the naming tool's suggestions (`Paclib.Naming`), best first, each
marked when a constant of that name already exists (`taken`) and when that constant states the
same thing (`same`, the lemma is already in the library). The rewriter takes the first free one.

**Across files** (A4). With `--all`, the output also lists the statements that occur once in the
file, so that `scripts/au/a4/cross.py` can match statements between files. Each group has a `key`
that is the same in every process for the same statement up to renaming (binder names and
universe names are erased). For placing a lemma, each group lists the modules its statement's
constants come from, each step member the modules its proof's constants come from, and the file
lists where each of its own declarations ends.
-/

namespace Paclib.AU

open Lean Meta Elab ProofAU

partial def stripMData (e : Expr) : Expr :=
  e.replace fun x => match x with
    | .mdata _ b => some (stripMData b)
    | _ => none

/-- A name a tactic or a term can refer to. -/
def accessibleName (n : Name) : Bool :=
  !n.hasMacroScopes && !n.isInternal && !n.isAnonymous && !(n.toString.contains '✝')

structure SameMember where
  u : AUnit
  /-- the binders of the canonical statement, in its order: the step's closure, or the
  theorem's own binders -/
  order : Array Expr
  /-- for each of the member's own binders (the closure in context order, or the theorem's
  binders in order), its position in `order` -/
  perm : Array Nat
  /-- hypotheses merged into another of the same type: (name, the name it was merged into) -/
  merged : Array (Name × Name)
  /-- a theorem: how many of its binders are in scope in its proof (the rest come after the
  colon) -/
  nsig : Nat := 0
  stmt : Expr
deriving Inhabited

/-- The canonical form of `∀ fvs, t` (see the module doc). Returns the binders in order, each
binder's position in it, the merged hypotheses, and the statement. Falls back to the order of
`fvs` when moving a hypothesis would put it after something that depends on it. -/
def canonical (fvs : Array Expr) (t : Expr) :
    MetaM (Array Expr × Array Nat × Array (Name × Name) × Expr) := do
  let mut keep : Array Expr := #[]
  let mut rep : Array Expr := #[]
  let mut seen : Array (Expr × Expr) := #[]
  let mut merged : Array (Name × Name) := #[]
  let mut data : Array Expr := #[]
  let mut props : Array (Expr × Expr) := #[]
  for x in fvs do
    let d ← x.fvarId!.getDecl
    if !d.isLet && (← isProp d.type) then
      let ty := stripMData (← instantiateMVars d.type)
      match seen.find? (·.1 == ty) with
      | some (_, r) =>
        rep := rep.push r
        merged := merged.push (d.userName, (← r.fvarId!.getDecl).userName)
        continue
      | none => seen := seen.push (ty, x)
      props := props.push (x, ty)
    else
      data := data.push x
    keep := keep.push x
    rep := rep.push x
  let t' := t.replaceFVars fvs rep
  -- the sort key: the type with the variables abstracted and every hypothesis it mentions
  -- replaced by one placeholder, so that it does not depend on names or on the context
  let propIds := props.map (·.1)
  let key (ty : Expr) : Expr :=
    (ty.replace fun e => if e.isFVar && propIds.contains e then some (mkConst `_hyp) else none).abstract data
  let sorted := props.qsort fun (_, a) (_, b) =>
    let ka := key a; let kb := key b
    ka.hash < kb.hash || (ka.hash == kb.hash && Expr.lt ka kb)
  -- then, in that order, each hypothesis once the hypotheses its type mentions are placed
  let mut placed : Array Expr := #[]
  let mut rest := sorted.toList.map (·.1)
  while !rest.isEmpty do
    let ready ← rest.filterM fun x => do
      let ty ← instantiateMVars (← x.fvarId!.getDecl).type
      return propIds.all fun y => y == x || placed.contains y || !ty.containsFVar y.fvarId!
    let next := match ready with
      | x :: _ => x
      | [] => rest.head!
    placed := placed.push next
    rest := rest.erase next
  let pos (order : Array Expr) : Array Nat :=
    rep.map fun r => (order.findIdx? (· == r)).getD 0
  for order in [data ++ placed, keep] do
    let s ← instantiateMVars (← mkForallFVars order t')
    if !s.hasFVar && !s.hasMVar then
      return (order, pos order, merged, stripMData s)
  let s ← instantiateMVars (← mkForallFVars fvs t)
  return (fvs, (List.range fvs.size).toArray, #[], stripMData s)

/-- The binders of a closed statement renamed where their names cannot be written. -/
def renameBinders (e : Expr) : Expr := Id.run do
  let mut i := 0
  let rec go (e : Expr) (i : Nat) : Expr :=
    match e with
    | .forallE n t b bi =>
      let n' := if accessibleName n then n else Name.mkSimple s!"x{i}"
      .forallE n' t (go b (i + 1)) bi
    | .letE n t v b nd =>
      let n' := if accessibleName n then n else Name.mkSimple s!"x{i}"
      .letE n' t v (go b (i + 1)) nd
    | e => e
  return go e i

/-- The names of the leading `∀` and `let` binders of a statement. -/
partial def binderNames : Expr → Array String
  | .forallE n _ b _ => #[n.toString] ++ binderNames b
  | .letE n _ _ b _ => #[n.toString] ++ binderNames b
  | _ => #[]

/-- The arguments of a call, for binders `order`: each one's name (empty when it cannot be
written), whether it is an instance, a proof or a `let`, and, for a theorem's binders (`thm` holds
them and how many are in scope in its proof), whether it comes after the colon. -/
def argsJson (order : Array Expr) (thm : Option (Array Expr × Nat)) : MetaM (Array Json) :=
  order.mapM fun x => do
    let d ← x.fvarId!.getDecl
    let after := match thm with
      | some (xs, n) => decide (((xs.findIdx? (· == x)).getD 0) ≥ n)
      | none => false
    return Json.mkObj [("name", toJson (if accessibleName d.userName then d.userName.toString else "")),
                       ("inst", toJson (d.binderInfo == .instImplicit)), ("prop", toJson (← isProp d.type)),
                       ("let", toJson d.isLet), ("after", toJson after)]

/-- How many binders a written type opens before its body: `∀ x y, …`, `∀ x ∈ s, …` (two) and
`A → …`, recursively. -/
partial def typeBinders (ty : Syntax) : Nat :=
  let k := ty.getKind
  if k == ``Parser.Term.forall then
    let bs := ty[1].getArgs
    let n := bs.foldl (fun n b =>
      if b.getKind == ``Parser.Term.explicitBinder || b.getKind == ``Parser.Term.implicitBinder ||
          b.getKind == ``Parser.Term.strictImplicitBinder then n + b[1].getArgs.size
      else if b.getKind == ``Parser.Term.instBinder then n + 1
      else n + 1) 0
    n + typeBinders ty[ty.getNumArgs - 1]
  else if k == ``Parser.Term.arrow then
    1 + typeBinders ty[2]
  else if k == ``Parser.Term.paren then
    typeBinders ty[1]
  else if (toString k).startsWith "«term∀" || k == `binderPred || (toString k).endsWith "∀__,_»" then
    2 + typeBinders ty[ty.getNumArgs - 1]
  else 0

/-- How many binders the statement of a declaration opens after its colon. -/
def afterColonBinders (stx : Syntax) : Option Nat := do
  let sig ← findKind stx ``Parser.Command.declSig
  return typeBinders sig[1][1]


/-- The statement with binder names and universe names erased, and every binder made explicit: two statements that are the same up
to renaming print the same. Whether a variable is written `(x : α)` or `{x : α}` is not part of what a statement says, but it is
printed (until 2026-12-28 it was left in, and equal statements in different files did not match for it). `binders` keeps it. -/
partial def eraseNames (e : Expr) (binders : Bool := false) : Expr :=
  let ps := (collectLevelParams {} e).params
  let e := e.instantiateLevelParams ps.toList (ps.toList.mapIdx fun i _ => Level.param (Name.mkSimple s!"u{i}"))
  go e
where
  go : Expr → Expr
    | .forallE _ t b bi => .forallE `x (go t) (go b) (if binders then bi else .default)
    | .lam _ t b bi => .lam `x (go t) (go b) (if binders then bi else .default)
    | .letE _ t v b nd => .letE `x (go t) (go v) (go b) nd
    | .app f a => .app (go f) (go a)
    | .mdata _ b => go b
    | .proj s i b => .proj s i (go b)
    | e => e

/-- A key for a closed statement, the same in every process for statements that are the same up
to renaming. With `binders`, statements also differ when a variable is explicit in one and implicit in the other. -/
def stmtKey (e : Expr) (binders : Bool := false) : String :=
  let h := (toString (eraseNames e binders)).hash
  let hex := String.ofList (Nat.toDigits 16 h.toNat)
  "".pushn '0' (16 - hex.length) ++ hex

/-- The module a constant comes from: `none` for the file's own. -/
def moduleOf (env : Environment) (c : Name) : Option Name :=
  (env.getModuleIdxFor? c).map fun i => env.allImportedModuleNames[i.toNat]!

/-- A constant of the file that a proof can name (not one Lean made on the side). -/
def ownNameable (env : Environment) (c : Name) : Bool :=
  (moduleOf env c).isNone && !c.isInternal && (declRangeExt.find? env c).isSome

/-- The modules of the constants in `e`, and the file's own nameable constants in it. -/
def depsOf (env : Environment) (e : Expr) : Array Name × Array Name := Id.run do
  let mut mods : Array Name := #[]
  let mut own : Array Name := #[]
  for c in e.getUsedConstants do
    match moduleOf env c with
    | some n => unless mods.contains n do mods := mods.push n
    | none =>
      -- an auxiliary constant (`foo.proof_1`, `foo.eq_1`) stands for the declaration it is part of
      let mut d := c
      while !d.isAnonymous && !ownNameable env d do d := d.getPrefix
      if !d.isAnonymous && !own.contains d then own := own.push d
  return (mods, own)

/-- The naming tool's suggestions for a closed statement, best first, each with whether a constant
of that name exists (read in the root namespace, in `spaces` and in the namespaces of the
statement's constants) and whether that constant states the same thing. -/
def nameCands (ctx : Naming.Ctx) (stmt : Expr) (spaces : Array Name) (k : Nat := 8) :
    MetaM (Array Json) := do
  let cs ← tryCatchRuntimeEx (withCurrHeartbeats do
      let (sh, cs) ← Naming.formsOf ctx stmt
      pure (Naming.rank sh cs)) fun _ => pure #[]
  let env ← getEnv
  let mut sp : Array Name := #[.anonymous]
  for s in spaces do
    let mut q := s
    while !q.isAnonymous do
      unless sp.contains q do sp := sp.push q
      q := q.getPrefix
  for c in stmt.getUsedConstants do
    for q in [c, c.getPrefix] do
      unless sp.contains q do sp := sp.push q
  let mut out := #[]
  for (c, _) in cs.take k do
    let base := Name.str .anonymous c.base
    let full := match c.ns with
      | some p => p ++ base
      | none => base
    let mut taken := Json.null
    let mut same := false
    for q in sp do
      let n := q ++ full
      let some ci := env.find? n | continue
      if taken.isNull then taken := toJson n.toString
      let t := ci.instantiateTypeLevelParams (← mkFreshLevelMVars ci.levelParams.length)
      -- a small budget of its own: the run's heartbeats are shared by every statement
      let same? : MetaM Bool := withCurrHeartbeats <|
        withTheReader Core.Context (fun c => { c with maxHeartbeats := 20000 * 1000 }) <|
          withReducible (withNewMCtxDepth (isDefEq t stmt))
      if ← tryCatchRuntimeEx same? fun _ => pure false then
        taken := toJson n.toString
        same := true
        break
    out := out.push (Json.mkObj [("name", toJson full.toString), ("taken", taken), ("same", toJson same)])
  return out

/-- Run `k` with a budget of heartbeats of its own (the run's budget is shared by every statement,
and `--all` handles thousands); `none` when it runs out. -/
def budgeted {α : Type} (k : MetaM α) : MetaM (Option α) :=
  tryCatchRuntimeEx (withCurrHeartbeats (some <$> k)) fun _ => pure none

/-- A file's statement, if it is one to compare: a theorem's, or a step's lifted to a closed
statement (`none` for an alias of a hypothesis, or a step that does not close). -/
def sameMember (srcs : Std.HashMap Name DeclSrc) (u : AUnit) : MetaM (Option SameMember ⊕ Unit) := do
  if u.kind == "theorem" then
    let t ← instantiateMVars u.type
    let total := (binderNames (t.consumeMData)).size
    let nsig := match srcs[u.decl]? >>= (afterColonBinders ·.stx) with
      | some k => total - k
      | none => match srcs[u.decl]? >>= (sigBinderNames ·.stx) with
        | some ns => (numSigBinders t ns).getD 0
        | none => 0
    let s ← forallTelescope t fun xs body => do
      let (_, _, _, s) ← canonical xs body
      return s
    return .inl (some { u, order := #[], perm := #[], merged := #[], nsig, stmt := s })
  else if u.kind == "step" && u.name == u.step then
    try
      let t ← instantiateMVars u.type
      let fvs ← closureFVars #[u.e, t] #[]
      -- an alias of a hypothesis (`have h' : P := h`)
      for x in fvs do
        if (← instantiateMVars (← inferType x)) == t then return .inr ()
      let (order, perm, merged, s) ← canonical fvs t
      if s.hasMVar || s.hasFVar then return .inl none
      return .inl (some { u, order, perm, merged, stmt := s })
    catch _ => return .inl none
  else return .inl none

/-- The JSON of one group: the statement, its names and dependencies, and each member. -/
def groupJson (env : Environment) (nctx : Naming.Ctx) (scopes : Std.HashMap Name DeclScope)
    (s : Expr) (ms : Array SameMember) : MetaM Json := do
  let first := ms[0]!
  let sc := scopes.getD first.u.decl (.anonymous, [])
  let stmt := renameBinders s
  let pp (sc : DeclScope) : MetaM (Option String) := do
    return (← budgeted (withLCtx {} {} <| withScope sc <| ppSrc stmt (asType := true))).join
  let source ← pp sc
  -- printed with no namespace and no `open`s, for a lemma placed away from its members
  let sourceRoot ← pp (.anonymous, [])
  let name := nameFor env stmt
  let names ← withLCtx {} {} <| nameCands nctx stmt (ms.map fun m => (scopes.getD m.u.decl (.anonymous, [])).1)
  let (smods, sown) := depsOf env s
  let mut mj : Array Json := #[]
  for m in ms do
    -- the call's arguments, in the canonical order; a theorem's own binders are opened again
    let r : Array Json × Array Nat × Array (Name × Name) ←
      if m.u.kind == "theorem" then
        forallTelescope (← instantiateMVars m.u.type) fun xs body => do
          let (order, perm, merged, _) ← canonical xs body
          return (← argsJson order (some (xs, m.nsig)), perm, merged)
      else
        pure (← argsJson m.order none, m.perm, m.merged)
    let (args, perm, merged) := r
    let pdeps := depsOf env (← instantiateMVars m.u.e)
    let msc := scopes.getD m.u.decl (.anonymous, [])
    mj := mj.push (Json.mkObj [
      ("decl", toJson m.u.decl.toString), ("kind", toJson m.u.kind), ("name", toJson m.u.name),
      ("step", toJson m.u.step), ("stepOcc", toJson m.u.stepOcc), ("size", toJson m.u.size),
      ("type", toJson (← ppStr m.u.type 300)), ("line", Json.null), ("width", toJson (0 : Nat)),
      ("ofStep", toJson false), ("args", Json.arr args), ("perm", toJson perm),
      ("merged", toJson (merged.map fun (a, b) =>
        if accessibleName a && accessibleName b then [a.toString, b.toString] else [])),
      ("nsig", toJson m.nsig),
      ("ns", toJson msc.1.toString),
      ("opens", toJson (msc.2.toArray.filterMap fun
        | .simple ns [] => some ns.toString
        | _ => none)),
      ("proofMods", toJson (pdeps.1.map toString)), ("proofOwn", toJson (pdeps.2.map toString))])
  return Json.mkObj [("source", match source with | some t => toJson t | none => Json.null),
    ("sourceRoot", match sourceRoot with | some t => toJson t | none => Json.null),
    ("key", toJson (stmtKey s)), ("names", Json.arr names),
    ("mods", toJson (smods.map toString)), ("own", toJson (sown.map toString)),
    ("consts", toJson (s.getUsedConstants.filterMap fun c =>
      if c.isInternal then none else some #[c.toString, ((moduleOf env c).map toString).getD ""])),
    ("display", toJson (tk (← ppClosed stmt) 3000)), ("name", toJson name),
    ("binders", toJson (binderNames stmt)),
    ("members", Json.arr mj)]

def sameRun (env : Environment) (decls : Array Name) (scopes : Std.HashMap Name DeclScope)
    (srcs : Std.HashMap Name DeclSrc) (all : Bool := false) : MetaM Json := do
  let nctx := Naming.mkCtx env
  -- no proof sub-terms: only theorems and steps are compared
  let (units, lctx) ← collect env decls { minSub := 1000000000, maxSub := 0 }
  withLCtx lctx {} do
    let mut members : Array SameMember := #[]
    let mut aliases := 0
    let mut skipped := 0
    for u in units do
      match ← budgeted (sameMember srcs u) with
      | some (.inl (some m)) => members := members.push m
      | some (.inl none) => pure ()
      | some (.inr ()) => aliases := aliases + 1
      | none => skipped := skipped + 1
    -- the groups: alpha-equivalent statements
    let mut byStmt : Std.HashMap Expr (Array Nat) := {}
    for i in [0:members.size] do
      let s := members[i]!.stmt
      byStmt := byStmt.insert s ((byStmt.getD s #[]).push i)
    let mut gj : Array Json := #[]
    let mut nInst := 0
    for (s, ids) in byStmt.toList do
      if ids.size < 2 && !all then continue
      let ms := ids.map (members[·]!)
      match ← budgeted (groupJson env nctx scopes s ms) with
      | some j =>
        nInst := nInst + ms.size
        gj := gj.push j
      | none => skipped := skipped + 1
    let count (k : String) := (members.filter (·.u.kind == k)).size
    return Json.mkObj [
      ("statements", Json.mkObj [("theorem", toJson (count "theorem")), ("step", toJson (count "step")),
                                 ("aliases", toJson aliases), ("outOfTime", toJson skipped)]),
      ("groups", Json.arr gj), ("instances", toJson nInst),
      -- where each of the file's own declarations starts and ends (lines), for placing a lemma
      ("declLines", Json.mkObj (env.constants.map₂.foldl (init := []) fun acc n _ =>
        if n.isInternal then acc else match declRangeExt.find? env n with
          | some r => (n.toString, Json.arr #[toJson r.range.pos.line, toJson r.range.endPos.line]) :: acc
          | none => acc))]

/-- Elaborate the file and list its groups of statements that are the same up to renaming. -/
def runSame (path : System.FilePath) (module : Name) (opts : Options) (all : Bool := false) : IO Json := do
  let opts := auOpts opts
  let fr ← elabFile path module opts
  let env := fr.env
  let coreCtx : Core.Context := { fileName := path.toString, fileMap := default, options := opts,
                                  maxHeartbeats := 400000 * 1000, maxRecDepth := 20000 }
  let (j, _) ← ((sameRun env fr.thms fr.scopes fr.srcs all).run' {} {}).toIO coreCtx { env }
  return j.setObjVal! "decls" (declRanges env fr.thms)

end Paclib.AU
