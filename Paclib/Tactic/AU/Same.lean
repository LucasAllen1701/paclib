import Paclib.Tactic.AU.Driver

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

def sameRun (env : Environment) (decls : Array Name) (scopes : Std.HashMap Name DeclScope)
    (srcs : Std.HashMap Name DeclSrc) : MetaM Json := do
  -- no proof sub-terms: only theorems and steps are compared
  let (units, lctx) ← collect env decls { minSub := 1000000000, maxSub := 0 }
  withLCtx lctx {} do
    let mut members : Array SameMember := #[]
    let mut aliases := 0
    for u in units do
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
        members := members.push { u, order := #[], perm := #[], merged := #[], nsig, stmt := s }
      else if u.kind == "step" && u.name == u.step then
        try
          let t ← instantiateMVars u.type
          let fvs ← closureFVars #[u.e, t] #[]
          -- an alias of a hypothesis (`have h' : P := h`)
          let mut alias_ := false
          for x in fvs do
            if (← instantiateMVars (← inferType x)) == t then alias_ := true
          if alias_ then aliases := aliases + 1; continue
          let (order, perm, merged, s) ← canonical fvs t
          if s.hasMVar || s.hasFVar then continue
          members := members.push { u, order, perm, merged, stmt := s }
        catch _ => pure ()
    -- the groups: alpha-equivalent statements
    let mut byStmt : Std.HashMap Expr (Array Nat) := {}
    for i in [0:members.size] do
      let s := members[i]!.stmt
      byStmt := byStmt.insert s ((byStmt.getD s #[]).push i)
    let mut gj : Array Json := #[]
    let mut nInst := 0
    for (s, ids) in byStmt.toList do
      if ids.size < 2 then continue
      -- two copies of one step's proof (a rewrite repeats a motive) are not two instances
      let ms := ids.map (members[·]!)
      let first := ms[0]!
      let sc := scopes.getD first.u.decl (.anonymous, [])
      let stmt := renameBinders s
      let source ← withLCtx {} {} <| withScope sc <| ppSrc stmt (asType := true)
      let name := nameFor env stmt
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
        mj := mj.push (Json.mkObj [
          ("decl", toJson m.u.decl.toString), ("kind", toJson m.u.kind), ("name", toJson m.u.name),
          ("step", toJson m.u.step), ("stepOcc", toJson m.u.stepOcc), ("size", toJson m.u.size),
          ("type", toJson (← ppStr m.u.type 300)), ("line", Json.null), ("width", toJson (0 : Nat)),
          ("ofStep", toJson false), ("args", Json.arr args), ("perm", toJson perm),
          ("merged", toJson (merged.map fun (a, b) =>
            if accessibleName a && accessibleName b then [a.toString, b.toString] else [])),
          ("nsig", toJson m.nsig),
          ("ns", toJson (scopes.getD m.u.decl (.anonymous, [])).1.toString)])
      nInst := nInst + ms.size
      gj := gj.push (Json.mkObj [("source", match source with | some t => toJson t | none => Json.null),
        ("display", toJson (tk (← ppClosed stmt) 3000)), ("name", toJson name),
        ("binders", toJson (binderNames stmt)),
        ("members", Json.arr mj)])
    let count (k : String) := (members.filter (·.u.kind == k)).size
    return Json.mkObj [
      ("statements", Json.mkObj [("theorem", toJson (count "theorem")), ("step", toJson (count "step")),
                                 ("aliases", toJson aliases)]),
      ("groups", Json.arr gj), ("instances", toJson nInst)]

/-- Elaborate the file and list its groups of statements that are the same up to renaming. -/
def runSame (path : System.FilePath) (module : Name) (opts : Options) : IO Json := do
  let opts := auOpts opts
  let fr ← elabFile path module opts
  let env := fr.env
  let coreCtx : Core.Context := { fileName := path.toString, fileMap := default, options := opts,
                                  maxHeartbeats := 400000 * 1000, maxRecDepth := 20000 }
  let (j, _) ← ((sameRun env fr.thms fr.scopes fr.srcs).run' {} {}).toIO coreCtx { env }
  return j.setObjVal! "decls" (declRanges env fr.thms)

end Paclib.AU
