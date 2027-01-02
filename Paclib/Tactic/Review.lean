import Paclib.Tactic.AU.Stmts
import Paclib.Tactic.Naming.Rank
import Lean.Meta.Tactic.LibrarySearch

/-!
# `paclib decls` and `paclib review`: checks on what goes into the library (docs/review-check.md)

Both commands read a build, so a statement is checked as Lean has it, not as it prints.

* `runDecls` lists the declarations of some modules: name, kind, place in the file, axioms, a key for the statement, the library's
  own definitions in it, the lemmas that the proof uses, the hypotheses that it does not need, and the naming tool's name. The key is the one of `paclib same`: two theorems have the same key when
  they are the same up to renaming variables and reordering hypotheses. A definition's key covers its value too.
* `runSearch` looks for one theorem that proves a statement, as `exact?` does, among a chosen set of theorems:
  - Mathlib's and Lean's (`mathlib`), which is the exact? rule of SPEC §9.1. Nothing of paclib is used but its definitions.
  - paclib's own (`paclib`), without the theorem itself: is it a case of another lemma of the library?

`scripts/review/run.py` runs them and compares the result with another version of the library.
-/

namespace Paclib.Review

open Lean Meta LibrarySearch

/-- Is a constant of a module whose name starts with one of `prefixes`? -/
def inModules (env : Environment) (prefixes : Array Name) (n : Name) : Bool :=
  match AU.moduleOf env n with
  | some m => prefixes.any (·.isPrefixOf m)
  | none => false

/-- What a person would call the declaration, or `none` for one that Lean made. -/
def kindOf (env : Environment) (n : Name) (ci : ConstantInfo) : Option String :=
  let u := (privateToUserName? n).getD n
  if AU.auxTheorem env n || u.isInternalDetail || (declRangeExt.find? env n).isNone || env.isProjectionFn n then none
  else match ci with
    | .thmInfo _ => some "theorem"
    | .axiomInfo _ => some "axiom"
    | .opaqueInfo _ => some "opaque"
    | .defnInfo _ => some (if isInstanceCore env n then "instance" else "def")
    | .inductInfo _ => some (if isClass env n then "class" else if isStructure env n then "structure" else "inductive")
    | _ => none

/-- The key of a declaration: equal for two declarations that say the same. -/
def keyOf (env : Environment) (ci : ConstantInfo) : MetaM String := do
  match ci with
  | .thmInfo v =>
    let s ← forallTelescope v.type fun xs body => do
      let (_, _, _, s) ← AU.canonical xs body
      return s
    AU.canonKey s
  | .inductInfo v =>
    let ctors := v.ctors.filterMap (env.find? ·) |>.map (·.type)
    return AU.stmtKey (ctors.foldl mkApp (AU.stripMData v.type))
  | _ =>
    let e := AU.stripMData ci.type
    return AU.stmtKey (match ci.value? with | some v => mkApp e (AU.stripMData v) | none => e)

/-- The hypotheses and variables of a theorem that neither its proof nor the rest of its statement uses. -/
def unused (v : TheoremVal) : MetaM (Array Name) :=
  lambdaTelescope v.value fun xs body => do
    let ty ← instantiateForall v.type xs
    let mut out := #[]
    let mut later := #[body, ty]
    for x in xs.reverse do
      let d ← x.fvarId!.getDecl
      if !later.any (·.containsFVar x.fvarId!) then out := out.push d.userName
      else later := later.push d.type
    return out.reverse

def declJson (env : Environment) (mods : Array Name) (m n : Name) (kind : String) (ci : ConstantInfo) : MetaM Json := do
  let key ← AU.budgeted (keyOf env ci)
  let line := ((declRangeExt.find? env n).map (·.range.pos.line)).getD 0
  let (uses, extra) ← match ci with
    | .thmInfo v => pure (AU.lemmasDeep env v.value, (← AU.budgeted (unused v)).getD #[])
    | _ => pure (#[], #[])
  let axs := (← collectAxioms n).filter (![``propext, ``Quot.sound, ``Classical.choice].contains ·)
  let suggested ← if kind == "theorem" then pure (← AU.budgeted (Naming.lemmaName? n ci.type)).join else pure none
  let own := ci.type.getUsedConstants.filter fun c => inModules env mods c && !(env.find? c matches some (.thmInfo _))
  return Json.mkObj [("name", toJson n), ("kind", toJson kind), ("module", toJson m), ("line", toJson line),
    ("key", toJson (key.getD s!"? {n}")), ("form", toJson (AU.stmtKey ci.type (binders := true))), ("axioms", toJson axs), ("uses", toJson uses), ("unused", toJson extra),
    ("own", toJson own), ("suggested", toJson suggested)]

/-- Run `k` in an environment with the modules `roots`. -/
def withModules {α : Type} (roots : Array Name) (k : Environment → MetaM α) : IO α := do
  let env ← importModules (roots.map fun m => { module := m }) {} (trustLevel := 1024) (loadExts := true)
  let ctx : Core.Context := { fileName := "<review>", fileMap := default, maxHeartbeats := 200000 * 1000, maxRecDepth := 100000 }
  let (a, _) ← ((k env).run' {} {}).toIO ctx { env }
  return a

/-- Write the declarations of the modules `mods`, one JSON object per line. A theorem that two modules state with the same name is
written once for each: Lean imports both without an error when the statements agree. -/
def runDecls (mods : Array Name) (out : System.FilePath) : IO Unit := withModules mods fun env => do
  let h ← IO.FS.Handle.mk out .write
  for m in mods do
    let some i := env.getModuleIdx? m | continue
    for n in env.header.moduleData[i.toNat]!.constNames do
      let some ci := env.find? n | continue
      let some kind := kindOf env n ci | continue
      h.putStrLn (← declJson env mods m n kind ci).compress

inductive Outcome
  /-- the proof, printed, and the theorem that it applies -/
  | proved (proof : String) (by_ : Name)
  | no
  | timeout

/-- `intros; exact?`, with only the theorems that `allowed` picks. A proof counts once the kernel accepts it. Follows
`Lean.Meta.LibrarySearch.librarySearch`, which has no way to choose the theorems. Lean finds instances by itself, so the theorems that
`hidden` picks are switched off as instances. Otherwise a theorem that is an instance could be used in its own proof. -/
def search (allowed hidden : Name → Bool) (ci : ConstantInfo) (heartbeats : Nat) : MetaM Outcome :=
  withTheReader Core.Context (fun c => { c with maxHeartbeats := heartbeats * 1000 }) do
  let r ← AU.budgeted <| withoutModifyingState do
    let off := (instanceExtension.getState (← getEnv)).instanceNames.foldl (fun l n _ => if hidden n then n :: l else l) []
    modifyEnv (instanceExtension.modifyState · fun s => off.foldl (·.eraseCore ·) s)
    let goal ← mkFreshExprSyntheticOpaqueMVar ci.type
    let (_, g) ← goal.mvarId!.intros
    g.withContext do
      let tooLong ← mkHeartbeatCheck 10
      let stopped ← IO.mkRef false
      let found ← IO.mkRef Name.anonymous
      let act : Candidate → MetaM (List MVarId) := fun ((g, mctx), (n, mod)) => do
        if ← tooLong then
          stopped.set true
          abortSpeculation
        setMCtx mctx
        found.set n
        let new ← g.apply (← mkLibrarySearchLemma n mod) { allowSynthFailures := true }
        try solveByElim [] (maxDepth := 6) (exfalso := false) new
        catch _ => return new
      let pick (l : Array (Name × DeclMod)) := l.filter (allowed ·.1)
      let mut res ← tryOnEach act (← librarySearchSymm (fun ty => pick <$> libSearchFindDecls ty) g)
      if res.any (·.isEmpty) then
        let mctx ← getMCtx
        res ← tryOnEach act ((pick (← getStarLemmas)).map ((g, mctx), ·))
      if res.isSome then return if ← stopped.get then .timeout else .no
      let value ← instantiateMVars goal
      if value.hasMVar then return .no
      let ok ← try
          addDecl <| .thmDecl { name := `Paclib.Review.found, levelParams := ci.levelParams, type := ci.type, value }
          pure true
        catch _ => pure false
      if !ok then return .no
      return .proved (toString (← ppExpr (← instantiateMVars (.mvar g)))) (← found.get)
  return r.getD .timeout

/-- For each line `SCOPE NAME` of `todo`, search for one theorem that proves `NAME`, and write the result to `out` at once, so that
nothing is lost if the process dies. `SCOPE` is `mathlib`, `paclib`, or `new`: the theorems listed in `news`. -/
def runSearch (roots : Array Name) (library : Array Name) (todo : Array (String × Name)) (news : Std.HashSet Name)
    (out : System.FilePath) (heartbeats : Nat) : IO Unit := withModules roots fun env => do
  let h ← IO.FS.Handle.mk out .write
  let ours (n : Name) : Bool := inModules env library n
  let lemma_ (n : Name) : Bool := ours n && (env.find? n matches some (.thmInfo _)) && !env.isProjectionFn n
  for (scope, n) in todo do
    let some ci := env.find? n | throwError "{n} is not in the build"
    let allowed : Name → Bool := match scope with
      | "mathlib" => fun c => !lemma_ c
      | "new" => fun c => c != n && news.contains c
      | _ => fun c => c != n && lemma_ c
    let t ← IO.monoMsNow
    let hidden : Name → Bool := if scope == "mathlib" then lemma_ else (· == n)
    let r ← search allowed hidden ci heartbeats
    let (what, proof, thm) := match r with
      | .proved p b => ("proved", p, toString b)
      | .no => ("no", "", "")
      | .timeout => ("timeout", "", "")
    h.putStrLn <| Json.compress <| Json.mkObj [("scope", toJson scope), ("name", toJson n), ("result", toJson what),
      ("proof", toJson proof), ("theorem", toJson thm), ("ms", toJson ((← IO.monoMsNow) - t))]
    h.flush

end Paclib.Review
