import Paclib.Tactic.Gen.Common
import Paclib.Tactic.AU.Stmts

/-!
# Lemmas shared by the originals of a common definition

A general definition is kept only if a useful lemma can be proved once for it and then used for each original
(SPEC §9.4). `sharedLemmas` looks for one among the lemmas that the library already has about the originals.
It runs the lemma generalizer on them, with the parts in which the originals differ as variables. A lemma
counts if

* it comes out with no new hypothesis, so it holds whatever the parts are;
* it is about the general definition, with a variable wherever the originals have different constants;
* it says more than the definition: it does not hold by unfolding, and it either uses another theorem or
  mentions the general definition twice, as `Preserves.comp` does;
* it is about that definition: the proof does not go through with any function in its place.
-/

namespace Paclib.Gen

open Lean Meta

/-- The parts of the `i`-th original, over its parameters. -/
def Common.parts (c : Common) (i : Nat) {α : Type} (k : Array Expr → Array Expr → MetaM α) : MetaM α :=
  lambdaTelescope c.cases[i]! fun xs b => k xs b.getAppArgs

/-- A part as a relation or function by itself: the head constant and the length of its prefix of types
and instances, if the part is that prefix up to the order of bound variables. `none` for a parameter. -/
def simplePart (params : Array Expr) (p : Expr) : MetaM (Option (Option (Name × Nat))) := do
  lambdaTelescope p fun xs b => do
    let args := b.getAppArgs
    match b.getAppFn with
    | .const n _ =>
      let k ← prefixLength b
      let rest := args.extract k args.size
      if rest.all xs.contains && rest.toList.eraseDups.length == rest.size && rest.size == xs.size then
        return some (some (n, k))
      return none
    | f => if params.contains f && args == xs then return some none else return none

/-- The positions in which the originals differ, and for each original the head constants it has there.
An original whose parts there are not simple has `none`: its lemmas cannot be used. -/
def Common.differing (c : Common) : MetaM (Array Nat × Array (Option (Array (Name × Nat)))) := do
  let parts ← (Array.range c.cases.size).mapM fun i => c.parts i fun params ps => ps.mapM fun p => do
    if (← isClass? (← inferType p)).isSome then return some none
    simplePart params p
  let n := (parts[0]?.getD #[]).size
  let positions := (Array.range n).filter fun k => parts.any fun ps => ps[k]! != some none
  return (positions, parts.map fun ps => positions.foldl (init := some #[]) fun acc k => do
    let acc ← acc
    match ← ps[k]! with
    | none => return acc
    | some h => return if acc.contains h then acc else acc.push h)

/-- A head constant on any types and instances. -/
def headPattern (h : Name × Nat) : MetaM AbstractMVarsResult := do
  let f ← mkConstWithFreshMVarLevels h.1
  let (ms, _, _) ← forallMetaBoundedTelescope (← inferType f) h.2
  abstractMVars (mkAppN f ms)

/-- What stands for a structure's constructor and projections once the structure is a conjunction. -/
def structureLinks (l : Link) : MetaM (Array Link) := do
  let env ← getEnv
  let n := l.source
  let fields := getStructureFields env n
  let ctor := getStructureCtor env n
  let us := l.levelParams.map Level.param
  let conj ← forallTelescope ctor.type fun xs _ => do
    let ps := xs.extract 0 ctor.numParams
    let rec go : List Expr → MetaM Expr
      | [] => throwError "no fields"
      | [p] => pure p
      | p :: qs => do mkAppM ``And.intro #[p, ← go qs]
    return { source := ctor.name, levelParams := l.levelParams
             term := ← mkLambdaFVars (ps ++ xs.extract ctor.numParams xs.size) (← go (xs.extract ctor.numParams xs.size).toList) : Link }
  let projs ← fields.mapIdxM fun j f => do
    let some p := getProjFnForField? env n f | throwError "no projection"
    let ci ← getConstInfo p
    let some info ← getProjectionFnInfo? p | throwError "no projection"
    forallBoundedTelescope (ci.type.instantiateLevelParams ci.levelParams us) (some (info.numParams + 1)) fun xs _ => do
      let ps := xs.pop
      let ts ← forallTelescope (← instantiateForall (ctor.type.instantiateLevelParams ctor.levelParams us) ps) fun ys _ =>
        ys.mapM (inferType ·)
      let conjFrom (k : Nat) : Expr := (ts.extract k (ts.size - 1)).foldr (fun t r => mkAnd t r) ts.back!
      let mut h := xs.back!
      for k in [0:j] do h := mkApp3 (mkConst ``And.right) ts[k]! (conjFrom (k + 1)) h
      if j + 1 < ts.size then h := mkApp3 (mkConst ``And.left) ts[j]! (conjFrom (j + 1)) h
      return { source := p, levelParams := l.levelParams, term := ← mkLambdaFVars xs h : Link }
  return #[conj] ++ projs

/-- A lemma about the general definition. -/
structure SharedLemma where
  original : Name
  result : Result

/-- How often `n` is applied in `e`. -/
partial def countUses (n : Name) (e : Expr) : Nat :=
  match e with
  | .app f a => countUses n f + countUses n a
  | .lam _ t b _ | .forallE _ t b _ => countUses n t + countUses n b
  | .letE _ t v b _ => countUses n t + countUses n v + countUses n b
  | .mdata _ b | .proj _ _ b => countUses n b
  | .const m _ => if m == n then 1 else 0
  | _ => 0

/-- The arguments of `n` at the given positions, wherever it occurs in `e`. -/
partial def argsAt (n : Name) (positions : Array Nat) (e : Expr) : Array Expr :=
  match e with
  | .app .. =>
    let args := e.getAppArgs
    let here := if e.getAppFn.isConstOf n then positions.filterMap (args[·]?) else argsAt n positions e.getAppFn
    here ++ args.flatMap (argsAt n positions)
  | .lam _ t b _ | .forallE _ t b _ => argsAt n positions t ++ argsAt n positions b
  | .letE _ t v b _ => argsAt n positions t ++ argsAt n positions v ++ argsAt n positions b
  | .mdata _ b | .proj _ _ b => argsAt n positions b
  | _ => #[]

/-- Does a statement hold by unfolding? -/
def holdsByRfl (t : Expr) : MetaM Bool := do
  let act := withCurrHeartbeats <| withTheReader Core.Context (fun c => { c with maxHeartbeats := 20000000 }) <|
    forallTelescope t fun _ b => match b.getAppFnArgs with
      | (``Eq, #[_, a, b]) | (``Iff, #[a, b]) => isDefEq a b
      | _ => return false
  tryCatchRuntimeEx act fun _ => return false

/-- Does the proof go through with a variable in place of `n`? Then the lemma is not about `n`. -/
def holdsForAny (n : Name) (r : Result) : MetaM Bool := do
  let ci ← getConstInfo n
  -- one variable for each choice of universe levels
  let mut uses : Array Expr := #[]
  for e in [r.type, r.value] do
    let found ← IO.mkRef uses
    discard <| Core.transform e (pre := fun e => do
      if e.isConstOf n && !(← found.get).contains e then found.modify (·.push e)
      return .continue)
    uses ← found.get
  let ts ← uses.mapM fun e => instantiateTypeLevelParams ci.toConstantVal e.constLevels!
  withLocalDeclsD (ts.map fun t => (`f, fun _ => pure t)) fun fs => do
    let sub (e : Expr) : Expr := e.replace fun e => (uses.idxOf? e).map (fs[·]!)
    try
      check (sub r.value)
      isDefEq (← inferType (sub r.value)) (sub r.type)
    catch _ => return false

/-- Have the kernel check a declaration, and leave the environment as it was. -/
def checkDecl (d : Declaration) : MetaM Unit := withOptions (Elab.async.set · false) do
  let env ← getEnv
  try addDecl d finally setEnv env

/-- Lemmas for the general definition `name`, from the lemmas `lemmas i` about the `i`-th original `ns[i]`. The
general definition and its links have to be in the environment. -/
def sharedLemmas (c : Common) (name : Name) (ns : Array Name) (lemmas : Name → Array Name) (tries want : Nat)
    (heartbeats : Nat := 40000) : MetaM (Array SharedLemma) := do
  let (positions, differ) ← c.differing
  let allHeads := (differ.filterMap id).flatten
  let mut out := #[]
  let mut seen : Std.HashSet Expr := {}
  for n in ns, i in [0:ns.size] do
    let some heads := differ[i]! | continue
    let pats ← heads.mapM headPattern
    for l in (lemmas n).extract 0 tries do
      if out.size ≥ want then return out
      if ns.contains l then continue
      let act : MetaM (Option Result) := withCurrHeartbeats <|
          withTheReader Core.Context (fun c => { c with maxHeartbeats := heartbeats * 1000 }) do
        let ci ← getConstInfo l
        let links := (linkExt.getState (← getEnv))
        let r ← generalizeDecl l (l.appendAfter "_shared") #[] { inline := true } fun params => do
          let body ← instantiateForall ci.type params
          -- the parts as the statement has them, once it is written with the general definition
          let es ← (← params.mapM (inferType ·)).push body |>.mapM (useLinks links)
          let mut ts := #[]
          for p in pats do
            for t in ← findTargets p (es.flatMap (argsAt name positions)) #[] do
              if t.hasAnyFVar fun f => !params.any (·.fvarId! == f) then continue
              ts := ts.push (t, none)
          return ts
        if r.trivial || r.new.any (fun b => b.kind.isProof || b.kind == .data) then return none
        let uses := countUses name r.type
        if uses == 0 || (argsAt name positions r.type).any fun a =>
          a.getUsedConstants.any fun c => allHeads.any (·.1 == c) then return none
        let thms ← r.value.getUsedConstants.anyM fun n => return (← getConstInfo n).isTheorem
        unless thms || uses ≥ 2 do return none
        if ← holdsByRfl r.type then return none
        if ← holdsForAny name r then return none
        -- the links to the originals are checked on their own
        checkDecl (← r.decl)
        return some r
      let r? ← tryCatchRuntimeEx (try act catch ex => if ex.isRuntime then throw ex else do
        trace[paclib.gen] "{l}: {ex.toMessageData}"; return none) fun _ => return none
      if let some r := r? then
        unless seen.contains r.type do
          seen := seen.insert r.type
          out := out.push { original := n, result := r }
  return out

/-- The theorems that mention each of the constants `ns` in their statement. First those that mention it twice
or more, such as composition; then the shortest statements. -/
def lemmasAbout (ns : NameSet) : CoreM (NameMap (Array Name)) := do
  let env ← getEnv
  let add (out : NameMap (Array (Nat × Name))) (n : Name) (ci : ConstantInfo) : NameMap (Array (Nat × Name)) :=
    if !ci.isTheorem || AU.auxTheorem env n then out else
      (ci.type.getUsedConstants.filter ns.contains).foldl (init := out) fun out h =>
        let size := ci.type.sizeWithoutSharing + if countUses h ci.type ≥ 2 then 0 else 1000000
        out.insert h ((out.getD h #[]).push (size, n))
  let out := env.constants.map₁.fold (init := {}) fun out n ci => if isPrivateName n then out else add out n ci
  let out := env.constants.map₂.foldl (init := out) add
  return out.foldl (init := {}) fun m n a =>
    m.insert n ((a.qsort fun x y => x.1 < y.1 || (x.1 == y.1 && x.2.toString < y.2.toString)).map (·.2))

/-- Put the general definition and its links to the originals into the environment. Returns the names of the
link theorems. -/
def Common.add (c : Common) (name : Name) (ns : Array Name) : MetaM (Array Name) :=
  withOptions (Elab.async.set · false) do
    addDecl (← c.decl name)
    let mut out := #[]
    for n in ns, i in [0:ns.size] do
      let base := match n with | .str _ s => s.decapitalize | _ => "original"
      let suffix := if (← getConstInfo n).type.getForallBody.isProp then "_iff" else "_eq"
      let mut ln := name ++ Name.mkSimple (base ++ suffix)
      if (← getEnv).contains ln then ln := ln.appendIndexAfter (i + 1)
      let (d, l) ← c.link name n ln i
      addDecl d
      modifyEnv (linkExt.addEntry · l)
      if ← isPropStructure n then
        for l in ← structureLinks l do modifyEnv (linkExt.addEntry · l)
      out := out.push ln
    for n in c.unfolded do
      if ns.contains n then continue
      let ci ← getConstInfo n
      if let some v := ci.value? then
        modifyEnv (linkExt.addEntry · { source := n, levelParams := ci.levelParams, term := v })
    return out

end Paclib.Gen
