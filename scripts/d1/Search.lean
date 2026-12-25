import Mathlib

/-!
# D1: exact shared parts of definitions

Usage: `lake env lean --run scripts/d1/Search.lean <level> <out.jsonl>` with level 1 or 2.

Collects the *parts* of the definitions of Mathlib and its dependencies:

* `field`: each proposition field a structure or class declares itself (inherited ones are skipped);
* `def`: the body of each definition that returns a proposition;
* `conj`: each conjunct of such a body, under the body's own `∀`s;
* `ctor`: each constructor of an inductive predicate or type, with the inductive as a variable.

Each part is closed over the variables it uses, in order of first use. Two parts are the same when
the closed statements are equal up to renaming variables. A structure's own data fields are
variables. What a part takes out of an instance or a structure variable depends on the level:

* level 1: the smallest instance used is a variable (`[Mul α]`, not `[Monoid α]`), so `*` and `+`
  are still different constants;
* level 2: the operation itself is a variable (`mul : α → α → α`), so `*` and `+` can match.

No other constant becomes a variable. The output has one line per part that occurs at least twice.
-/

open Lean Meta

namespace D1

structure St where
  /-- atoms: the original term, the variable that replaces it, a name, its normalized type -/
  atoms : Array (Expr × FVarId × Name × Expr) := #[]

abbrev M := StateRefT St MetaM

structure Part where
  kind : String
  decl : Name
  sub : String
  key : Expr
deriving Inhabited

/-- `e` as a projection applied to its structure: the structure and the number of arguments. -/
def projArg? (e : Expr) : MetaM (Option (Expr × Nat × Name)) := do
  let .const f _ := e.getAppFn | return none
  let some info ← getProjectionFnInfo? f | return none
  if e.getAppNumArgs ≤ info.numParams then return none
  return some (e.getArg! info.numParams, info.numParams + 1, f)

/-- A chain of projections that ends in one of the outer variables. -/
partial def isPath (outer : FVarIdSet) (e : Expr) : MetaM Bool := do
  if e.isFVar then return outer.contains e.fvarId!
  let some (s, n, _) ← projArg? e | return false
  return e.getAppNumArgs == n && (← isPath outer s)

mutual
partial def atom (level : Nat) (outer : FVarIdSet) (e : Expr) (n : Name) : M Expr := do
  for (o, x, _, _) in (← get).atoms do
    if o == e then return .fvar x
  let ty ← inferType e
  for (o, x, _, _) in (← get).atoms do
    let same ← try
        withNewMCtxDepth <| withReducibleAndInstances do
          if ← isDefEq (← inferType o) ty then isDefEq o e else pure false
      catch _ => pure false
    if same then return .fvar x
  let ty ← norm level outer ty
  let x ← mkFreshFVarId
  modify fun s => { s with atoms := s.atoms.push (e, x, n, ty) }
  return .fvar x

partial def norm (level : Nat) (outer : FVarIdSet) (e : Expr) : M Expr := do
  Meta.transform (← instantiateMVars e) (skipConstInApp := true) (pre := fun e => do
    match e with
    | .mdata _ b => return .visit b
    | .fvar x =>
      if outer.contains x then return .done (← atom level outer e (← x.getUserName)) else return .continue
    | _ =>
    let some (s, n, f) ← projArg? e | return .continue
    let args := e.getAppArgs
    let head := mkAppN e.getAppFn (args.extract 0 n)
    let rest := args.extract n args.size
    if ← isPath outer s then
      let ok := level ≥ 2 || (← isClass? (← inferType head)).isSome
      if ok then
        let a ← atom level outer head (.mkSimple f.getString!)
        if rest.isEmpty then return .done a
        return .visit (mkAppN a rest)
    if level ≥ 2 then
      let s' ← try withReducibleAndInstances (whnf s) catch _ => pure s
      if let some c := s'.getAppFn.constName? then
        if (← getEnv).isConstructor c then
          let some info ← getProjectionFnInfo? f | return .continue
          let v := s'.getArg! (info.numParams + info.i)
          return .visit (mkAppN v rest).headBeta
    return .continue)
end

/-- Close a normalized statement over the atoms it uses, in order of first use. -/
partial def close (e : Expr) : M Expr := do
  let tbl := (← get).atoms
  let rec go (e : Expr) (acc : Array FVarId) : Array FVarId := Id.run do
    let mut acc := acc
    for x in (collectFVars {} e).fvarIds do
      unless acc.contains x do
        if let some (_, _, _, ty) := tbl.find? (·.2.1 == x) then
          acc := go ty acc
        unless acc.contains x do acc := acc.push x
    return acc
  let xs := go e #[]
  let mut r := e
  for x in xs.reverse do
    if let some (_, _, n, ty) := tbl.find? (·.2.1 == x) then
      r := .forallE n ty (r.abstract #[.fvar x]) .default
  let ps := (collectLevelParams {} r).params
  let us := (List.range ps.size).map fun i => Level.param (.mkSimple s!"u_{i}")
  return r.instantiateLevelParams ps.toList us

def mkPart (level : Nat) (outer : Array Expr) (kind : String) (d : Name) (sub : String)
    (e : Expr) : MetaM Part := do
  let set : FVarIdSet := outer.foldl (fun s x => s.insert x.fvarId!) {}
  let act : M Expr := do close (← norm level set e)
  return { kind, decl := d, sub, key := ← act.run' {} }

/-- The conjuncts of a proposition, each under the `∀`s in front of the conjunction. -/
partial def conjuncts (e : Expr) : MetaM (Array Expr) :=
  forallTelescope e fun xs b => do
    let rec split (b : Expr) : Array Expr :=
      match b.and? with
      | some (p, q) => split p ++ split q
      | none => #[b]
    let ps := split b
    if ps.size < 2 then return #[]
    ps.mapM fun p => mkForallFVars xs p

/-- The fields `S` declares itself: neither a parent nor copied from one. -/
def ownFields (S : Name) : MetaM (Array Name) := do
  let env ← getEnv
  let parents ← getAllParentStructures S
  let inherited := parents.foldl (fun s p =>
    (getStructureFields env p).foldl (fun s f => s.insert f) s) ({} : NameSet)
  return (getStructureFields env S).filter fun f =>
    !inherited.contains f && (isSubobjectField? env S f).isNone

def parts (level : Nat) (d : Name) (ci : ConstantInfo) : MetaM (Array Part) := do
  match ci with
  | .defnInfo v =>
    lambdaTelescope v.value fun xs b => do
      unless (← whnfR (← inferType b)).isProp do return #[]
      let mut out := #[← mkPart level xs "def" d "" b]
      let mut i := 1
      for p in ← conjuncts b do
        out := out.push (← mkPart level xs "conj" d (toString i) p)
        i := i + 1
      return out
  | .inductInfo v =>
    if isStructure (← getEnv) d then
      let own ← ownFields d
      let c ← getConstInfo v.ctors.head!
      forallTelescope c.type fun xs _ => do
        let mut out := #[]
        for x in xs.extract v.numParams xs.size do
          let decl ← x.fvarId!.getDecl
          if own.contains decl.userName.eraseMacroScopes && (← isProp decl.type) then
            out := out.push (← mkPart level xs "field" d decl.userName.toString decl.type)
        return out
    else
      let mut out := #[]
      for c in v.ctors do
        let ci ← getConstInfo c
        out := out ++ (← forallBoundedTelescope ci.type (some v.numParams) fun ps b => do
          let I := mkAppN (.const d (v.levelParams.map .param)) ps
          withLocalDeclD `R (← inferType I) fun R => do
            let b := b.replace fun e => if e == I then some R else none
            return #[← mkPart level (ps.push R) "ctor" d c.getString! b])
      return out
  | _ => return #[]

partial def size : Expr → Nat
  | .app f a => size f + size a
  | .lam _ t b _ | .forallE _ t b _ => 1 + size t + size b
  | .letE _ t v b _ => 1 + size t + size v + size b
  | .mdata _ e | .proj _ _ e => 1 + size e
  | _ => 1

/-- The head constants of the binder types of a type, and its conclusion. -/
partial def heads' (e : Expr) (acc : Array Name := #[]) : Array Name × Expr :=
  match e with
  | .forallE _ t b _ => heads' b (match t.getAppFn.constName? with | some n => acc.push n | none => acc)
  | .mdata _ e => heads' e acc
  | e => (acc, e)

def translation? (env : Environment) (n : Name) : Option Name :=
  (Mathlib.Tactic.Translate.findTranslationName? env Mathlib.Tactic.ToAdditive.data n)

unsafe def main' (level : Nat) (out : String) : IO Unit := do
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let env ← importModules #[{ module := `Mathlib }] {} (loadExts := true)
  let skip (n : Name) := n.isInternalDetail || n.isInternal || n.hasMacroScopes
  let mods := env.header.moduleNames
  let mut ds : Array (Name × ConstantInfo) := #[]
  for (n, ci) in env.constants.map₁.toList do
    if skip n then continue
    let some i := env.getModuleIdxFor? n | continue
    let root := mods[i.toNat]!.getRoot
    if [`Lean, `Lake, `Aesop, `Qq, `Plausible, `ProofWidgets, `ImportGraph, `Cli].contains root then continue
    if (`Mathlib.Tactic).isPrefixOf mods[i.toNat]! then continue
    match ci with
    | .defnInfo _ | .inductInfo _ => ds := ds.push (n, ci)
    | _ => pure ()
  let ctx : Core.Context := { fileName := "", fileMap := default, maxHeartbeats := 0, maxRecDepth := 4000 }
  let k := 16
  let tasks ← (List.range k).mapM fun t => IO.asTask (prio := .dedicated) do
    let mut res : Array Part := #[]
    let mut bad := 0
    let mut i := t
    while i < ds.size do
      let (n, ci) := ds[i]!
      try
        let (ps, _) ← ((parts level n ci).run' {}).toIO ctx { env }
        res := res ++ ps
      catch _ => bad := bad + 1
      i := i + k
    return (res, bad)
  let mut all : Array Part := #[]
  let mut bad := 0
  for t in tasks do
    let (r, b) ← IO.ofExcept t.get
    all := all ++ r
    bad := bad + b
  let mut groups : Std.HashMap Expr (Array Part) := {}
  for p in all do groups := groups.alter p.key fun o => some ((o.getD #[]).push p)
  -- `A` is linked to `B` when some declaration takes an `A` and returns a `B` (or is an `↔`)
  let mut heads : NameSet := {}
  for (_, ps) in groups.toList do
    if (ps.map (·.decl)).toList.eraseDups.length ≥ 2 then
      for p in ps do heads := heads.insert p.decl
  let mut links : Std.HashSet (Name × Name) := {}
  for (_, ci) in env.constants.map₁.toList do
    let (hyps, concl) := heads' ci.type
    if let some b := concl.getAppFn.constName? then
      if heads.contains b then
        for a in hyps do if a != b && heads.contains a then links := links.insert (a, b)
      if b == ``Iff && concl.getAppNumArgs == 2 then
        if let (some a, some b) := (concl.appFn!.appArg!.getAppFn.constName?, concl.appArg!.getAppFn.constName?) then
          if a != b && heads.contains a && heads.contains b then links := links.insert (a, b)
  let h ← IO.FS.Handle.mk out .write
  let mut g := 0
  for (key, ps) in groups.toList do
    if (ps.map (·.decl)).toList.eraseDups.length < 2 then continue
    g := g + 1
    let (s, _) ← ((do return toString (← ppExpr key)) : MetaM String).run' {} |>.toIO ctx { env }
    let mem := (ps.map (·.decl)).toList.eraseDups
    let ls := mem.flatMap fun a => (mem.filter fun b => links.contains (a, b)).map fun b =>
      toJson [a.toString, b.toString]
    h.putStrLn (Json.compress (Json.mkObj [("key", s), ("size", toJson (size key)), ("links", Json.arr ls.toArray),
      ("members", Json.arr (ps.map fun p => Json.mkObj [("kind", p.kind), ("decl", p.decl.toString),
        ("sub", p.sub), ("module", (mods[(env.getModuleIdxFor? p.decl).get!.toNat]!).toString),
        ("additive", toJson ((translation? env p.decl).map (·.toString)))]))]))
  IO.println s!"level {level}: {ds.size} definitions and inductives, {all.size} parts, {bad} failed, {g} groups"
  for kind in ["field", "def", "conj", "ctor"] do
    IO.println s!"  {kind}: {(all.filter (·.kind == kind)).size}"

end D1

unsafe def main (args : List String) : IO Unit :=
  D1.main' args[0]!.toNat! args[1]!
