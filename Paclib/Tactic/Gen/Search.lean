import Paclib.Tactic.Gen.Shared
import Paclib.Tactic.Gen.Batch

/-!
# `paclib common`: definitions of a library that are cases of one

1. Every definition gets a *shape*: its connectives, quantifiers and the places where its variables occur,
   without the names of other constants. Definitions of different shapes are not compared.
2. Among definitions of one shape, the pair with the most in common starts a group, and others join while
   the general definition does not need more variables.
3. A group is kept if a useful lemma holds for the general definition (`Paclib.Tactic.Gen.Shared`).

One JSON line per group: `kept`, or `no lemma`, with the general definition, its cases and the lemmas.
-/

namespace Paclib.Gen

open Lean Meta

/-- The shape of a term, with parameters and other constants as dots, bound variables as `x`. The arguments of a
dot are sorted, so `a ≤ b` and `b ≤ a` have the same shape. -/
partial def shape (params : Array Expr) (e : Expr) : MetaM String := do
  match e with
  | .mdata _ e => shape params e
  | .lam n t b bi =>
    withLocalDecl n bi t fun x => return s!"λ{← shape params t}.{← shape params (b.instantiate1 x)}"
  | .forallE n t b bi =>
    withLocalDecl n bi t fun x => return s!"∀{← shape params t}.{← shape params (b.instantiate1 x)}"
  | .sort _ => return "S"
  | .lit _ => return "l"
  | .proj _ _ e => return s!"•({← shape params e})"
  | .fvar _ => return if params.contains e then "•" else "x"
  | .app .. | .const .. =>
    let f := e.getAppFn
    let args := e.getAppArgs.extract (← prefixLength e) e.getAppNumArgs
    let ss ← args.mapM (shape params)
    if f.isLogicalConst then return s!"{f.constName!}({", ".intercalate ss.toList})"
    let ss := ss.qsort (· < ·)
    let h ← if f.isConst then pure "•" else shape params f
    if ss.isEmpty then return h
    return s!"{h}({", ".intercalate ss.toList})"
  | _ => return "?"

/-- The shape of a definition, and how many quantifiers, connectives and repeated variables it has. -/
def shapeOf (n : Name) : MetaM (String × Nat) := do
  lambdaTelescope (← sourceOf n "").term fun xs b => do
    let s ← shape xs b
    return (s, s.foldl (init := 0) fun n c => if "∀λ(,".contains c then n + 1 else n)

/-- The share of the originals that is left in the general definition, in percent: what the new variables
swallowed is missing. -/
def Common.share (c : Common) (ns : Array Name) : MetaM Nat := do
  let size (e : Expr) : Nat := go e.getLambdaBody
  let total ← ns.foldlM (init := 0) fun k n => return k + size (← sourceOf n "").term
  return min 100 (100 * ns.size * size c.value / max total 1)
where
  go (e : Expr) : Nat := match e with
    | .app f a => go f + go a
    | .lam _ t b _ | .forallE _ t b _ => 1 + go t + go b
    | .mdata _ e | .proj _ _ e => go e
    | _ => 1

/-- Is `n` a definition that a person wrote and that could be a case of another? -/
def isCandidate (env : Environment) (n : Name) (ci : ConstantInfo) : Bool :=
  !(n.isInternal || n.hasMacroScopes || isPrivateName n || n.isInternalDetail) &&
  !Meta.isInstanceCore env n && !isClass env n && !env.isProjectionFn n &&
  -- syntax and tactics are not mathematics
  ci.type.getForallBody.getAppFn.constName?.all (·.getRoot != `Lean) &&
  match ci with
  | .defnInfo v => !isAuxRecursor env n && !isNoConfusion env n && !isMatcherCore env n && !v.type.getForallBody.isSort
      || v.type.getForallBody.isProp && !isAuxRecursor env n && !isNoConfusion env n && !isMatcherCore env n
  | .inductInfo v => isStructure env n && !v.isRec && v.type.getForallBody.isProp
  | _ => false

/-- Run with a bound on the heartbeats; `none` on any failure. -/
def bounded {α : Type} (heartbeats : Nat) (act : MetaM α) : MetaM (Option α) :=
  tryCatchRuntimeEx (withCurrHeartbeats <|
      withTheReader Core.Context (fun c => { c with maxHeartbeats := heartbeats * 1000 }) do
    try return some (← act) catch ex => if ex.isRuntime then throw ex else return none) fun _ => return none

structure Group where
  members : Array Name
  common : Common
  vars : Nat
  score : Nat
  share : Nat

def mkGroup (ns : Array Name) : MetaM (Option Group) := do
  let some c ← bounded 4000 (commonDef ns) | return none
  -- instances count here: `[LE α]` against a relation is no gain
  let (vars, proofs) ← lambdaTelescope c.value fun xs _ => do
    return (xs.size, (← xs.filterM fun x => isProof x).size)
  if proofs > 0 then return none
  return some { members := ns, common := c, vars, score := ← c.score isLogical, share := ← c.share ns }

/-- Fewer variables and more in common is better. -/
def Group.badness (g : Group) : Int := (g.vars : Int) - g.score

/-- Enough in common to look for lemmas: something is shared, and the variables did not swallow most of it. -/
def Group.promising (g : Group) : Bool := g.score ≥ 2 && g.share ≥ 50

/-- Groups among definitions of one shape. A group is started by the best of `maxPairs` pairs. -/
partial def cluster (ns : Array Name) (skip : Name → Name → Bool) (maxPairs : Nat) : MetaM (Array Group) := do
  if ns.size < 2 then return #[]
  let mut best : Option Group := none
  let mut k := 0
  for i in [0:ns.size] do
    for j in [i + 1:ns.size] do
      if k ≥ maxPairs then break
      if skip ns[i]! ns[j]! then continue
      k := k + 1
      if let some g ← mkGroup #[ns[i]!, ns[j]!] then
        if g.promising && best.all (g.badness < ·.badness) then best := some g
  let some g := best | return #[]
  let mut g := g
  for n in ns do
    if g.members.contains n || g.members.any (skip n ·) then continue
    if let some g' ← mkGroup (g.members.push n) then
      if g'.promising && g'.vars ≤ g.vars then g := g'
  return #[g] ++ (← cluster (ns.filter (!g.members.contains ·)) skip maxPairs)

/-- Search the definitions of the modules with the given prefixes. `twins` pairs names that a tool such as
`to_additive` made from each other. -/
def runCommon (roots prefixes : Array Name) (out : System.FilePath) (twins : Std.HashMap Name Name)
    (jobs maxShape : Nat) : IO Unit := do
  let env ← importModules (roots.map fun m => { module := m }) {} (trustLevel := 1024) (loadExts := true)
  let mods := env.allImportedModuleNames
  let ctx : Core.Context := { fileName := "<common>", fileMap := default, maxHeartbeats := 0, maxRecDepth := 20000 }
  let mut ds : Array Name := #[]
  for (n, ci) in env.constants.map₁.toList do
    let some i := env.getModuleIdxFor? n | continue
    unless prefixes.any (·.isPrefixOf mods[i.toNat]!) do continue
    if isCandidate env n ci then ds := ds.push n
  ds := ds.qsort fun a b => a.toString < b.toString
  let defs := ds
  -- shapes
  let parallel {α β : Type} (xs : Array α) (f : α → MetaM β) : IO (Array β) := do
    let next ← IO.mkRef 0
    let tasks ← (List.range jobs).mapM fun _ => IO.asTask (prio := .dedicated) do
      let mut res := #[]
      repeat
        let i ← next.modifyGet fun i => (i, i + 1)
        let some x := xs[i]? | break
        try
          let (r, _) ← ((f x).run' {} {}).toIO ctx { env }
          res := res.push (i, r)
        catch _ => pure ()
      return res
    let all := (← tasks.mapM fun t => IO.ofExcept t.get).toArray.flatten
    return (all.qsort fun a b => a.1 < b.1).map (·.2)
  let shapes ← parallel defs fun n => do return (n, ← bounded 20000 (shapeOf n))
  let mut buckets : Std.HashMap String (Array Name) := {}
  for (n, s?) in shapes do
    if let some (s, size) := s? then
      if size ≥ 3 then buckets := buckets.alter s fun o => some ((o.getD #[]).push n)
  let work := (buckets.toArray.filter (·.2.size ≥ 2)).map fun (s, ns) => (s, ns.qsort fun a b => a.toString < b.toString)
  let work := work.qsort fun a b => a.2.size > b.2.size || (a.2.size == b.2.size && a.1 < b.1)
  IO.eprintln s!"{ds.size} definitions, {buckets.size} shapes, {work.size} shared by two or more"
  let isTwin (a b : Name) : Bool := twins[a]? == some b || twins[b]? == some a
  let groups ← parallel work fun (_, ns) => cluster (ns.extract 0 maxShape) isTwin 100
  let groups := groups.flatten
  IO.eprintln s!"{groups.size} groups"
  let heads := groups.foldl (init := ({} : NameSet)) fun s g => g.members.foldl (·.insert ·) s
  let (index, _) ← (lemmasAbout heads).toIO ctx { env }
  let rows ← parallel groups fun g => do
    let name := `Paclib.General
    let some links ← bounded 200000 (g.common.add name g.members) | return (none : Option Json)
    let ls ← sharedLemmas g.common name g.members (index.getD · #[]) 24 3
    let show' (e : Expr) : MetaM String := return toString (← ppExpr e)
    let twin := g.members.filterMap (twins[·]?)
    return some <| Json.mkObj [("outcome", if ls.isEmpty then "no lemma" else "kept"),
      ("members", toJson (g.members.map toString)),
      ("modules", toJson (g.members.map fun n => toString (mods[(env.getModuleIdxFor? n).get!.toNat]!))),
      ("twins", toJson (twin.map toString)),
      ("vars", g.vars), ("score", g.score), ("share", g.share),
      ("value", ← show' g.common.value),
      ("cases", toJson (← links.mapM fun l => do show' (← getConstInfo l).type)),
      ("lemmas", toJson (← ls.mapM fun l => do
        return Json.mkObj [("from", toString l.result.source), ("type", ← show' l.result.type)]))]
  let h ← IO.FS.Handle.mk out .write
  for r in rows do if let some r := r then h.putStrLn r.compress

end Paclib.Gen
