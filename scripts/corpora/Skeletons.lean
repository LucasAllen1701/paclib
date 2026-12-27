import Lean

/-!
# Definitions of a corpus that differ only in their constants

usage: lean --run scripts/corpora/Skeletons.lean OUT.jsonl PREFIX[,PREFIX…] MODULE...

Run as `Links.lean`. If two definitions become equal when their constants are replaced by variables, then the
definition with the variables generalizes both. This finds such groups by their *skeleton*: the body of the definition,
without implicit and instance arguments, where the constants are numbered in order of first use and the variables too. For a structure or
an inductive type, the bodies are the types of its constructors.

The same skeleton is necessary for this and not sufficient, since types are not compared. The groups are candidates to read.
One line is written per skeleton with at least two definitions; `constants` lists what stands at each number, per member.
-/

open Lean Meta

namespace Corpora

def libRoots : List Name :=
  [`Init, `Std, `Lean, `Mathlib, `Batteries, `Aesop, `Qq, `Plausible, `ProofWidgets, `ImportGraph, `LeanSearchClient]

structure St where
  consts : Array Name := #[]
  vars : Array FVarId := #[]
  size : Nat := 0
deriving Inhabited

abbrev M := StateRefT St MetaM

def number [BEq α] (xs : Array α) (x : α) : Nat × Array α :=
  match xs.findIdx? (· == x) with
  | some i => (i, xs)
  | none => (xs.size, xs.push x)

/-- The skeleton of a term as text. `self` is the inductive type whose constructor is read. -/
partial def skel (self : Name) (e : Expr) : M String := do
  modify fun s => { s with size := s.size + 1 }
  match e with
  | .mdata _ e => skel self e
  | .fvar x => do
    let (i, xs) := number (← get).vars x
    modify ({ · with vars := xs })
    return s!"x{i}"
  | .const n _ => do
    if n == self then return "self"
    let (i, cs) := number (← get).consts n
    modify ({ · with consts := cs })
    return s!"c{i}"
  | .lit l => return match l with | .natVal n => s!"{n}" | .strVal s => s.quote
  | .sort _ => return "S"
  | .lam n t b _ => withLocalDeclD n t fun x => do return s!"(fun {← skel self t} {← skel self (b.instantiate1 x)})"
  | .forallE n t b _ => withLocalDeclD n t fun x => do return s!"(all {← skel self t} {← skel self (b.instantiate1 x)})"
  | .letE _ _ v b _ => skel self (b.instantiate1 v)
  | .proj S i e => do return s!"(proj{i} {← skel self (.const S [])} {← skel self e})"
  | .app .. => do
    let f := e.getAppFn
    let args := e.getAppArgs
    -- a numeral counts as a constant
    if e.isAppOfArity ``OfNat.ofNat 3 then
      if let .lit (.natVal n) := args[1]! then return ← skel self (.const (.num `numeral n) [])
    let info ← try (some <$> getFunInfoNArgs f args.size) catch _ => pure none
    let mut out := s!"({← skel self f}"
    for i in [0:args.size] do
      let explicit : Bool := match info with
        | some info => (info.paramInfo[i]?.map (·.binderInfo.isExplicit)).getD true
        | none => true
      if explicit then
        unless ← (try Meta.isProof args[i]! catch _ => pure false) do out := s!"{out} {← skel self args[i]!}"
    return out ++ ")"
  | _ => return "?"

/-- Constants that Lean makes when it compiles a match or a recursion: such bodies are not compared. -/
def compiled (n : Name) : Bool :=
  n.isInternal || n.components.any fun c => match c with
    | .str _ s => s.startsWith "match_" || s == "brecOn" || s == "rec" || s == "recOn" || s == "casesOn" || s == "fix"
    | _ => false

def skeleton (n : Name) (ci : ConstantInfo) : MetaM (Option (String × St)) := do
  let act : M (Option String) := do
    match ci with
    | .defnInfo v => lambdaTelescope v.value fun _ b => some <$> skel .anonymous b
    | .inductInfo v => do
        let mut out := ""
        for c in v.ctors do
          let c ← getConstInfo c
          out := out ++ (← forallBoundedTelescope c.type (some v.numParams) fun _ b => skel n b) ++ ";"
        return some out
    | _ => return none
  let (r, s) ← act.run {}
  let some r := r | return none
  if s.consts.any compiled then return none
  return some (r, s)

def run (out : System.FilePath) (prefixes : List Name) (roots : Array Name) : IO Unit := do
  let env ← importModules (roots.map fun m => { module := m }) {} (trustLevel := 1024) (loadExts := true)
  let mods := env.allImportedModuleNames
  let mut ds := #[]
  for (n, ci) in env.constants.map₁.toList do
    if n.isInternalDetail || n.hasMacroScopes then continue
    unless ci matches .defnInfo _ | .inductInfo _ do continue
    if (env.getProjectionFnInfo? n).isSome || (declRangeExt.find? (level := .server) env n).isNone then continue
    let some i := env.getModuleIdxFor? n | continue
    if prefixes.any (·.isPrefixOf mods[i.toNat]!) then ds := ds.push (n, ci, mods[i.toNat]!)
  let ctx : Core.Context := { fileName := "", fileMap := default, maxHeartbeats := 200000000, maxRecDepth := 8000 }
  let mut groups : Std.HashMap String (Array (Name × Name × St)) := {}
  let mut skipped := 0
  for (n, ci, m) in ds do
    let r ← try some <$> ((skeleton n ci).run' {}).toIO ctx { env } catch _ => pure none
    match r with
    | some (some (k, s), _) => groups := groups.alter k fun o => some ((o.getD #[]).push (n, m, s))
    | _ => skipped := skipped + 1
  let h ← IO.FS.Handle.mk out .write
  let mut g := 0
  for (k, ms) in groups.toList do
    if ms.size < 2 then continue
    g := g + 1
    h.putStrLn <| Json.compress <| Json.mkObj [("skeleton", toJson k), ("size", toJson ms[0]!.2.2.size),
      ("members", Json.arr <| ms.map fun (n, m, s) => Json.mkObj [("name", toJson (toString ((privateToUserName? n).getD n))),
        ("module", toJson (toString m)), ("constants", toJson (s.consts.map toString))])]
  IO.println s!"{ds.size} definitions and types, {skipped} not compared (match or recursion), {g} groups"

end Corpora

unsafe def main (args : List String) : IO UInt32 := do
  let out :: prefixes :: roots := args | IO.eprintln "usage: Skeletons.lean OUT.jsonl PREFIX[,PREFIX…] MODULE..."; return 1
  enableInitializersExecution
  initSearchPath (← findSysroot)
  Corpora.run out ((prefixes.splitOn ",").map String.toName) (roots.toArray.map String.toName)
  return 0
