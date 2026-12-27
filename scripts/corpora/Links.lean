import Lean

/-!
# Which definitions and lemmas of a corpus do its proofs share?

usage: lean --run scripts/corpora/Links.lean OUT.jsonl PREFIX[,PREFIX…] MODULE...

Run with `LEAN_PATH` set to the build of the corpus (and its Mathlib), with the corpus's Lean version.
It imports the given modules, and writes one line per definition and theorem in the modules whose names start with
one of the prefixes:

* `kind`: `theorem`, `def` (with `abbrev`s and instances), or `type` (structures, classes, inductive types);
* `lib`: the statement (for a definition also its value) mentions nothing outside Lean and Mathlib;
* `needs`: for a theorem, the corpus's own constants that its proof mentions; for a definition, those of its value;
* `users`, `userModules`: how many other declarations of the corpus mention it, and in how many modules.

What Lean makes on its own (`proof_1`, `match_1`, equation lemmas, recursors) counts as part of the declaration
that it belongs to.
-/

open Lean

namespace Corpora

def libRoots : List Name :=
  [`Init, `Std, `Lean, `Mathlib, `Batteries, `Aesop, `Qq, `Plausible, `ProofWidgets, `ImportGraph, `LeanSearchClient]

structure Decl where
  kind : String
  module : Name
  typeUses : NameSet := {}
  valueUses : NameSet := {}

/-- The name an author wrote is the longest prefix of `n` (without `private`) that is a declaration of the source: it has
a position, or it is an inductive type. -/
partial def owner (env : Environment) (ranges : NameSet) (n : Name) : Name :=
  if n.isAnonymous then n
  else if ranges.contains n then n
  else match n with
    | .str p _ | .num p _ => owner env ranges p
    | .anonymous => n

def run (out : System.FilePath) (prefixes : List Name) (roots : Array Name) : IO Unit := do
  let env ← importModules (roots.map fun m => { module := m }) {} (trustLevel := 1024) (loadExts := true)
  let mods := env.allImportedModuleNames
  let modOf (n : Name) : Option Name := (env.getModuleIdxFor? n).map fun i => mods[i.toNat]!
  let isLib (n : Name) : Bool := (modOf n).any fun m => libRoots.contains m.getRoot
  let mut ours : Array (Name × ConstantInfo × Name) := #[]
  for (n, ci) in env.constants.map₁.toList do
    let some m := modOf n | continue
    if prefixes.any (·.isPrefixOf m) then ours := ours.push (n, ci, m)
  -- declarations with a position in the source; constructors, fields and recursors belong to their type
  let mut ranges : NameSet := {}
  for (n, ci, _) in ours do
    if ci.isCtor || (env.getProjectionFnInfo? n).isSome then continue
    if let .recInfo _ := ci then continue
    if (declRangeExt.find? (level := .server) env n).isSome then ranges := ranges.insert n
  let mut decls : NameMap Decl := {}
  for (n, ci, m) in ours do
    let o := owner env ranges n
    if o.isAnonymous then continue
    let mut d := (decls.find? o).getD { kind := "", module := m }
    if n == o then
      let kind := if ci.isTheorem then "theorem" else if ci.isInductive then "type" else "def"
      d := { d with kind }
    let ty := ci.type.getUsedConstantsAsSet
    let val := match ci.value? (allowOpaque := true) with
      | some v => v.getUsedConstantsAsSet
      | none => {}
    if n == o || ci.isCtor then d := { d with typeUses := ty.foldl (·.insert ·) d.typeUses }
    else d := { d with valueUses := ty.foldl (·.insert ·) d.valueUses }
    d := { d with valueUses := val.foldl (·.insert ·) d.valueUses }
    decls := decls.insert o d
  -- who mentions whom
  let mut users : NameMap (Nat × NameSet) := {}
  for (n, d) in decls do
    let mut seen : NameSet := {}
    for c in d.typeUses.toList ++ d.valueUses.toList do
      if isLib c then continue
      let o := owner env ranges c
      if o == n || o.isAnonymous || seen.contains o then continue
      seen := seen.insert o
      let (k, ms) := (users.find? o).getD (0, {})
      users := users.insert o (k + 1, ms.insert d.module)
  let own (n : Name) (s : NameSet) : Array String := Id.run do
    let mut r : NameSet := {}
    for c in s do
      unless isLib c do
        let o := owner env ranges c
        unless o == n || o.isAnonymous do r := r.insert o
    return r.toArray.map toString
  let h ← IO.FS.Handle.mk out .write
  for (n, d) in decls do
    if d.kind == "" then continue
    let line := match declRangeExt.find? (level := .server) env n with
      | some r => r.range.pos.line
      | none => 0
    let (k, ms) := (users.find? n).getD (0, {})
    let ownType := own n d.typeUses
    let ownValue := own n d.valueUses
    let lib := ownType.isEmpty && (d.kind == "theorem" || ownValue.isEmpty)
    h.putStrLn <| Json.compress <| Json.mkObj [("name", toJson (toString ((privateToUserName? n).getD n))),
      ("private", toJson (isPrivateName n)), ("kind", toJson d.kind), ("module", toJson (toString d.module)),
      ("line", toJson line), ("lib", toJson lib), ("types", toJson ownType), ("needs", toJson ownValue),
      ("users", toJson k), ("userModules", toJson (ms.toArray.map toString)),
      ("instance", toJson (Meta.isInstanceCore env n))]
  IO.println s!"{decls.toList.length} declarations"

end Corpora

unsafe def main (args : List String) : IO UInt32 := do
  let out :: prefixes :: roots := args | IO.eprintln "usage: Links.lean OUT.jsonl PREFIX[,PREFIX…] MODULE..."; return 1
  enableInitializersExecution
  initSearchPath (← findSysroot)
  Corpora.run out ((prefixes.splitOn ",").map String.toName) (roots.toArray.map String.toName)
  return 0
