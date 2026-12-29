import Paclib.Tactic.Review

/-!
# `paclib graph`: which results of the library use which

The command reads a build and writes one line of JSON for each declaration that a person wrote: its name, its kind, its place, its
docstring, and the declarations of the same library that its statement and the rest of it use directly. `scripts/graph/run.py` puts them in
layers and draws them (docs/graph.md).

Lean makes many declarations on the side, and a proof can use those too. They are not in the graph. What a proof uses through one of them
counts as follows:

* a constructor, a recursor, a projection, an equation such as `foo.eq_1`, or the form of a lemma that `simp` keeps counts as the
  declaration that it belongs to;
* a piece that Lean cut out of a proof or a definition, such as `foo._proof_1`, counts as what it uses itself. Lean uses such a piece again in
  other declarations when the statement is the same, so its name does not say much.
-/

namespace Paclib.Graph

open Lean Meta

/-- Is this a piece that Lean cut out of a declaration? -/
def isPiece : Name → Bool
  | .str _ s => ["_proof_", "match_", "_match_", "_auxLemma", "_aux_"].any (s.startsWith ·)
  | .num p _ => isPiece p
  | .anonymous => false

/-- The first of `n`, its prefix, the prefix of that, … that is in `nodes`. -/
def ownerOf (nodes : Std.HashSet Name) : Name → Option Name
  | .anonymous => none
  | n@(.str p _) | n@(.num p _) => if nodes.contains n then some n else ownerOf nodes p

/-- The type of a constant and its value, or the types of its constructors. -/
def partsOf (env : Environment) (ci : ConstantInfo) : Expr × Array Expr :=
  (ci.type, match ci with
    | .inductInfo v => (v.ctors.filterMap (env.find? ·)).toArray.map (·.type)
    | _ => (ci.value? (allowOpaque := true)).toArray)

/-- The members of `nodes` that the expressions use, without `self`. -/
partial def usesOf (env : Environment) (lib : Array Name) (nodes : Std.HashSet Name) (self : Name) (es : Array Expr) : Array Name :=
  (go (es.flatMap (·.getUsedConstants)).toList {} #[]).qsort Name.lt
where
  go : List Name → Std.HashSet Name → Array Name → Array Name
    | [], _, out => out
    | c :: todo, seen, out =>
      if seen.contains c || !Review.inModules env lib c then go todo seen out else
      let seen := seen.insert c
      let owner := if isPiece c then none else ownerOf nodes c
      match owner with
      | some o =>
        if o != self then go todo (seen.insert o) (if out.contains o then out else out.push o)
        else if c == self then go todo seen out
        else inside c todo seen out
      | none => inside c todo seen out
  /-- Go on with what `c` itself uses. -/
  inside (c : Name) (todo : List Name) (seen : Std.HashSet Name) (out : Array Name) : Array Name :=
    match env.find? c with
    | some ci => let (t, vs) := partsOf env ci; go (((vs.push t).flatMap (·.getUsedConstants)).toList ++ todo) seen out
    | none => go todo seen out

/-- The declarations of the modules `mods` that a person wrote: module, first and last line, name, kind. -/
def written (env : Environment) (mods : Array Name) : MetaM (Array (Name × Nat × Nat × Name × String × ConstantInfo)) := do
  let mut found := #[]
  for m in mods do
    let some i := env.getModuleIdx? m | throwError "{m} is not in the build"
    for n in env.header.moduleData[i.toNat]!.constNames do
      let some ci := env.find? n | continue
      let some kind := Review.kindOf env n ci | continue
      let some r := declRangeExt.find? env n | continue
      found := found.push (m, r.range.pos.line, r.range.endPos.line, n, kind, ci)
  return found

/-- Write the declarations of the modules `mods`, one JSON object per line. -/
def runGraph (mods : Array Name) (out : System.FilePath) : IO Unit := Review.withModules mods fun env => do
  let found ← written env mods
  let nodes : Std.HashSet Name := found.foldl (fun s (_, _, _, n, _, _) => s.insert n) {}
  let h ← IO.FS.Handle.mk out .write
  for (m, line, last, n, kind, ci) in found do
    let (t, vs) := partsOf env ci
    let stmt := usesOf env mods nodes n #[t]
    -- types that are defined together mention each other, and neither comes first
    let together := match ci with | .inductInfo v => v.all | _ => []
    let all := (usesOf env mods nodes n (vs.push t)).filter (!together.contains ·)
    h.putStrLn <| Json.compress <| Json.mkObj [("name", toJson n), ("kind", toJson kind), ("module", toJson m),
      ("line", toJson line), ("end", toJson last), ("doc", toJson (← findDocString? env n)), ("statement", toJson stmt),
      ("rest", toJson (all.filter (!stmt.contains ·)))]

end Paclib.Graph
