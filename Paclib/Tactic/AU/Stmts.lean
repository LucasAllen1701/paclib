import Paclib.Tactic.AU.Same

/-!
# `paclib stmts`: theorem statements read from built modules (A5)

`paclib same --all` elaborates each file again, to see the `have` steps inside proofs. For a large
outside library that is as slow as building it a second time. This command reads only the
statements of the theorems, from the `.olean` files of a build, in one process: it imports the given
modules and lists every theorem of the modules whose names start with a prefix. Each statement gets
the key that `paclib same` gives it (the canonical statement of `Paclib.AU.canonical`, with names
erased), so the output joins with `same`'s output in `scripts/au/a5/cross.py`. Steps are not listed.

The output has one file per module, in `same`'s format, with only what `cross.py` reads. Printing a
statement as source that elaborates back is slow, so by default only the display form is printed;
with `--print FILE` (one key per line), only those keys are printed, as source and for display.
-/

namespace Paclib.AU

open Lean Meta

/-- An auxiliary theorem that Lean or a tactic made (equation lemmas, `proof_1`, injectivity of
constructors, …). A `private` theorem is not one: it is judged by the name its author wrote. -/
def auxTheorem (env : Environment) (n : Name) : Bool :=
  let numbered (s pre : String) : Bool :=
    s.startsWith pre && (s.drop pre.length).toString.all Char.isDigit && s.length > pre.length
  let u := (privateToUserName? n).getD n
  u.isInternal || u.hasMacroScopes ||
    match u with
    | .str _ s => numbered s "eq_" || s == "eq_def" || s == "congr_simp" || numbered s "proof_" ||
        numbered s "match_" ||
        ((s == "inj" || s == "injEq" || s == "sizeOf_spec") &&
          (env.find? n.getPrefix |>.any (·.isCtor)))
    | _ => false

/-- The statements of the theorems of one module, grouped by key, as `same --all` writes them. -/
def moduleStmts (env : Environment) (thms : Array Name) (print : Option (Std.HashSet String)) :
    MetaM Json := do
  let mut byKey : Std.HashMap String (Json × Array Json) := {}
  let mut order : Array String := #[]
  let mut skipped := 0
  for n in thms do
    let some ci := env.find? n | continue
    let r ← budgeted do
      let t ← instantiateMVars ci.type
      let s ← forallTelescope t fun xs body => do
        let (_, _, _, s) ← canonical xs body
        return s
      if s.hasFVar || s.hasMVar then return none
      return some s
    let some (some s) := r | skipped := skipped + 1; continue
    let k := stmtKey s
    let member := Json.mkObj [("decl", toJson n.toString), ("kind", toJson "theorem"),
      ("step", toJson ""), ("size", toJson (0 : Nat))]
    match byKey[k]? with
    | some (g, ms) => byKey := byKey.insert k (g, ms.push member)
    | none =>
      let stmt := renameBinders s
      -- source text that elaborates back (slow: it re-elaborates) only for the keys asked for
      let src ← if print.any (·.contains k) then
          pure (← budgeted (withLCtx {} {} <| withScope (.anonymous, []) <|
            ppSrc stmt (asType := true))).join
        else pure none
      let disp ← if print.isNone || src.isSome then pure ((← budgeted (ppClosed stmt)).getD "")
        else pure ""
      let mods := s.getUsedConstants.filterMap fun c => (moduleOf env c).map toString
      let g := Json.mkObj [("key", toJson k),
        ("sourceRoot", match src with | some t => toJson t | none => Json.null),
        ("source", match src with | some t => toJson t | none => Json.null),
        ("display", toJson (ProofAU.tk disp 3000)), ("names", Json.arr #[]),
        ("mods", toJson mods.toList.eraseDups), ("own", Json.arr #[])]
      byKey := byKey.insert k (g, #[member])
      order := order.push k
  let groups := order.filterMap fun k => byKey[k]?.map fun (g, ms) => g.setObjVal! "members" (Json.arr ms)
  return Json.mkObj [
    ("statements", Json.mkObj [("theorem", toJson thms.size), ("step", toJson (0 : Nat)),
                               ("aliases", toJson (0 : Nat)), ("outOfTime", toJson skipped)]),
    ("groups", Json.arr groups), ("instances", toJson thms.size)]

/-- Import `roots` and write `out/MODULE.json` for every imported module whose name starts with one
of `prefixes`. -/
def runStmts (roots : Array Name) (prefixes : Array Name) (out : System.FilePath)
    (print : Option System.FilePath := none) : IO Unit := do
  let print ← match print with
    | some f => pure (some (Std.HashSet.ofList ((← IO.FS.lines f).toList.map (·.trimAscii.copy))))
    | none => pure none
  let env ← importModules (roots.map fun m => { module := m }) {} (trustLevel := 1024)
    (loadExts := true)
  let mods := env.allImportedModuleNames
  let mut thms : Std.HashMap Nat (Array Name) := {}
  for (n, ci) in env.constants.map₁.toList do
    unless ci.isTheorem do continue
    let some i := env.getModuleIdxFor? n | continue
    let m := mods[i.toNat]!
    unless prefixes.any (·.isPrefixOf m) do continue
    if auxTheorem env n then continue
    thms := thms.insert i.toNat ((thms.getD i.toNat #[]).push n)
  IO.FS.createDirAll out
  let coreCtx : Core.Context := { fileName := "<stmts>", fileMap := default,
                                  maxHeartbeats := 200000 * 1000, maxRecDepth := 20000 }
  let mut done := 0
  for (i, ns) in thms.toList do
    let ns := ns.qsort (·.toString < ·.toString)
    let (j, _) ← ((moduleStmts env ns print).run' {} {}).toIO coreCtx { env }
    IO.FS.writeFile (out / s!"{mods[i]!}.json") j.compress
    done := done + 1
    if done % 100 == 0 then IO.println s!"{done}/{thms.size} modules"
  IO.println s!"done: {thms.size} modules"

end Paclib.AU
