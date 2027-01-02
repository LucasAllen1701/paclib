import Paclib.Tactic.Graph
import Paclib.Tactic.English.Proof

/-!
# `paclib english`: Lean statements and proofs in English (docs/english.md)

`runStatements` reads a build, and writes what each declaration says. `runProofs` checks a file again, and writes its theorems with their proofs.
-/

namespace Paclib.English

open Lean Meta Paclib.Census

def Text.toJson (t : Text) : Json :=
  Json.mkObj [("paras", Lean.toJson (t.paras.map Doc.render)), ("items", Lean.toJson (t.items.map Doc.render))]

def missJson (s : St) : Json := Lean.toJson ((s.missing.toArray.map fun (n, k) => (toString n, k)).qsort fun a b => a.1 < b.1)

/-- Write the English of the declarations of the modules `mods`, one JSON object for each, in the order of the files. -/
def runStatements (phrases : Phrases) (mods : Array Name) (out : System.FilePath) : IO Unit := Review.withModules mods fun env => do
  let h ← IO.FS.Handle.mk out .write
  let place (m : Name) : Nat := (mods.idxOf? m).getD 0
  let found := (← Graph.written env mods).qsort fun a b => place a.1 < place b.1 || (place a.1 == place b.1 && a.2.1 < b.2.1)
  for (m, line, _, n, kind, ci) in found do
    let r ← try
        let ((t, _), s) ← ((statement ci).run { phrases }).run {}
        pure [("text", t.toJson), ("missing", missJson s)]
      catch e => pure [("error", Json.str (← e.toMessageData.toString))]
    h.putStrLn (Json.mkObj ([("name", toJson n), ("module", toJson m), ("line", toJson line), ("kind", toJson kind)] ++ r)).compress

/-- Phrases that no statement can match: for a name that Lean does not know, or with more arguments than there are. -/
def checkPhrases (phrases : Phrases) (mods : Array Name) : IO (Array String) := Review.withModules mods fun env => do
  let mut out := #[]
  for e in phrases.single.toArray.flatMap (·.2) ++ phrases.joint do
    for p in e.pats do
      let names := #[p.head] ++ p.conds.map (·.1) ++ (p.args ++ p.named.map (·.2)).flatMap Pat.heads
      for n in names do
        if !env.contains n then out := out.push (e.line, s!"line {e.line}: Lean does not know `{n}`")
      let some ci := env.find? p.head | continue
      let (args, more) ← forallTelescope ci.type fun xs t => do
        let bs ← xs.mapM (·.fvarId!.getDecl)
        -- a function type or a variable at the end can take more arguments
        return (bs, t.getAppFn.isFVar || !(← whnf t).isSort)
      let known := args.filter (·.binderInfo.isExplicit)
      if p.args.size > known.size && !more then out := out.push (e.line, s!"line {e.line}: `{p.head}` has {known.size} arguments, and not {p.args.size}")
      for (n, _) in p.named do
        if !args.any (·.userName == n) then out := out.push (e.line, s!"line {e.line}: `{p.head}` has no argument `{n}`")
  return (out.qsort fun a b => a.1 < b.1).map (·.2)

/-- Letters for the sets that a proof mentions more than once, or uses a fact for. `s` is the text, and its names are taken. -/
def lettersFor (old : Std.HashMap String String) (sets : Array NamedSet) (s : String) : Std.HashMap String String := Id.run do
  let mut out := old
  let flat := plain (s.replace "\\\"" "\"")
  let words := (flat.split fun c => !c.isAlphanum && c != '\'').toList.foldl (init := ({} : Std.HashSet String)) fun t w => t.insert w.toString
  let mut free := ["S", "T", "R", "U", "V", "W", "A", "B", "C", "D", "E"].filter fun l => !words.contains l && !words.contains l.toLower && !old.any fun _ m => m == l
  for n in sets do
    if out.contains n.key then continue
    if !n.isNeeded && n.said.foldl (fun k t => k + (flat.splitOn t).length - 1) 0 < 2 then continue
    let l :: rest := free | break
    out := out.insert n.key l
    free := rest
  return out

def inEnv {α : Type} (env : Environment) (x : MetaM α) : IO α := do
  let ctx : Core.Context := { fileName := "", fileMap := default, maxHeartbeats := 0, maxRecDepth := 10000 }
  return (← x.run'.toIO ctx { env }).1

/-- Write the theorems of a file and their proofs in English, one JSON object for each. -/
def runProofs (phrases : Phrases) (path : System.FilePath) (module : Name) (opts : Options) (out : System.FilePath) : IO Unit := do
  let h ← IO.FS.Handle.mk out .write
  let (thms, errs) ← Patterns.forTheorems path module opts fun ctx fm thm val => do
    let some (a, _) := rangeOf val | return
    let some ci := ctx.env.find? thm | return
    let mut row := [("name", toJson (privateToUserName thm)), ("module", toJson module), ("line", toJson (Census.lineOf fm a))]
    let r ← try
        let eng : Ctx := { phrases, inProof := true }
        -- the first time shows which steps the tactics find themselves, and the second time which long facts need a number
        let (_, ps) ← ((proof val).run { pat := ctx, eng }).run {}
        let found := ps.found
        let ((t0, _), s) ← inEnv ctx.env (((statement ci).run { phrases }).run {})
        -- a name of Lean in one formula is in all of them, and that can need more names
        let mut eng := { eng with named := (namesOf ps.eng).foldl (·.insert ·) (namesOf s) }
        let mut long := {}
        let mut sets := ps.eng.sets
        for _ in [0:4] do
          -- the hypotheses of the theorem have numbers too
          let given : St ← if long.isEmpty then pure {} else pure (← inEnv ctx.env (((statement ci).run { eng with used := long, inProof := false, named := {} }).run {})).2
          let (bs, ps) ← ((proof val).run { pat := ctx, eng := { eng with used := long }, found }).run { eng := given }
          let isDone := ps.long.all (long.contains ·)
          long := ps.long.fold (·.insert ·) long
          let new := namesOf ps.eng
          let letters := lettersFor eng.letters ps.eng.sets (s.names.foldl (fun t n => t ++ n.short) (t0.toJson.compress ++ (Json.arr (bs.map Block.toJson)).compress))
          if isDone && new.all (eng.named.contains ·) && letters.size == eng.letters.size then break
          eng := { eng with named := new.foldl (·.insert ·) eng.named, letters }
          sets := ps.eng.sets.foldl (fun sets n => if sets.any (·.key == n.key) then sets else sets.push n) sets
        eng := { eng with used := long }
        let ((t, done), s) ← inEnv ctx.env (((statement ci).run { eng with inProof := false, named := {} }).run {})
        let (bs, ps) ← ((proof val).run { pat := ctx, eng, found }).run { eng := s }
        let (ps', bs) := onlyUsed t.paras bs
        let t := { t with paras := ps' }
        let bs := introduced (sets.filterMap fun n => (eng.letters.get? n.key).map (·, n.long)) bs
        let (bs, _) := explained ps.eng.names done bs
        -- what each lemma in the proof says
        let uses ← ps.uses.filterMapM fun n => do
          let some c := ctx.env.find? n | return none
          let t? ← try some <$> inEnv ctx.env (do return (← ((statement c).run { phrases }).run' {}).1) catch _ => pure none
          return some (Json.mkObj ([("name", toJson (shortName n))] ++ (match t? with | some t => [("text", t.toJson)] | none => [])))
        -- what the names in formulas stand for
        let names := (namesOf ps.eng).toList.filterMap fun n => do
          let m ← ps.eng.names.foldl (fun m? k => if k.name == n && m?.all (fun (m : Named) => k.short.length < m.short.length) then some k else m?) none
          return Json.mkObj [("name", toJson (shortName n)), ("formula", toJson (math m.short).render), ("text", toJson m.long.render)]
        pure [("text", t.toJson), ("proof", Json.arr (bs.map Block.toJson)), ("uses", Json.arr uses), ("names", Json.arr names.toArray), ("missing", missJson ps.eng), ("inLean", toJson ps.inLean), ("failed", toJson ps.failed)]
      catch e => pure [("error", Json.str (toString e))]
    row := row ++ r
    h.putStrLn (Json.mkObj row).compress
  h.putStrLn (Json.mkObj [("module", toJson (toString module)), ("theorems", toJson thms), ("errors", toJson errs)]).compress

end Paclib.English
