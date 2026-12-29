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
        let (t, s) ← ((statement ci).run { phrases }).run {}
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
        let (_, ps) ← ((proof val).run { pat := ctx, eng, found }).run {}
        let eng := { eng with used := ps.long }
        let (t, s) ← inEnv ctx.env (((statement ci).run { eng with inProof := false }).run {})
        let (bs, ps) ← ((proof val).run { pat := ctx, eng, found }).run { eng := s }
        -- what each lemma in the proof says
        let uses ← ps.uses.filterMapM fun n => do
          let some c := ctx.env.find? n | return none
          let t? ← try some <$> inEnv ctx.env (((statement c).run { phrases }).run' {}) catch _ => pure none
          return some (Json.mkObj ([("name", toJson (shortName n))] ++ (match t? with | some t => [("text", t.toJson)] | none => [])))
        pure [("text", t.toJson), ("proof", Json.arr (bs.map Block.toJson)), ("uses", Json.arr uses), ("missing", missJson ps.eng), ("inLean", toJson ps.inLean), ("failed", toJson ps.failed)]
      catch e => pure [("error", Json.str (toString e))]
    row := row ++ r
    h.putStrLn (Json.mkObj row).compress
  h.putStrLn (Json.mkObj [("module", toJson (toString module)), ("theorems", toJson thms), ("errors", toJson errs)]).compress

end Paclib.English
