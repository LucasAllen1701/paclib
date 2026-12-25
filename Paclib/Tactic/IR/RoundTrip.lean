import Paclib.Tactic.IR.ToSyntax

/-!
# Round trip: IR → Lean syntax → elaborate → kernel check

SPEC §5.2: an IR term is only trusted after a successful round trip. Two variants are measured:

* **syntax**: the `Syntax` tree built from the IR is elaborated directly;
* **text**: the syntax is pretty-printed to a string, parsed again and then elaborated. This is
  what writing a rewritten proof back to a file needs.

In both cases the elaborated term must be free of metavariables and `sorry`, and the kernel must
accept it as a proof of the original statement.
-/

namespace Paclib

open Lean Elab Meta Term

structure RTResult where
  ok : Bool
  /-- Where it failed: `print`, `parse`, `elab`, `mvars`, `kernel`, or `ok`. -/
  stage : String
  error : String := ""
  /-- Did re-elaboration reproduce the original proof term exactly? -/
  identical : Bool := false
  deriving Inhabited

def RTResult.toJson (r : RTResult) : Json :=
  Json.mkObj [("ok", r.ok), ("stage", r.stage), ("error", r.error), ("identical", r.identical)]

/-- Print IR to source text (term mode, `by` only for tactic leaves). -/
def IR.toText (ir : IR) (width : Nat := 100) : MetaM String := do
  let stx ← ir.toSyntax
  let fmt ← PrettyPrinter.ppTerm stx
  return fmt.pretty width

private def truncate (s : String) (n : Nat := 600) : String :=
  if s.length ≤ n then s else (s.take n).toString ++ "…"

/-- Elaborate `stx` against `type`, then kernel-check it. -/
def checkSyntax (stx : Term) (type : Expr) (levelParams : List Name) (original : Expr) :
    TermElabM RTResult := do
  let msgsBefore := (← Core.getMessageLog)
  Core.resetMessageLog
  let res ← try
      let e ← withoutErrToSorry do
        let e ← elabTermEnsuringType stx type
        synthesizeSyntheticMVarsNoPostponing
        instantiateMVars e
      let msgs ← Core.getMessageLog
      if msgs.hasErrors then
        let errs ← msgs.toList.filter (·.severity == .error) |>.mapM (·.toString)
        pure { ok := false, stage := "elab", error := truncate (String.intercalate "\n" errs) }
      else if e.hasMVar || e.hasLevelMVar then
        pure { ok := false, stage := "mvars", error := truncate (toString (← ppExpr e)) }
      else if e.hasSorry then
        pure { ok := false, stage := "elab", error := "elaborated to sorry" }
      else
        let decl := Declaration.thmDecl
          { name := `_paclib_roundtrip, levelParams, type, value := e }
        match (← getEnv).addDeclCore 0 (maxRecDepth.get (← getOptions)).toUSize decl none with
        | .ok _ => pure { ok := true, stage := "ok", identical := e == original }
        | .error ex =>
          pure { ok := false, stage := "kernel",
                 error := truncate (toString (← (ex.toMessageData (← getOptions)).toString)) }
    catch ex =>
      pure { ok := false, stage := "elab", error := truncate (← ex.toMessageData.toString) }
  Core.setMessageLog msgsBefore
  return res

/-- Round-trip an IR term in both variants. Returns `(syntax, text, printedText)`. -/
def roundTrip (ir : IR) (type : Expr) (levelParams : List Name) (original : Expr)
    (opts : PrintOptions := {}) : TermElabM (RTResult × RTResult × String) := do
  let stx ← try ir.toSyntax opts
    catch ex =>
      let r : RTResult := { ok := false, stage := "print", error := truncate (← ex.toMessageData.toString) }
      return (r, r, "")
  let rSyn ← checkSyntax stx type levelParams original
  let text ← try pure ((← PrettyPrinter.ppTerm stx).pretty 100)
    catch ex =>
      return (rSyn, { ok := false, stage := "print", error := truncate (← ex.toMessageData.toString) }, "")
  let rTxt ← match Parser.runParserCategory (← getEnv) `term text with
    | .error e => pure { ok := false, stage := "parse", error := truncate s!"{e}\n{text}" }
    | .ok stx2 => checkSyntax ⟨stx2⟩ type levelParams original
  return (rSyn, rTxt, text)

end Paclib
