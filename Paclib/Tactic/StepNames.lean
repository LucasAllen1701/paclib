import Paclib.Tactic.HForm
import Paclib.Tactic.Naming.Rank

/-!
# `paclib steps`: name the steps of a proof with the naming tool (SPEC §6.3)

A step `have h1 : 0 < a ^ n := …` becomes `have h_pow_pos : 0 < a ^ n := …`, and so does every use of it. The name is `h_` and the naming
tool's name for the step's statement (`Paclib.Naming.stepName?`), so equal statements get equal names in every proof. The `h_` keeps the step from
hiding a lemma of the library: a step called `pow_pos` would hide Mathlib's `pow_pos` for the rest of the proof.

Only the steps at the top of a proof are named, which in H-form is all of them. Unless `all` is set, a step whose name a person may have chosen is
left alone, so a name that somebody changed stays changed. `scripts/hform/run.py` runs this after the H-formalizer, and keeps a renamed proof
only if its file still compiles.
-/

namespace Paclib.StepNames

open Lean Meta Elab Paclib.Census Paclib.HForm

/-- A name that says nothing: `h`, `h1`, `h₂`, `h'`, `this`, and those that the H-formalizer makes (`s_1`, `ex`, `c_2`). -/
def placeholder (n : String) : Bool :=
  let stem := String.ofList (n.toList.reverse.dropWhile fun c => c.isDigit || c == '_' || c == '\'' || ('₀' ≤ c && c ≤ '₉')).reverse
  ["h", "H", "s", "c", "ex", "this"].contains stem

/-- The identifiers in `stx` that can stand for a hypothesis: not the field in `e.left`, the constructor in `.left`, the label in
`(left := e)`, or the case and its variables in `| succ k ih => …`. -/
partial def idents (stx : Syntax) (acc : Array Syntax := #[]) : Array Syntax :=
  match stx with
  | .ident .. => acc.push stx
  | .node _ k args =>
    if k == ``Lean.Parser.Term.dotIdent || k == ``Lean.Parser.Tactic.inductionAltLHS then acc
    else if k == ``Lean.Parser.Term.proj then idents args[0]! acc
    else if k == ``Lean.Parser.Term.namedArgument || k == ``Lean.Parser.Term.structInstLVal then
      (args.extract 2 args.size).foldl (fun a s => idents s a) acc
    else args.foldl (fun a s => idents s a) acc
  | _ => acc

/-- Where `stx` names the hypothesis `old`: `old` itself, or the start of `old.symm`. -/
def usesOf (src : String) (old : String) (stx : Syntax) : Array (Nat × Nat) :=
  (idents stx).filterMap fun i => do
    let (a, b) ← rangeOf i
    let t := slice src a b
    guard (t == old || t.startsWith (old ++ "."))
    return (a, a + old.utf8ByteSize)

/-- The new text of one proof, and the steps that got a new name. -/
def oneTheorem (src : String) (thm : Name) (nodes : Array (ContextInfo × Info)) (rctx : ContextInfo) (root : TacticInfo)
    (all : Bool) : IO Json := do
  let ctx := { rctx with mctx := root.mctxAfter }
  -- the first goal inside a range, and every name in a context of this proof
  let mut taken : Std.HashSet String := {}
  let mut tacs : Array (Nat × Nat × TacticInfo) := #[]
  for (c, i) in nodes do
    let .ofTacticInfo ti := i | continue
    if c.parentDecl? != some thm then continue
    let some (a, b) := rangeOf ti.stx | continue
    tacs := tacs.push (a, b, ti)
    for g in ti.goalsBefore do
      if let some d := root.mctxAfter.findDecl? g then
        for x in d.lctx do taken := taken.insert x.userName.eraseMacroScopes.toString
  let items := mainSeq root.stx
  let goal? := (root.goalsBefore.head?.bind root.mctxAfter.findDecl?).map (·.type)
  let mut edits : Array ((Nat × Nat) × String) := #[]
  let mut steps : Array Json := #[]
  for h : i in [0:items.size] do
    let it := items[i]
    let some (a, b) := rangeOf it | continue
    let t := slice src a b
    if firstWord t != "have" || unpacks src it then continue
    let rest := t.toList.drop 4
    let gap := (rest.takeWhile (·.isWhitespace)).length
    let word := String.ofList ((rest.drop gap).takeWhile fun c => !(c.isWhitespace || "(){}[]:⦃⦄".toList.contains c))
    let old := if word.isEmpty then "this" else word
    -- the hypothesis that the step adds
    let some (_, _, ti) := tacs.find? fun (x, y, ti) => x == a && y == b && !ti.goalsBefore.isEmpty && !ti.goalsAfter.isEmpty | continue
    let some d0 := root.mctxAfter.findDecl? ti.goalsBefore.head! | continue
    let some d1 := root.mctxAfter.findDecl? ti.goalsAfter.head! | continue
    let some x := d1.lctx.foldl (fun acc x => if d0.lctx.contains x.fvarId then acc else some x) none | continue
    if !all && !placeholder old then
      steps := steps.push (Json.mkObj [("old", toJson old), ("new", Json.null), ("why", "the name may be a person's choice")]); continue
    let new? ← try ctx.runMetaM {} <| withLCtx d1.lctx d1.localInstances do
        let ty ← instantiateMVars x.type
        if !(← isProp ty) then return none
        let isTaken := fun n => n != old && taken.contains n
        -- a case of the goal is named after its hypotheses, everything else after what it says
        if let some goal := goal? then
          if let some n ← Naming.caseName? ty goal isTaken then return some n
        Naming.stepName? ty isTaken
      catch _ => pure none
    let some new := new? | steps := steps.push (Json.mkObj [("old", toJson old), ("new", Json.null), ("why", "no name, or too long")]); continue
    taken := taken.insert new
    if new == old then continue
    steps := steps.push (Json.mkObj [("old", toJson old), ("new", toJson new)])
    let at_ := a + (String.ofList (t.toList.take (4 + gap))).utf8ByteSize
    edits := edits.push (if word.isEmpty then ((a + 4, a + 4), " " ++ new) else ((at_, at_ + old.utf8ByteSize), new))
    -- the uses, up to a later step of the same name (whose own proof may still use this one)
    for later in items.extract (i + 1) items.size do
      let us := usesOf src old later
      let lt := ((rangeOf later).map fun (a, b) => slice src a b).getD ""
      let r := trimS (String.ofList (lt.toList.drop 4))
      let again := firstWord lt == "have" &&
        (if old == "this" then r.startsWith ":" else (r.startsWith old && !((r.toList.drop old.length).head?.any StepText.isIdChar) && us.size > 0))
      -- the first of them is then the later step's own name
      edits := edits ++ ((if again && old != "this" then us.extract 1 us.size else us).map (·, new))
      if again then break
  let (a, b) := (rangeOf root.stx).getD (0, 0)
  let mut out := ""
  let mut pos := a
  for ((x, y), n) in edits.qsort (fun p q => p.1.1 < q.1.1) do
    if x < pos then continue
    out := out ++ slice src pos x ++ n
    pos := y
  out := out ++ slice src pos b
  return Json.mkObj [("theorem", toJson (toString thm)), ("start", toJson a), ("end", toJson b), ("text", toJson out),
    ("changed", toJson (!edits.isEmpty)), ("steps", Json.arr steps)]

/-- Name the steps of the theorems in a file. -/
def run (path : System.FilePath) (module : Name) (opts : Options) (only : Std.HashSet String) (all : Bool) : IO Json := do
  let src ← IO.FS.readFile path
  let out ← eachTheorem path module opts only fun thm nodes rctx root => oneTheorem src thm nodes rctx root all
  return Json.mkObj [("module", toString module), ("theorems", Json.arr out)]

end Paclib.StepNames
