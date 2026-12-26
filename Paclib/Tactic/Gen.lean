import Paclib.Tactic.Gen.Decl

/-!
# `#generalize` and `generalize_decl`

```
#generalize Set.Ioo_subset_Icc_self over Set.Icc
generalize_decl mono_gen := mono over (· + · : ℕ → ℕ → ℕ)
```

`#generalize d over t₁, t₂` shows what the declaration `d` says with each `tᵢ` replaced by a variable.
A `tᵢ` is a constant or a term with holes. If `d` has different terms that fit it, such as `+` on two
types, each gets a variable of its own. `(name := t)` names the variable. The function of a bundled
map is written `⇑f`.

* If `d` is a theorem, the properties of the `tᵢ` that its proof uses become hypotheses.
* If `d` is a definition, the old one is the new one at the `tᵢ`, by `rfl`.

`generalize_decl new := d over …` adds the general declaration to the file, and for a definition also
the equation `new.eq_old`. In both, the kernel checks the general declaration and the old one as
an instance of it. If a type is replaced, the general
declaration asks for the weakest classes on it that the proof can do with. If operations on the type are
replaced too, or with `(ops)` after the command's name, every operation on it becomes a variable.
See `docs/generalize.md`.
-/

namespace Paclib.Gen

open Lean Meta Elab Command Term

syntax genNamedTarget := atomic("(" ident " := ") term ")"
syntax genTarget := genNamedTarget <|> term

/-- Elaborate a target, leaving its holes open. -/
def elabTarget (stx : TSyntax ``genTarget) : TermElabM Target := do
  let (nm, t) := if stx.raw[0].isOfKind ``genNamedTarget then
      let x := stx.raw[0]
      (some x[1].getId, x[3])
    else (none, stx.raw[0])
  withoutModifyingElabMetaStateWithInfo do
    let elabHoles (t : Syntax) : TermElabM Expr := do
      instantiateMVars (← withSynthesize (postpone := .partial) (elabTerm t none))
    let e ← if t.getKind.toString == "term⇑_" then do
        -- the function of a bundled map: with holes in its type, Lean cannot find the coercion yet
        let f ← elabHoles t[1]
        let c ← mkConstWithFreshMVarLevels `DFunLike.coe
        let (ms, _, _) ← forallMetaBoundedTelescope (← inferType c) 5
        unless ← isDefEq ms[4]! f do throwErrorAt t "not a map"
        instantiateMVars (mkAppN c ms)
      else elabHoles t
    -- instances that are still open are holes too
    return { pattern := ← abstractMVars e, name? := nm }

/-- The general declaration as text. -/
def Result.show (r : Result) : MetaM MessageData := do
  let kw := if r.isTheorem then "theorem" else "def"
  let sig ← forallTelescope r.type fun xs b => do
    let mut m := m!"{kw} {r.name}"
    for x in xs do
      let d ← x.fvarId!.getDecl
      let (l, rr) := match d.binderInfo with
        | .instImplicit => ("[", "]") | .implicit => ("{", "}") | .strictImplicit => ("⦃", "⦄") | _ => ("(", ")")
      let nm := if d.binderInfo.isInstImplicit then m!"" else m!"{x} : "
      m := m ++ m!"\n    {l}{nm}{d.type}{rr}"
    m := m ++ m!" :\n  {b}"
    unless r.isTheorem do m := m ++ m!" :=\n  {(r.value.beta xs)}"
    addMessageContextFull m
  let mut m := sig ++ m!"\n\n{r.source} is the case"
  let ci ← getConstInfo r.source
  let olds ← forallTelescope ci.type fun xs _ => do
    let mut m := m!""
    for b in r.new do
      if b.kind == .step then m := m ++ m!"\n  {b.name}: a step of its proof"
      else if b.kind == .inst then m := m ++ m!"\n  the instance {← inferType (b.orig.beta xs)}"
      else m := m ++ m!"\n  {b.name} := {b.orig.beta xs}"
    addMessageContextFull m
  m := m ++ olds
  if r.trivial then
    m := m ++ m!"\n\nThe proof is one of the new hypotheses, so this says nothing new."
  return m

def runGeneralize (d : Ident) (ts : Array (TSyntax ``genTarget)) (ops : Bool) (new? : Option Ident) :
    CommandElabM Unit := liftTermElabM do
  let n ← realizeGlobalConstNoOverloadWithInfo d
  let targets ← ts.mapM elabTarget
  let name ← match new? with
    | some i => pure ((← getCurrNamespace) ++ i.getId)
    | none => pure (n.appendAfter "_gen")
  let r ← generalizeDecl n name targets { ops }
  r.verify
  match new? with
  | none => logInfo (← r.show)
  | some i =>
    if r.trivial then throwErrorAt i "the proof is one of the new hypotheses:\n{← r.show}"
    addDecl (← r.decl)
    unless r.isTheorem do
      addDecl (← r.linkDecl (name ++ `eq_old))
      try compileDecl (← r.decl) catch _ => modifyEnv (addNoncomputable · name)
    let l ← r.toLink
    modifyEnv (linkExt.addEntry · l)
    addDeclarationRangesFromSyntax name (← getRef) i
    addTermInfo' i (← mkConstWithLevelParams name) (isBinder := true)

syntax genOps := atomic("(" &"ops" ")")

/-- Show a declaration with constants replaced by variables, and the hypotheses its proof needs. -/
syntax (name := generalizeCmd) "#generalize " (genOps)? ident &" over " genTarget,+ : command

/-- Add a declaration with constants replaced by variables, and the hypotheses its proof needs. -/
syntax (name := generalizeDeclCmd) "generalize_decl " (genOps)? ident " := " ident &" over " genTarget,+ : command

elab_rules : command
  | `(#generalize $[$o:genOps]? $d:ident over $ts:genTarget,*) => runGeneralize d ts o.isSome none
  | `(generalize_decl $[$o:genOps]? $i:ident := $d:ident over $ts:genTarget,*) =>
    runGeneralize d ts o.isSome (some i)

end Paclib.Gen
