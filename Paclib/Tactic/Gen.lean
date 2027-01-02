import Paclib.Tactic.Gen.Shared
import Paclib.Tactic.Gen.Join

/-!
# `#generalize` and `generalize_decl`

```
#generalize Set.Ioo_subset_Icc_self over Set.Icc
generalize_decl mono_gen := mono over (· + · : ℕ → ℕ → ℕ)
#generalize Monotone, StrictMono, Antitone
generalize_decl Preserves := Monotone, StrictMono, Antitone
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

With several definitions and no `over`, the tool finds the one that covers them, and links each original to
it.

With several theorems and no `over`, it finds one lemma of which they are all cases (`Paclib.Tactic.Gen.Join`). The proofs of the first two can
give two different ones. If neither follows from the other, both are added, the second as `new'`.

`generalize_decl` follows the rules of SPEC §9.4. A general definition has to cover two definitions or more, and
a useful lemma has to hold for it. A general lemma must not have a hypothesis that is a step of the proof or
nearly the theorem. `(keep)` after the command's name adds the declaration anyway. See `docs/generalize.md`.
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

def runGeneralize (d : Ident) (ts : Array (TSyntax ``genTarget)) (ops keep : Bool) (new? : Option Ident) :
    CommandElabM Unit := liftTermElabM do
  let n ← realizeGlobalConstNoOverloadWithInfo d
  let targets ← ts.mapM elabTarget
  let name ← match new? with
    | some i => pure ((← getCurrNamespace) ++ i.getId)
    | none => pure (n.appendAfter "_gen")
  let r ← generalizeDecl n name targets { ops }
  r.verify
  let weak ← if r.isTheorem then r.weakness else
    pure (some "it covers one definition; a general definition is kept if it covers two or more")
  match new? with
  | none =>
    let m ← r.show
    logInfo (match weak with
      | some w => if r.trivial then m else m!"{m}\n\nNot kept by the rules: {w}."
      | none => m)
  | some i =>
    if r.trivial then throwErrorAt i "the proof is one of the new hypotheses:\n{← r.show}"
    if let some w := weak then
      unless keep do throwErrorAt i "not kept: {w}. Use `generalize_decl (keep)` to add it anyway.\n{← r.show}"
    addDecl (← r.decl)
    unless r.isTheorem do
      addDecl (← r.linkDecl (name ++ `eq_old))
      try compileDecl (← r.decl) catch _ => modifyEnv (addNoncomputable · name)
    let l ← r.toLink
    modifyEnv (linkExt.addEntry · l)
    addDeclarationRangesFromSyntax name (← getRef) i
    addTermInfo' i (← mkConstWithLevelParams name) (isBinder := true)

/-- The general definition of several, as text. -/
def showCommon (c : Common) (name : Name) (links : Array Name) (ls : Array SharedLemma) : MetaM MessageData := do
  let mut m := m!"def {name} : {c.type} :=\n  {c.value}"
  for l in links do m := m ++ m!"\n\n{l} :{indentExpr (← getConstInfo l).type}"
  if ls.isEmpty then m := m ++ m!"\n\nNo lemma about one of them holds for all."
  else
    m := m ++ m!"\n\nLemmas that hold for all of them, for example:"
    for l in ls do m := m ++ m!"\n\nfrom {l.result.source}:{indentExpr l.result.type}"
  addMessageContextFull m

def runCommonDef (ds : Array Ident) (keep : Bool) (new? : Option Ident) : CommandElabM Unit := liftTermElabM do
  let ns ← ds.mapM fun d => realizeGlobalConstNoOverloadWithInfo d
  let c ← commonDef ns
  let name ← match new? with
    | some i => pure ((← getCurrNamespace) ++ i.getId)
    | none => pure ((← getCurrNamespace) ++ `General)
  let env ← getEnv
  let links ← c.add name ns
  let about ← lemmasAbout (ns.foldl (·.insert ·) {})
  let ls ← sharedLemmas c name ns (about.getD · #[]) 24 3
  match new? with
  | none =>
    logInfo (← showCommon c name links ls)
    setEnv env
  | some i =>
    if ls.isEmpty && !keep then
      let m ← showCommon c name links ls
      setEnv env
      throwErrorAt i "not kept: no useful lemma was found that holds for all of them. Use `generalize_decl (keep)` to add it anyway.\n{m}"
    let ci ← getConstInfo name
    if let .defnInfo v := ci then
      try compileDecl (.defnDecl v) catch _ => modifyEnv (addNoncomputable · name)
    for n in #[name] ++ links do addDeclarationRangesFromSyntax n (← getRef) i
    addTermInfo' i (← mkConstWithLevelParams name) (isBinder := true)

/-- One lemma that covers the theorems `ds`. -/
def runJoinCmd (ds : Array Ident) (ns : Array Name) (keep : Bool) (new? : Option Ident) : CommandElabM Unit := liftTermElabM do
  let name ← match new? with
    | some i => pure ((← getCurrNamespace) ++ i.getId)
    | none => pure ((← getCurrNamespace) ++ `general)
  if (← getEnv).contains name then throwError "{name} is there already"
  let facts := ns.map fun n => ({ name := n } : Fact)
  let al ← align (← getConstInfo ns[0]!).type (← getConstInfo ns[1]!).type
  let (js, why) ← joinFacts facts[0]! facts[1]! al name
  let some j := js[0]?
    | throwError "no lemma was found that covers {ns[0]!} and {ns[1]!}{MessageData.joinSep (why.toList.map fun (w, e) => m!"\n\n{w}: {e}") ""}"
  let mut j := j
  for f in facts.extract 2 facts.size, d in ds.extract 2 ds.size do
    let .ok j' ← j.extend f | throwErrorAt d "the lemma that covers the others does not cover {f.name}:\n{← j.result.show}"
    j := j'
  let r := j.result
  if j.way == "case" then
    logInfo m!"{r.source} covers the others as it is"
    return
  let shown ← addMessageContextFull (m!"{← r.show}\n\nEach of these is a case of it: {ns.toList.map MessageData.ofConstName}")
  for (w, e) in why do trace[paclib.gen] "{w}: {e}"
  -- the proof of the other theorem can give a lemma of its own
  let second? ← match js[1]? with
    | none => pure none
    | some k => (facts.extract 2 facts.size).foldlM (init := some k) fun k? f => do
      let some k := k? | return none
      return (← k.extend f).toOption
  let second? := second?.map fun k => { k.result with name := name.appendAfter "'" }
  let shown ← match second? with
    | none => pure shown
    | some r => addMessageContextFull m!"{shown}\n\nThe other proof gives another lemma, and neither follows from the other:\n\n{← r.show}"
  match new?, j.weak with
  | none, none => logInfo shown
  | none, some w => logInfo m!"{shown}\n\nNot kept by the rules: {w}."
  | some i, w? =>
    if let some w := w? then
      unless keep do throwErrorAt i "not kept: {w}. Use `generalize_decl (keep)` to add it anyway.\n{shown}"
    for r in #[r] ++ second?.toArray do
      addDecl (← r.decl)
      addDeclarationRangesFromSyntax r.name (← getRef) i
    if let some r := second? then logInfo m!"neither of the two general lemmas follows from the other, so {r.name} is added too"
    addTermInfo' i (← mkConstWithLevelParams name) (isBinder := true)

syntax genOps := atomic("(" &"ops" ")")
syntax genKeep := atomic("(" &"keep" ")")

/-- Show a declaration with constants replaced by variables, and the hypotheses its proof needs. -/
syntax (name := generalizeCmd) "#generalize " (genOps)? ident,+ (&" over " genTarget,+)? : command

/-- Add a declaration with constants replaced by variables, and the hypotheses its proof needs. -/
syntax (name := generalizeDeclCmd) "generalize_decl " (genKeep)? (genOps)? ident " := " ident,+ (&" over " genTarget,+)? : command

/-- One declaration with `over`, or several definitions without. -/
def dispatch (ds : Array Ident) (ts? : Option (Array (TSyntax ``genTarget))) (ops keep : Bool)
    (new? : Option Ident) : CommandElabM Unit := do
  match ts?, ds with
  | some ts, #[d] => runGeneralize d ts ops keep new?
  | some _, _ => throwError "`over` goes with one declaration"
  | none, ds =>
    if ds.size < 2 then throwError "say what to generalize over, or name a second definition"
    let ns ← liftTermElabM <| ds.mapM fun d => realizeGlobalConstNoOverload d
    let env ← getEnv
    if ns.all fun n => (env.find? n).any (·.isTheorem) then runJoinCmd ds ns keep new?
    else runCommonDef ds keep new?

elab_rules : command
  | `(#generalize $[$o:genOps]? $ds:ident,* $[over $ts:genTarget,*]?) =>
    dispatch ds (ts.map (·.getElems)) o.isSome false none
  | `(generalize_decl $[$k:genKeep]? $[$o:genOps]? $i:ident := $ds:ident,* $[over $ts:genTarget,*]?) =>
    dispatch ds (ts.map (·.getElems)) o.isSome k.isSome (some i)

end Paclib.Gen
