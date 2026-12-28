import Paclib.Tactic.Naming.Rank

/-!
# `#suggest_name`: a Mathlib-style name for a statement

```
#suggest_name (s t : Set α) : (s ∪ t)ᶜ = sᶜ ∩ tᶜ     -- compl_union, …
#suggest_name ∀ a b : ℕ, a + b = b + a                -- add_comm, …
#suggest_name Set.compl_union                         -- the same for a theorem that has a name
```

The suggestions come best first. A name that is already taken is marked, and if the theorem that has
it says the same thing, that is said too. A name such as `add_comm` is to be read inside a namespace
of your choice; `Continuous.add` is a full name. See `docs/naming.md`.
-/

namespace Paclib.Naming

open Lean Meta Elab Command Term

/-- What is known about a suggested name. A name without a predicate is looked up as it would be read
here, and in the namespaces of the constants the statement mentions (`Set.compl_union`). -/
def taken? (type : Expr) (c : Cand) : TermElabM (Option MessageData) := do
  let base := Name.str .anonymous c.base
  let env ← getEnv
  let names ← match c.ns with
    | some p => pure [p ++ base]
    | none => do
      let here := (← resolveGlobalName base).filterMap fun (n, fields) =>
        if fields.isEmpty then some n else none
      let spaces := type.foldConsts #[] fun n acc => (acc.push n).push n.getPrefix
      pure (here ++ (spaces.map (· ++ base)).toList).eraseDups
  let mut other := none
  for n in names do
    let some ci := env.find? n | continue
    let t := ci.instantiateTypeLevelParams (← mkFreshLevelMVars ci.levelParams.length)
    if ← withReducible (isDefEq t type) then
      return some m!"already used for this statement: {.ofConstName n}"
    if other.isNone then other := some n
  return other.map fun n => m!"taken: {.ofConstName n}"

/-- The names shown to the user: the best `k`, with a remark on the ones in use. -/
def report (type : Expr) (k : Nat := 5) : TermElabM MessageData := do
  let here ← getCurrNamespace
  let best := ((← suggest type (if here.isAnonymous then none else some here)).take k).map (·.1)
  if best.isEmpty then return m!"No name found: the conclusion mentions no constant."
  let mut msg := m!"Suggested names, best first:"
  for c in best do
    let name := match c.ns with
      | some p => p.toString ++ "." ++ c.base
      | none => c.base
    msg := msg ++ m!"\n  {name}"
    if let some r ← taken? type c then msg := msg ++ m!"  ({r})"
  return msg

/-- `#suggest_name (x : α) (h : p x) : q x` suggests Mathlib-style names for the statement.
`#suggest_name ∀ x, p x → q x` and `#suggest_name existingTheorem` work too. -/
syntax (name := suggestName) "#suggest_name" (ppSpace bracketedBinder)+ " : " term : command

@[inherit_doc suggestName]
syntax (name := suggestNameTerm) "#suggest_name " term : command

/-- The hypotheses of a statement that is only named are not unused. -/
@[unused_variables_ignore_fn]
def ignoreUnused : Linter.IgnoreFunction := fun _ stack _ =>
  stack.any fun (s, _) => s.isOfKind ``suggestName || s.isOfKind ``suggestNameTerm

/-- Close a statement over the section variables it uses, and report. -/
def reportStatement (vars : Array Expr) (type : Expr) : TermElabM Unit := do
  synthesizeSyntheticMVarsNoPostponing
  let type ← instantiateMVars type
  if type.hasSorry then return  -- the error has been reported
  unless ← isProp type do throwError "not a statement:{indentExpr type}"
  let closed ← instantiateMVars (← mkForallFVars vars type (usedOnly := true))
  logInfo (← report closed)

elab_rules : command
  | `(#suggest_name $bs:bracketedBinder* : $t) => runTermElabM fun vars =>
    elabBinders bs fun xs => do
      let type ← elabType t
      synthesizeSyntheticMVarsNoPostponing
      reportStatement vars (← mkForallFVars xs type)
  | `(#suggest_name $t:term) => runTermElabM fun vars => do
    if t.raw.isIdent then
      if let some c ← observing? (realizeGlobalConstNoOverload t.raw) then
        let type := (← getConstInfo c).type
        if ← isProp type then
          logInfo (← report type)
          return
    reportStatement vars (← elabType t)

end Paclib.Naming
