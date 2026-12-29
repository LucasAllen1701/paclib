import Paclib.Tactic.Gen

/-!
# Weaker classes on a type that is a variable already

```
theorem mul_apply_mem {R : Type*} [CommRing R] …
#generalize mul_apply_mem over R
```

`#generalize d over ℝ` replaces the constant `ℝ` by a variable and finds the weakest classes that the proof can do with. A theorem about "any commutative ring
`R`" is general already, so there is no constant to replace. Here `R` and its instances are made into constants first: the theorem for one fixed commutative ring
`R₀`, about which nothing else is known. Then the same search runs on `R₀`.

The search works on the proof term and not on the text. So a weaker class cannot change what the statement means, as it can when a file is compiled again with
another class (docs/existing-tools.md §6).
-/

namespace Paclib.Gen.Classes

open Lean Meta Elab

/-- A theorem with a type variable and the instances on it made into constants. -/
structure Fixed where
  source : Name
  /-- the constant for the type -/
  type : Name
  /-- the constants for the instances, with their positions among the parameters -/
  insts : Array (Name × Nat)
  /-- the position of the type -/
  pos : Nat
  /-- the theorem for the constants -/
  thm : Name

/-- The classes on the type variable at position `pos`: parameters whose type mentions nothing but it and other such parameters. -/
def instancesOn (xs : Array Expr) (pos : Nat) : MetaM (Array Nat) := do
  let mut out := #[]
  for i in [pos + 1:xs.size] do
    let t ← inferType xs[i]!
    unless (← isClass? t).isSome && t.containsFVar xs[pos]!.fvarId! do continue
    let ok := !t.hasAnyFVar fun f => f != xs[pos]!.fvarId! && !out.any fun j => xs[j]!.fvarId! == f
    if ok then out := out.push i
  return out

/-- Add the constants and the theorem about them to the environment. -/
def fix (n : Name) (pos : Nat) : MetaM Fixed := do
  let ci ← getConstInfo n
  let some value := ci.value? (allowOpaque := true) | throwError "{n} has no proof to start from"
  let us := ci.levelParams.map Level.param
  let base := `Paclib.Gen.Classes.fixed ++ n
  forallTelescope ci.type fun xs body => do
    let is ← instancesOn xs pos
    let T := base ++ `type
    addDecl (.axiomDecl { name := T, levelParams := ci.levelParams, type := ← inferType xs[pos]!, isUnsafe := false })
    let mut old := #[xs[pos]!]
    let mut new := #[mkConst T us]
    let mut insts := #[]
    for i in is do
      let c := base ++ .mkSimple s!"inst{i}"
      addDecl (.axiomDecl { name := c, levelParams := ci.levelParams, type := (← inferType xs[i]!).replaceFVars old new, isUnsafe := false })
      addInstance c .global 1000
      old := old.push xs[i]!
      new := new.push (mkConst c us)
      insts := insts.push (c, i)
    let rest := xs.filter (!old.contains ·)
    let close (e : Expr) (lam : Bool) : MetaM Expr := do
      return (← if lam then mkLambdaFVars rest e else mkForallFVars rest e).replaceFVars old new
    let thm := base ++ `thm
    addDecl (.thmDecl { name := thm, levelParams := ci.levelParams, type := ← close body false, value := ← close (value.beta xs) true })
    return { source := n, type := T, insts, pos, thm }

/-- What the search found. -/
structure Found where
  result : Result
  /-- the classes before and after -/
  before : Array String
  after : Array String

/-- The classes that a class is made from, one step down. `none` leaves the class out. -/
def below : List (Name × List (Option Name)) := [
  (`Field, [`Semifield, `DivisionRing, `CommRing]), (`Semifield, [`DivisionSemiring, `CommSemiring]), (`DivisionRing, [`DivisionSemiring, `Ring]),
  (`DivisionSemiring, [`Semiring]), (`CommRing, [`CommSemiring, `Ring]), (`Ring, [`Semiring, `AddCommGroup]), (`CommSemiring, [`Semiring]),
  (`Semiring, [`NonAssocSemiring, `NonUnitalSemiring]), (`NonAssocSemiring, [`NonUnitalNonAssocSemiring]),
  (`NonUnitalSemiring, [`NonUnitalNonAssocSemiring]), (`NonUnitalNonAssocSemiring, [`AddCommMonoid]),
  (`AddCommGroup, [`AddCommMonoid, `AddGroup]), (`AddGroup, [`AddMonoid]), (`AddCommMonoid, [`AddMonoid, `AddCommSemigroup]),
  (`AddMonoid, [`AddSemigroup]), (`AddCommSemigroup, [`AddSemigroup]), (`AddSemigroup, [none]),
  (`CommGroup, [`CommMonoid, `Group]), (`Group, [`Monoid]), (`CommMonoid, [`Monoid, `CommSemigroup]), (`Monoid, [`Semigroup]),
  (`CommSemigroup, [`Semigroup]), (`Semigroup, [none]),
  (`LinearOrder, [`PartialOrder]), (`PartialOrder, [`Preorder]), (`Preorder, [none]),
  (`IsStrictOrderedRing, [`IsOrderedRing]), (`IsOrderedRing, [`IsOrderedAddMonoid]), (`IsOrderedAddMonoid, [none])]

/-- The same for the classes with a norm. -/
def belowNormed : List (Name × List (Option Name)) := [
  (`NontriviallyNormedField, [`NormedField]), (`NormedField, [`NormedDivisionRing, `NormedCommRing, `Field]),
  (`NormedDivisionRing, [`NormedRing, `DivisionRing]), (`NormedCommRing, [`SeminormedCommRing, `NormedRing]), (`NormedRing, [`SeminormedRing]),
  (`SeminormedCommRing, [`SeminormedRing, `CommRing]), (`SeminormedRing, [`SeminormedAddCommGroup, `Ring]),
  (`NormedAddCommGroup, [`SeminormedAddCommGroup]), (`SeminormedAddCommGroup, [`AddCommGroup])]

/-- The classes to start from: algebra with or without a norm, order, and what relates them. In each list the strongest comes first. -/
def start : Array (Array Name) := #[
  #[`NontriviallyNormedField, `NormedField, `NormedDivisionRing, `NormedCommRing, `NormedRing, `SeminormedCommRing, `SeminormedRing,
    `NormedAddCommGroup, `SeminormedAddCommGroup,
    `Field, `Semifield, `DivisionRing, `DivisionSemiring, `CommRing, `Ring, `CommSemiring, `Semiring, `NonAssocSemiring, `NonUnitalSemiring,
    `NonUnitalNonAssocSemiring, `AddCommGroup, `AddGroup, `AddCommMonoid, `AddMonoid, `AddCommSemigroup, `AddSemigroup,
    `CommGroup, `Group, `CommMonoid, `Monoid, `CommSemigroup, `Semigroup],
  #[`LinearOrder, `PartialOrder, `Preorder], #[`IsStrictOrderedRing, `IsOrderedRing, `IsOrderedAddMonoid]]

/-- Go down one step at a time, as long as the proof asks for nothing more than it did with the classes of the original. If a class can be weaker at all, then
one step down works too, so most types take a few tries. -/
def descend (n newName : Name) (T : Expr) : MetaM (Option Result) := do
  let attempt (slots : Array (Option Name)) : MetaM (Option (Result × Nat)) := do
    let cs := slots.filterMap id
    try
      let r ← generalizeWith n newName #[] {} cs fun _ => return #[(T, some newType)]
      return some (r, r.cost cs)
    catch ex => if ex.isRuntime then throw ex else return none
  let mut slots ← start.mapM fun l => l.findM? fun c => return (← classAt? c T).isSome
  let some (r, c₀) ← attempt slots | return none
  let mut best := r
  let mut again := true
  while again do
    again := false
    for i in [0:slots.size] do
      let some c := slots[i]! | continue
      for w in ((below ++ belowNormed).lookup c).getD [] do
        if let some (r, k) ← attempt (slots.set! i w) then
          if k ≤ c₀ then
            slots := slots.set! i w
            best := r
            again := true
            break
  return some best
where newType : Name := `T₀

/-- Find weaker classes for the type variable at position `pos` of `n`. The environment is left as it was. -/
def search (n : Name) (pos : Nat) (newName : Name) : MetaM (Option Found) := withOptions (Elab.async.set · false) do
  let env ← getEnv
  try
    let f ← fix n pos
    let us := (← getConstInfo n).levelParams.map Level.param
    let some r ← descend f.thm newName (mkConst f.type us) | return none
    -- nothing about the constants may be left
    let gone (e : Expr) : Bool := !e.getUsedConstants.any fun c => (`Paclib.Gen.Classes.fixed).isPrefixOf c
    unless !r.trivial && gone r.type && gone r.value do return none
    r.verify
    let name (t : Expr) : String := (t.getAppFn.constName?.getD `none).toString
    let before ← f.insts.mapM fun (c, _) => return name (← getConstInfo c).type
    -- a class with other arguments stays a parameter of the theorem
    let after ← forallTelescope r.type fun ys _ => do
      let some R ← ys.findM? fun y => return (← y.fvarId!.getUserName) == descend.newType | return #[]
      let is ← instancesOn ys (ys.idxOf R)
      is.mapM fun i => return name (← inferType ys[i]!)
    return some { result := r, before, after }
  finally setEnv env

/-- Give the type the name that it had. -/
def Found.named (f : Found) (name : Name) : Found :=
  let go (e : Expr) : Expr := e.replace fun
    | .forallE n t b i => if n == descend.newType then some (.forallE name t b i) else none
    | .lam n t b i => if n == descend.newType then some (.lam name t b i) else none
    | _ => none
  { f with result := { f.result with type := go f.result.type, value := go f.result.value } }

/-- Is something new asked for, besides classes on the type? -/
def Found.free (f : Found) : Bool :=
  !f.result.new.any fun b => b.kind.isProof || b.kind == .data

/-- Does the general theorem say nothing new, because the classes that went come back? An additive monoid with an action of a ring is a group. -/
def Found.saysNothingNew (f : Found) : MetaM Bool :=
  forallTelescope f.result.type fun ys _ => do
    let some R ← ys.findM? fun y => return (← y.fvarId!.getUserName) == descend.newType | return false
    if f.before.contains "AddCommGroup" && f.after.contains "AddCommMonoid" then
      for y in ys do
        let t ← inferType y
        if t.isAppOf `Module && t.getAppNumArgs ≥ 2 && t.getArg! 1 == R then
          if (← classAt? `Ring (t.getArg! 0)).isSome then return true
    -- an ordered ring with division is strictly ordered
    let strict (a : Array String) : Array String :=
      if a.any (["Field", "Semifield", "DivisionRing", "DivisionSemiring", "NormedField"].contains ·) then
        a.map fun c => if c == "IsOrderedRing" then "IsStrictOrderedRing" else c
      else a
    return (strict f.before).qsort (· < ·) == (strict f.after).qsort (· < ·)

/-- The positions of the type variables with a class of the ladders. -/
def variables (n : Name) : MetaM (Array Nat) := do
  forallTelescope (← getConstInfo n).type fun xs _ => do
    (Array.range xs.size).filterM fun i => do
      unless (← whnfR (← inferType xs[i]!)).isSort do return false
      (← instancesOn xs i).anyM fun j => return (start.any (·.contains ((← inferType xs[j]!).getAppFn.constName?.getD `none)))

/-- The position of the type variable that a target names, if it names one. -/
def variable? (d : Ident) (t : TSyntax ``genTarget) : TermElabM (Option (Name × Nat)) := do
  unless t.raw[0].isIdent do return none
  let n ← try realizeGlobalConstNoOverload d catch _ => return none
  forallTelescope (← getConstInfo n).type fun xs _ => do
    let some i ← (Array.range xs.size).findM? fun i => do
      return (← xs[i]!.fvarId!.getUserName) == t.raw[0].getId && (← whnfR (← inferType xs[i]!)).isSort | return none
    return some (n, i)

open Command in
/-- `#generalize d over R` and `generalize_decl d' := d over R`, for a type variable `R` of `d`. -/
def run (d : Ident) (t : TSyntax ``genTarget) (new? : Option Ident) : CommandElabM Unit := do
  let some (n, i) ← liftTermElabM (variable? d t) | throwUnsupportedSyntax
  liftTermElabM do
    let name ← match new? with
      | some x => pure ((← getCurrNamespace) ++ x.getId)
      | none => pure (n.appendAfter "_gen")
    let f? ← search n i name
    let some f := f?.filter (·.free) | throwError "the classes on `{t.raw[0].getId}` cannot be weaker without a new hypothesis"
    if ← f.saysNothingNew then throwError "the classes on `{t.raw[0].getId}` cannot be weaker"
    let f := f.named t.raw[0].getId
    match new? with
    | none => logInfo m!"theorem {name} :{indentExpr f.result.type}\n\n{", ".intercalate f.before.toList} became {", ".intercalate f.after.toList}."
    | some x =>
      addDecl (← f.result.decl)
      addDeclarationRangesFromSyntax name (← getRef) x
      Term.addTermInfo' x (← mkConstWithLevelParams name) (isBinder := true)

elab_rules : command
  | `(#generalize $d:ident over $t:genTarget) => run d t none
  | `(generalize_decl $i:ident := $d:ident over $t:genTarget) => run d t (some i)

end Paclib.Gen.Classes
