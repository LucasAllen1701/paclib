import Paclib.IR

/-!
# IR → Lean syntax

Prints IR back to term-mode Lean, with `by <tac>` for tactic leaves (SPEC §5.2, "Round trip").
Binder names that cannot be written in source (inaccessible or hygienic names) and binders that
would shadow a name still in use are renamed. Constants are printed with `_root_` when their plain
name would resolve to something else (or be captured by a local).
-/

namespace Paclib

open Lean Elab Meta

structure PrintState where
  fresh : Nat := 0

structure PrintOptions where
  /-- Print tactic leaves as `(by tac : goal)` instead of `by tac`. -/
  ascribeLeaves : Bool := false
  /-- Wrap lambdas in argument position in `no_implicit_lambda%`, so that an explicit binder is not
  matched against an implicit binder of the expected type. -/
  guardLambdas : Bool := false

abbrev PrintM := ReaderT PrintOptions (StateRefT PrintState MetaM)

private def isPrintableName (n : Name) : Bool :=
  !n.isAnonymous && !n.hasMacroScopes && !n.isInaccessibleUserName && n.isAtomic &&
    !(toString n).contains '✝' && !(toString n).startsWith "_" &&
    -- avoid names that clash with keywords
    !["fun", "let", "have", "show", "from", "by", "at", "in", "with", "match", "do", "then", "else",
      "if", "Type", "Sort", "Prop", "where", "λ", "this"].contains (toString n)

private def freshName (base : String) : PrintM Name := do
  let s ← get
  set { s with fresh := s.fresh + 1 }
  return Name.mkSimple s!"{base}_{s.fresh}"

/-- Choose a printed name for a new binder, given the names already in scope (innermost last). -/
private def binderName (ctx : Array Name) (n : Name) (body : IR) : PrintM Name := do
  let n' ← if isPrintableName n then pure n else freshName "x"
  -- rename if this binder would hide an outer binder of the same name that the body still uses
  let mut clash := false
  for h : j in [0:ctx.size] do
    if ctx[j] == n' && body.hasLooseBVar (ctx.size - j) then clash := true
  if clash then freshName (toString n') else pure n'

private def constIdent (ctx : Array Name) (n : Name) : PrintM Ident := do
  let env ← getEnv
  let n := if isPrivateName n then (privateToUserName? n).getD n else n
  let root := n.getRoot
  let capturedByLocal := ctx.contains root
  let resolvesElsewhere ← try
      let rs ← resolveGlobalName n
      pure (rs.any fun (m, fields) => !fields.isEmpty || m != n && env.contains m)
    catch _ => pure true
  if capturedByLocal || resolvesElsewhere then
    return mkIdent (`_root_ ++ n)
  return mkIdent n

private def mkBinderStx (x : Ident) (bi : BinderInfo) (ty : Term) : PrintM (TSyntax ``Parser.Term.funBinder) :=
  match bi with
  | .implicit => `(Parser.Term.funBinder| {$x : $ty})
  | .strictImplicit => `(Parser.Term.funBinder| ⦃$x : $ty⦄)
  | .instImplicit => `(Parser.Term.funBinder| [$x : $ty])
  | .default => `(Parser.Term.funBinder| ($x : $ty))

private def mkPiBinderStx (x : Ident) (bi : BinderInfo) (ty : Term) : PrintM (TSyntax ``Parser.Term.bracketedBinder) :=
  match bi with
  | .implicit => `(Parser.Term.bracketedBinderF| {$x : $ty})
  | .strictImplicit => `(Parser.Term.bracketedBinderF| ⦃$x : $ty⦄)
  | .instImplicit => `(Parser.Term.bracketedBinderF| [$x : $ty])
  | .default => `(Parser.Term.bracketedBinderF| ($x : $ty))

/-- Parse the text of a tactic leaf as the term `by <text>`. -/
def parseTacLeaf (text : String) : MetaM Term := do
  match Parser.runParserCategory (← getEnv) `term s!"by {text}" with
  | .ok stx => return ⟨stx⟩
  | .error e => throwError "paclib: cannot parse tactic leaf `{text}`: {e}"

partial def irToSyntax (ctx : Array Name) : IR → PrintM Term
  | .bvar i =>
    match ctx[ctx.size - 1 - i]? with
    | some n => return mkIdent n
    | none => throwError "paclib: loose bound variable {i}"
  | .const n keepAll => do
    let id ← constIdent ctx n
    if keepAll then `(@$id) else return id
  | .app f args explicit => do
    let argsStx ← args.mapM fun a => do
      let aStx ← irToSyntax ctx a
      if (← read).guardLambdas then
        if let .lam _ .default .. := a then return ← `(no_implicit_lambda% $aStx)
      return aStx
    match f with
    | .const n k =>
      let id ← constIdent ctx n
      if k || explicit then `(@$id $argsStx*) else `($id:ident $argsStx*)
    | .bvar _ =>
      let fStx ← irToSyntax ctx f
      if explicit then
        let id : Ident := ⟨fStx.raw⟩
        `(@$id $argsStx*)
      else `($fStx $argsStx*)
    | _ =>
      let fStx ← irToSyntax ctx f
      `($fStx $argsStx*)
  | .synth => `(_)
  | .lam n bi ty body => do
    -- print a chain of lambdas as one `fun` with several binders
    let mut binders : Array (TSyntax ``Parser.Term.funBinder) := #[]
    let mut ctx := ctx
    let mut e : IR := .lam n bi ty body
    while true do
      match e with
      | .lam n bi ty body =>
        let tyStx ← irToSyntax ctx ty
        let x ← binderName ctx n body
        binders := binders.push (← mkBinderStx (mkIdent x) bi tyStx)
        ctx := ctx.push x
        e := body
      | _ => break
    let bStx ← irToSyntax ctx e
    `(fun $binders* => $bStx)
  | .pi n bi ty body => do
    let tyStx ← irToSyntax ctx ty
    let x ← binderName ctx n body
    let bStx ← irToSyntax (ctx.push x) body
    if bi.isExplicit && !body.hasLooseBVar 0 then
      `($tyStx → $bStx)
    else
      let b ← mkPiBinderStx (mkIdent x) bi tyStx
      `(∀ $b, $bStx)
  | .letE n ty val body nondep => do
    let tyStx ← irToSyntax ctx ty
    let vStx ← irToSyntax ctx val
    let x ← binderName ctx n body
    let bStx ← irToSyntax (ctx.push x) body
    let xi := mkIdent x
    if nondep then `(have $xi:ident : $tyStx := $vStx; $bStx)
    else `(let $xi:ident : $tyStx := $vStx; $bStx)
  | .natLit n => return Syntax.mkNumLit (toString n)
  | .rawNat n => `(nat_lit $(Syntax.mkNumLit (toString n)))
  | .strLit s => return Syntax.mkStrLit s
  | .sort .prop => `(Prop)
  | .sort .type => `(Type _)
  | .sort .any => `(Sort _)
  | .tac text goal => do
    let t ← parseTacLeaf text
    if (← read).ascribeLeaves then
      let g ← irToSyntax ctx goal
      `(($t : $g))
    else return t
  | .hole r => throwError "paclib: IR contains a hole ({r})"

/-- Print a closed IR term as Lean syntax. -/
def IR.toSyntax (e : IR) (opts : PrintOptions := {}) : MetaM Term :=
  ((irToSyntax #[] e).run opts).run' {}

end Paclib
