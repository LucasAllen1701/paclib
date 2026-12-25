import Paclib.Tactic.IR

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
  /-- Restore notation (M1a): run Lean's app unexpanders (`a + b`, `x :: xs`, `¬p`, `∃ x, p`, …),
  use the field-notation and anonymous-constructor hints, and print `Eq.mpr (congrArg …) _`
  chains as `rw` steps. -/
  useNotation : Bool := false
  /-- Print the types of explicit `fun` binders. -/
  binderTypes : Bool := true
  /-- With notation: print `Eq.refl a` as `rfl`. -/
  rflSugar : Bool := false
  /-- With notation: print eliminator applications as `Nat.rec (motive := m) a b n`, with the
  other implicit arguments erased, instead of `@Nat.rec m a b n`. -/
  namedMotive : Bool := false
  /-- With notation: write `rw` rules that are constants applied to arguments without the
  arguments (`rw [Nat.add_succ]`, as in source). The round trip rejects this when `rw` would then
  rewrite a different instance or leave side goals. -/
  rwBare : Bool := false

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
  -- with notation on, the shortest name that resolves to `n` in the current scope (`max`, not
  -- `Max.max`; `sumTo` inside `namespace Toy.Nat`)
  if (← read).useNotation then
    let short ← try unresolveNameGlobal n catch _ => pure n
    if !ctx.contains short.getRoot then return mkIdent short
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

/-- Run the app unexpanders of `c` on `stx`, as the delaborator does. -/
private def tryUnexpanders (c : Name) (stx : Syntax) : PrintM (Option Syntax) := do
  let fs := PrettyPrinter.Delaborator.appUnexpanderAttribute.getValues (← getEnv) c
  for f in fs do
    match f stx |>.run stx |>.run () with
    | EStateM.Result.ok s _ => return some s
    | _ => pure ()
  return none

/-- Unexpand `c args*` using the longest prefix of `args` that some unexpander accepts. -/
private def unexpandApp (c : Name) (head : Term) (args : Array Term) : PrintM (Option Term) := do
  if (PrettyPrinter.Delaborator.appUnexpanderAttribute.getValues (← getEnv) c).isEmpty then
    return none
  let mut i := args.size
  while true do
    let stx := if i == 0 then head.raw else Syntax.mkApp head (args.extract 0 i)
    if let some s ← tryUnexpanders c stx then
      return some ⟨Syntax.mkApp ⟨s⟩ (args.extract i args.size)⟩
    if i == 0 then break
    i := i - 1
  return none

/-- `c (motive := m) explicit*` for an eliminator application whose arguments are all given:
explicit arguments positionally, the motive by name, other implicit arguments erased. -/
private def namedMotiveApp (id : Ident) (c : Name) (args : Array Term) : PrintM (Option Term) := do
  let some ci := (← getEnv).find? c | return none
  let mut ty := ci.type
  let mut out : Array Syntax := #[]
  let mut sawMotive := false
  for a in args do
    match ty with
    | .forallE nm _ b bi =>
      ty := b
      if bi.isExplicit then out := out.push a
      else if nm == `motive then
        sawMotive := true
        out := out.push (← `(Parser.Term.namedArgument| ($(mkIdent `motive) := $a)))
    | _ => out := out.push a
  if !sawMotive then return none
  return some ⟨mkNode ``Parser.Term.app #[id, mkNullNode out]⟩

/-- One `rw` step from the first argument of `Eq.mpr`: `id (congrArg motive h)`, with `h`
possibly `Eq.symm h'` (printed `← h'`) or `propext h'`. -/
private def rwStep? : IR → Option (Bool × IR)
  | .app (.const ``id _) #[x] _ _ => rwStep? x
  | .app (.const ``congrArg _) #[_, h] _ _ =>
    match h with
    | .app (.const ``Eq.symm _) #[h'] _ _ => some (true, h')
    | .app (.const ``propext _) #[h'] _ _ => some (false, h')
    | h => some (false, h)
  | _ => none

/-- Split a chain `Eq.mpr s₁ (Eq.mpr s₂ (… e))` into its `rw` steps and the final proof `e`. -/
partial def rwChain : IR → Array (Bool × IR) × IR
  | e@(.app (.const ``Eq.mpr _) #[h, rest] _ _) =>
    match rwStep? h with
    | some st => let (sts, fin) := rwChain rest; (#[st] ++ sts, fin)
    | none => (#[], e)
  | e => (#[], e)

/-- Proofs that `rw` finds by itself: it ends with `rfl`, which tries `Eq.refl`, `Iff.refl`,
`HEq.refl` and `@[refl]` lemmas. -/
private def isRflProof : IR → Bool
  | .const n _ | .app (.const n _) _ _ _ =>
    [``rfl, ``Eq.refl, ``Iff.refl, ``Iff.rfl, ``HEq.refl, ``HEq.rfl, `le_refl, `le_rfl].contains n
  | _ => false

mutual
partial def irToSyntax (ctx : Array Name) : IR → PrintM Term
  | .bvar i =>
    match ctx[ctx.size - 1 - i]? with
    | some n => return mkIdent n
    | none => throwError "paclib: loose bound variable {i}"
  | .const n keepAll => do
    let id ← constIdent ctx n
    if keepAll then return ← `(@$id)
    if (← read).useNotation then
      if let some s ← unexpandApp n id #[] then return s
    return id
  | e@(.app f args explicit hint) => do
    let opts ← read
    -- `rw` chains
    if opts.useNotation then
      let (steps, _) := rwChain e
      if !steps.isEmpty then return ← tacBlock ctx e
    let argsStx ← args.mapM fun a => do
      let aStx ← irToSyntax ctx a
      if opts.guardLambdas then
        if let .lam _ .default .. := a then return ← `(no_implicit_lambda% $aStx)
      return aStx
    match f with
    | .const n k =>
      let id ← constIdent ctx n
      if k && opts.useNotation && opts.namedMotive then
        if let some s ← namedMotiveApp id n argsStx then return s
      if k || explicit then return ← `(@$id $argsStx*)
      if opts.useNotation && opts.rflSugar && n == ``Eq.refl && argsStx.size == 1 then
        return mkIdent `rfl
      if opts.useNotation then
        if let some s ← unexpandApp n id argsStx then return s
        match hint with
        | .anon => return ← `(⟨$argsStx,*⟩)
        | .dot field idx =>
          if h : idx < argsStx.size then
            let obj := argsStx[idx]
            let rest := argsStx.eraseIdxIfInBounds idx
            let proj : Term := ⟨mkNode ``Parser.Term.proj #[obj, mkAtom ".", mkIdent field]⟩
            return if rest.isEmpty then proj else ⟨Syntax.mkApp proj rest⟩
        | .none => pure ()
      `($id:ident $argsStx*)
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
        let x ← binderName ctx n body
        -- a dropped type (M1b: an argument of a learned lemma, `fun x => …`) is never printed
        if bi == .default && (!(← read).binderTypes || ty matches .hole "dropped") then
          binders := binders.push ⟨mkIdent x⟩
        else
          binders := binders.push (← mkBinderStx (mkIdent x) bi (← irToSyntax ctx ty))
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
    -- `have : T := v` binds `this`, unless that would hide an outer `this` the body uses
    let thisClash := (List.range ctx.size).any fun j => ctx[j]! == `this && body.hasLooseBVar (ctx.size - j)
    if nondep && n == `this && !thisClash then
      let bStx ← irToSyntax (ctx.push `this) body
      return ← `(have : $tyStx := $vStx
                 $bStx)
    let x ← binderName ctx n body
    let bStx ← irToSyntax (ctx.push x) body
    let xi := mkIdent x
    if nondep then `(have $xi:ident : $tyStx := $vStx
                     $bStx)
    else `(let $xi:ident : $tyStx := $vStx
           $bStx)
  | .natLit n => return Syntax.mkNumLit (toString n)
  | .rawNat n => `(nat_lit $(Syntax.mkNumLit (toString n)))
  | .strLit s => return Syntax.mkStrLit s
  | .sort .prop => `(Prop)
  | .sort .type => `(Type _)
  | .sort .any => `(Sort _)
  | .tac text goal => do
    let t ← parseTacLeaf text
    if (← read).ascribeLeaves && !(goal matches .hole "dropped") then
      let g ← irToSyntax ctx goal
      `(($t : $g))
    else return t
  | .showFrom ty body => do
    let tStx ← irToSyntax ctx ty
    let bStx ← irToSyntax ctx body
    `(show $tStx from $bStx)
  | e@(.tacStep ..) => tacBlock ctx e
  | .hole r => throwError "paclib: IR contains a hole ({r})"

/-- The tactics that prove `e`, for the inside of a `by` block: `rw` chains (with notation on)
become `rw [...]`, step leaves their own tactic, a one-tactic leaf its tactic, and anything else
`exact e`. A trailing `rfl` after `rw` is left out, since `rw` tries it itself. -/
partial def tacticsFor (ctx : Array Name) (e : IR) : PrintM (Array (TSyntax `tactic)) := do
  let parseTac (text : String) : PrintM (Option (TSyntax `tactic)) := do
    match Parser.runParserCategory (← getEnv) `tactic text with
    | .ok t => return some ⟨t⟩
    | .error _ => return none
  match e with
  | .tac text _ =>
    if let some t ← parseTac text then return #[t]
  | .tacStep text _ names body =>
    let some t ← parseTac text | throwError "paclib: cannot parse step leaf `{text}`"
    return #[t] ++ (← tacticsFor (ctx ++ names) body)
  | _ => pure ()
  if (← read).useNotation then
    let (steps, fin) := rwChain e
    if !steps.isEmpty then
      let bare := (← read).rwBare
      let rules ← steps.mapM fun (rev, h) => do
        let h := match h with
          | .app (.const n false) _ false _ => if bare then IR.const n false else h
          | h => h
        let t ← irToSyntax ctx h
        if rev then `(Parser.Tactic.rwRule| ← $t) else `(Parser.Tactic.rwRule| $t:term)
      let rw ← `(tactic| rw [$rules,*])
      if isRflProof fin then return #[rw]
      return #[rw] ++ (← tacticsFor ctx fin)
  let t ← irToSyntax ctx e
  return #[← `(tactic| exact $t)]

/-- `(by tac₁; tac₂; …)` for `e` (see `tacticsFor`). Parenthesized: if the printer breaks the line,
the tactic block must not swallow what follows or end before its last tactic. -/
partial def tacBlock (ctx : Array Name) (e : IR) : PrintM Term := do
  let tacs ← tacticsFor ctx e
  let blk ← `(by $tacs;*)
  `(($blk))
end

/-- Print a closed IR term as Lean syntax. -/
def IR.toSyntax (e : IR) (opts : PrintOptions := {}) : MetaM Term :=
  ((irToSyntax #[] e).run opts).run' {}

end Paclib

namespace Paclib

open Lean Elab Meta

private def ppStx (stx : Syntax) (width : Nat) : MetaM String := do
  return (← PrettyPrinter.ppTerm ⟨stx⟩).pretty width

/-- Print a closed proof whose first `nParams` binders are the theorem's parameters as a
declaration `theorem name binders : goal :=` followed by the proof body, indented. The goal is
taken from the body's `show` when there is one, otherwise from `typeIR`. Returns the header and
the body text separately (the body is what source-size measurements compare). -/
def IR.toDeclText (ir typeIR : IR) (name : Name) (nParams : Nat) (opts : PrintOptions := {})
    (width : Nat := 100) : MetaM (String × String) := do
  let go : PrintM (String × String) := do
    let mut ctx : Array Name := #[]
    let mut e := ir
    let mut ty := typeIR
    let mut groups : Array (BinderInfo × Array Name × String) := #[]
    for _ in [0:nParams] do
      match e with
      | .lam n bi t body =>
        let tStx ← irToSyntax ctx t
        let tStr ← ppStx tStx (width - 10)
        let x ← binderName ctx n body
        ctx := ctx.push x
        e := body
        ty := match ty with | .pi _ _ _ b => b | t => t
        match groups.back? with
        | some (bi', xs, t') =>
          if bi' == bi && t' == tStr && bi != .instImplicit then
            groups := groups.pop.push (bi, xs.push x, tStr)
          else groups := groups.push (bi, #[x], tStr)
        | none => groups := groups.push (bi, #[x], tStr)
      | _ => break
    let binders := groups.toList.map fun (bi, xs, t) =>
      let names := " ".intercalate (xs.toList.map toString)
      match bi with
      | .implicit => s!"\{{names} : {t}}"
      | .strictImplicit => s!"⦃{names} : {t}⦄"
      | .instImplicit => s!"[{t}]"
      | .default => s!"({names} : {t})"
    let goalIR := match e with | .showFrom g _ => g | _ => ty
    let goal ← ppStx (← irToSyntax ctx goalIR) (width - 10)
    let bodyStx ← irToSyntax ctx e
    -- nothing follows the body, so a parenthesized `by` block needs no parentheses there
    let bodyStx : Syntax := if bodyStx.raw.isOfKind ``Parser.Term.paren then bodyStx.raw[1] else bodyStx
    let body ← ppStx bodyStx (width - 2)
    let header := s!"theorem {name}" ++ (if binders.isEmpty then "" else " " ++ " ".intercalate binders) ++
      s!" : {goal} :="
    return (header, body)
  (go.run opts).run' {}

/-- Collapse whitespace runs to one space: the source-size measure (characters) of SPEC §5.1. -/
def sourceSize (s : String) : Nat :=
  Id.run do
    let mut n := 0
    let mut inWs := true
    for c in s.toList do
      if c.isWhitespace then
        inWs := true
      else
        if inWs && n > 0 then n := n + 1
        n := n + 1
        inWs := false
    return n

end Paclib
