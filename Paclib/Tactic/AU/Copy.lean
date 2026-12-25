import Paclib.Tactic.AU.Run

/-!
# A1, the antiunifier: route (c), the first instance's own proof (piece 3)

Sibling theorems (`card_filter_ne_x`, `card_filter_ne_y`, …) differ in a few values, and their
common generalisation is rarely proved by one call: it needs the proof the theorems already have.
Route (c) of SPEC §8 (A1) takes the first instance's proof, in source, and *replays* it on the
generalised statement, one H-form step at a time:

* each `have s : T := p` step gets the statement `T` with the first instance's values replaced
  by the lemma's parameters (`gen`), printed back in source form, and its proof is replayed in
  the same way, recursively;
* `show` lines (which only restate the goal, with the old values) are dropped;
* every other tactic is run as it is. When one fails (it relied on a value: `decide`, a case
  split over `Dir`), the goals it was given are closed by a call (`grind`, `simp_all`, `omega`),
  or else each becomes a **premise** of the lemma: the goal, closed over the local variables and
  hypotheses of the step that it needs (`∀ b : Beam n, b.dir ≠ x0 ↔ b.dir = x1 ∨ b.dir = x2`).
  The rest of the sequence is dropped.

Facts about the values alone that the first instance's proof uses (`Dir.Y ≠ Dir.Z`, by `decide`)
are offered as premises from the start (`x1 ≠ x2`), so the calls can use them; the ones the lemma
does without are dropped at the end.

The lemma is accepted only if the printed proof proves the printed statement (elaborated again,
as text), and each instance can supply its premises by a call; it is then checked once more when
it is inserted in the file.
-/

namespace Paclib.AU

open Lean Meta Elab Tactic ProofAU

/-- What route (c) needs about a declaration: its command and the text of its file. -/
structure DeclSrc where
  stx : Syntax
  src : String
  fileMap : FileMap

def findKind (s : Syntax) (k : SyntaxNodeKind) : Option Syntax := s.find? (·.getKind == k)

/-- The `set_option … in` prefixes of a declaration's command, outermost first: the option, its
value, and the prefix's text. -/
partial def declOptions (stx : Syntax) : Array (Name × DataValue × String) :=
  if stx.getKind == ``Lean.Parser.Command.in then
    let o := stx[0]
    let rest := declOptions stx[2]
    if o.getKind == ``Lean.Parser.Command.set_option then
      let n := o[1].getId
      let v := ((o[o.getNumArgs - 1].reprint.getD "").trimAscii).toString
      let dv : DataValue :=
        if v == "true" then .ofBool true else if v == "false" then .ofBool false
        else match v.toNat? with
          | some k => .ofNat k
          | none => .ofString ((v.dropPrefix "\"").dropSuffix "\"").toString
      #[(n, dv, s!"set_option {n} {v} in")] ++ rest
    else rest
  else #[]

/-- Run under a declaration's `set_option … in` prefixes. -/
def withDeclOptions {α : Type} (os : Array (Name × DataValue × String)) (k : MetaM α) : MetaM α :=
  if os.isEmpty then k else
    withOptions (fun o => os.foldl (fun o (n, v, _) => o.insert n v) o) k

/-- The names of the binders before the colon (`.anonymous` for `[C]` and `_`). -/
def sigBinderNames (stx : Syntax) : Option (Array Name) := do
  let sig ← findKind stx ``Parser.Command.declSig
  let mut out := #[]
  for b in sig[0].getArgs do
    let k := b.getKind
    if k == ``Parser.Term.instBinder then
      out := out.push (if b[1].getArgs.size > 0 then b[1][0].getId else .anonymous)
    else if k == ``Parser.Term.explicitBinder || k == ``Parser.Term.implicitBinder ||
        k == ``Parser.Term.strictImplicitBinder then
      for i in b[1].getArgs do out := out.push (if i.isIdent then i.getId else .anonymous)
    else out := out.push (if b.isIdent then b.getId else .anonymous)
  return out

/-- How many leading binders of the type are in scope in the proof: the binders before the
colon, after the variables and auto-bound implicits that precede them. -/
def numSigBinders (ty : Expr) (names : Array Name) : Option Nat := Id.run do
  let mut ls : Array (Name × BinderInfo) := #[]
  let mut e := ty
  while e.isForall do
    ls := ls.push (e.bindingName!, e.bindingInfo!)
    e := e.bindingBody!
  let k := names.size
  if ls.size < k then return none
  for v in [0:ls.size + 1 - k] do
    let ok := (List.range k).all fun j =>
      let (n, bi) := ls[v + j]!
      let m := names[j]!
      m.isAnonymous || n == m || n.eraseMacroScopes == m || (bi.isInstImplicit && m.isAnonymous)
    if ok then return some (v + k)
  return none

/-- The tactics of a tactic sequence. -/
def seqOf (seq : Syntax) : Option (Array Syntax) :=
  let inner := seq[0]
  if inner.getKind == ``Parser.Tactic.tacticSeq1Indented then some inner[0].getSepArgs
  else if inner.getKind == ``Parser.Tactic.tacticSeqBracketed then some inner[1].getSepArgs
  else none

/-- The tactics of a `by` block. -/
def tacsOf (b : Syntax) : Option (Array Syntax) :=
  if b.getKind != ``Parser.Term.byTactic then none else seqOf b[1]

/-- The body of a declaration, when it is `:= by …`. -/
def bodyTacs (stx : Syntax) : Option (Array Syntax) := do
  let v ← findKind stx ``Parser.Command.declValSimple
  tacsOf v[1]

/-- `have s : T := v`: its name, type and value. -/
def haveParts (t : Syntax) : Option (Name × Syntax × Syntax) := do
  guard (t.getKind == ``Parser.Tactic.tacticHave__)
  let d ← findKind t ``Parser.Term.letIdDecl
  guard d[1].getArgs.isEmpty
  guard (d[2].getArgs.size > 0)
  let id := d[0][0]
  guard id.isIdent
  return (id.getId, d[2][0][1], d[4])

def isShow (t : Syntax) : Bool :=
  t.getNumArgs > 0 && t[0].isAtom && t[0].getAtomVal == "show"

/-- The source text of a piece of syntax, and the column it starts at. -/
def srcOf (d : DeclSrc) (t : Syntax) : Option (String × Nat) := do
  let p ← t.getPos?
  let e ← t.getTailPos?
  -- `exact v` made for a proof term (`bodyTacs'`): its `exact` has no source
  let pre := if t.getKind == ``Parser.Tactic.exact && t.getNumArgs == 2 && t[0].isAtom &&
      t[0].getPos? == t[1].getPos? then "exact " else ""
  return (pre ++ String.Pos.Raw.extract d.src p e, (d.fileMap.toPosition p).column)

/-- The proof's tactics; a proof term `v` is the one tactic `exact v` (A2: sibling theorems
proved by terms are replayed too). -/
def bodyTacs' (stx : Syntax) : Option (Array Syntax) :=
  match bodyTacs stx with
  | some ts => some ts
  | none => do
    let v ← findKind stx ``Parser.Command.declValSimple
    let tm := v[1]
    guard (tm.getPos?.isSome && tm.getKind != ``Parser.Term.byTactic)
    -- the `exact` atom takes the term's position, so that the tactic has a source
    return #[Syntax.node .none ``Parser.Tactic.exact #[Syntax.atom (SourceInfo.fromRef tm) "exact", tm]]

def indentBy (n : Nat) : String := String.ofList (List.replicate n ' ')

/-! ## Generalising the first instance's statements -/

/-- Replace the first instance's values by the parameters: a closed value everywhere it occurs; a
value under binders (`fun i k => yBeam i k`) wherever its body matches, applied to what matched. -/
def gen (vals : Array (Expr × Expr)) (e : Expr) : MetaM Expr := withReducible do
  let mut e ← instantiateMVars e
  for (v, x) in vals do
    if !v.isLambda then
      let a ← kabstract e v
      e := a.instantiate1 x
    else
      e ← Meta.transform e (pre := fun s => do
        if s.hasLooseBVars || s.hasMVar then return .continue
        let saved ← saveState
        let (ms, _, b) ← lambdaMetaTelescope v
        if s.toHeadIndex != b.toHeadIndex || s.headNumArgs != b.headNumArgs then
          saved.restore; return .continue
        if ← isDefEq s b then
          let args ← ms.mapM instantiateMVars
          if args.all (!·.hasExprMVar) then
            saved.restore
            return .done (mkAppN x args)
        saved.restore
        return .continue)
  return e

/-- The body of a lambda, with loose bound variables. -/
def lamBody : Expr → Expr
  | .lam _ _ b _ => lamBody b
  | e => e

/-- A fact not worth offering: about a motive (a case split's eliminator), about `True` (a `simp`
proof's inner steps), or true of any values. -/
def junkFact (xs : Array Expr) (t : Expr) : MetaM Bool := do
  let hasMotive := (t.find? fun e => e.isForall && (Id.run do
    let mut d := e.bindingDomain!
    while d.isForall do d := d.bindingBody!
    return d.isSort)).isSome
  if hasMotive || (t.find? (·.isConstOf ``True)).isSome then return true
  let c ← mkForallFVars xs t
  if c.hasFVar then return false
  withLCtx {} {} do
    return (← tryTac c "intros; simp") || (← tryTac c "intros; grind")

/-- Facts about the values alone in the first instance's proof (`Dir.Y ≠ Dir.Z`): closed proofs
whose statements mention a value. -/
def valueFacts (e : Expr) (vals : Array (Expr × Expr)) (xs : Array Expr) (cap : Nat := 6) :
    MetaM (Array Expr) := do
  let heads : Array Name := vals.filterMap fun (v, _) =>
    if v.isLambda then (lamBody v).getAppFn.constName? else none
  let mentions (t : Expr) : Bool :=
    vals.any (fun (v, _) => !v.isLambda && (t.find? (· == v)).isSome) ||
    heads.any (fun h => (t.find? (·.isConstOf h)).isSome)
  let mut out : Array Expr := #[]
  let mut seen : Std.HashSet UInt64 := {}
  let mut todo : Array Expr := #[e]
  let mut visited := 0
  while !todo.isEmpty && visited < 20000 && out.size < cap do
    let s := todo.back!
    todo := todo.pop
    visited := visited + 1
    if seen.contains (hash s) then continue
    seen := seen.insert (hash s)
    if !s.hasLooseBVars && !s.hasFVar && !s.hasMVar && esize s 301 ≤ 300 && !s.isSort then
      try
        let t ← inferType s
        if (← isProp t) && mentions t then
          let t ← instantiateMVars t
          let g ← gen vals t
          if g != t && !(← out.anyM fun o => isDefEq o g) && !(← junkFact xs g) then out := out.push g
          continue
      catch _ => pure ()
    match s with
    | .app f a => todo := (todo.push a).push f
    | .lam _ t b _ | .forallE _ t b _ => todo := (todo.push b).push t
    | .letE _ t v b _ => todo := ((todo.push b).push v).push t
    | .mdata _ b => todo := todo.push b
    | .proj _ _ b => todo := todo.push b
    | _ => pure ()
  return out

/-! ## Replaying the proof -/

structure RSt where
  /-- the lemma's own binders: parameters, facts, the theorem's binders -/
  header : Array FVarId
  /-- `have` steps of the replayed proof (never closed over by a premise) -/
  steps : Array FVarId := #[]
  /-- lifted premises: the statement (over the header) and, when it is one line, the tactic text
  that proved it in the first instance (`intro …; rest`) -/
  prems : Array (Expr × Option String) := #[]
  calls : Nat := 0
  /-- A2, premises inside sub-terms: what the nested `by` blocks of a failing tactic could not
  prove (`a < x` for `(by simp; grind)`), stated over the header -/
  subPrems : Array Expr := #[]
  /-- A2: arguments of a failing tactic that are facts about a value that became a parameter
  (`cfg.B_in_ω`, `le_sup_left`), with what they must now prove: replaced in the second replay by
  the premise that proves it -/
  argFacts : Array (String × Expr) := #[]

abbrev RM := StateRefT RSt TermElabM

def withHb {α : Type} (hb : Nat) (k : TermElabM α) : TermElabM α :=
  withTheReader Core.Context (fun c => { c with maxHeartbeats := hb * 1000 }) (withCurrHeartbeats k)

def parseTac (s : String) : TermElabM Syntax := do
  match Parser.runParserCategory (← getEnv) `tactic s with
  | .ok stx => pure stx
  | .error e => throwError e

/-- Run a tactic on the goals: the goals it leaves, or none (and no change) if it fails. -/
def runOn (goals : List MVarId) (stx : Syntax) (hb : Nat := 200000) :
    TermElabM (Option (List MVarId)) := do
  let saved ← saveState
  let msgs ← Core.getMessageLog
  Core.resetMessageLog
  let r ← tryCatchRuntimeEx (withHb hb do
      let gs ← Term.withoutErrToSorry <| Tactic.run goals.head! (do setGoals goals; evalTactic stx)
      if (← Core.getMessageLog).hasErrors then return none
      for g in goals do
        if (← instantiateMVars (mkMVar g)).hasSyntheticSorry then return none
      pure (some gs))
    (fun _ => pure none)
  if r.isNone then saved.restore
  modifyThe Core.State fun s => { s with messages := msgs }
  return r

/-- Replace whole-word occurrences of `a` in `s` by `b`. -/
def replaceWord (s a b : String) : String := Id.run do
  let parts := s.splitOn a
  if parts.length ≤ 1 then return s
  let idc (c : Char) : Bool := c.isAlphanum || c == '_' || c == '\'' || c == '.' || c.toNat > 127 && c != '⟨' && c != '⟩' && c != '→' && c != '∧'
  let mut out := parts[0]!
  for i in [1:parts.length] do
    let before := out.back
    let after := parts[i]!.front
    let ok := (out.isEmpty || !idc before) && (parts[i]!.isEmpty || !idc after)
    out := out ++ (if ok then b else a) ++ parts[i]!
  return out

/-- The tactic text with each value that became a parameter, where its text occurs, replaced by
the parameter's name; when that runs on the goals, the text and the goals it leaves. -/
def substVals (goals : List MVarId) (txt : String) (col : Nat) (vals : Array (Expr × Expr))
    (argFacts : Array (String × Expr) := #[]) :
    TermElabM (Option (String × List MVarId)) := do
  let mut t := txt
  -- arguments that the premises now stand for (second replay): by the premise's name
  for (s, T) in argFacts do
    let lctx ← goals.head!.withContext getLCtx
    let some d ← goals.head!.withContext <| lctx.findDeclM? fun d => do
        if d.isImplementationDetail then return none
        if ← isDefEq d.type T then return some d else return none
      | continue
    t := replaceWord t s d.userName.toString
  for (v, x) in vals do
    let .fvar f := x | continue
    let some d := (← getLCtx).find? f | continue
    let vs := (← ppExpr v).pretty 1000
    if vs.length < 2 || vs.contains '\n' then continue
    t := replaceWord t vs d.userName.toString
  if t == txt then return none
  -- parsed at the tactic's own column, so that the lines below it keep their place
  let .ok stx := Parser.runParserCategory (← getEnv) `tactic (indentBy col ++ t) | return none
  match ← runOn goals stx with
  | some gs =>
    trace s!"copy: with the parameters' names: {t.take 120}"
    return some (t, gs)
  | none => return none

/-- The `sorryAx` applications in a term. -/
partial def sorriesIn (e : Expr) (acc : Array Expr := #[]) : Array Expr :=
  if e.getAppFn.isConstOf ``sorryAx then acc.push e else
  match e with
  | .app f a => sorriesIn a (sorriesIn f acc)
  | .lam _ t b _ | .forallE _ t b _ => sorriesIn b (sorriesIn t acc)
  | .letE _ t v b _ => sorriesIn b (sorriesIn v (sorriesIn t acc))
  | .mdata _ b | .proj _ _ b => sorriesIn b acc
  | _ => acc

/-- The goals that the nested `by` blocks of a failing tactic leave unproved, over the header
alone: the tactic is run with each block `by X` as `by first | (X) | sorry`, and the statements
of the `sorry`s are read off the proof. Nothing is changed. -/
def probeSub (goals : List MVarId) (t : Syntax) (header : Array FVarId) : TermElabM (Array Expr) := do
  -- first the goal before each block's last tactic (`a < x ∧ x < b` after `simp`), so that the
  -- block's own tactics use the premise; then the block's goal
  let deep ← t.replaceM fun s => do
    if s.getKind == ``Parser.Term.byTactic then
      let sq := s[1][0]
      if sq.getKind == ``Parser.Tactic.tacticSeq1Indented then
        let args := sq[0].getArgs
        let some i := (List.range args.size).reverse.find? (fun i => !args[i]!.isAtom && args[i]!.getKind != nullKind)
          | return none
        let last : TSyntax `tactic := ⟨args[i]!⟩
        let w ← `(tactic| first | ($last:tactic) | sorry)
        return some (s.setArg 1 (s[1].setArg 0 (sq.setArg 0 (sq[0].setArgs (args.set! i w)))))
    return none
  let whole ← t.replaceM fun s => do
    if s.getKind == ``Parser.Term.byTactic then
      let inner : TSyntax ``Parser.Tactic.tacticSeq := ⟨s[1]⟩
      return some (← `(by first | ($inner) | sorry))
    return none
  if whole == t then
    trace "copy: probe: no nested `by`"
    return #[]
  let r ← probeWith goals deep header
  if !r.isEmpty then return r
  probeWith goals whole header
where
  probeWith (goals : List MVarId) (t' : Syntax) (header : Array FVarId) : TermElabM (Array Expr) := do
    let saved ← saveState
    let msgs ← Core.getMessageLog
    Core.resetMessageLog
    let r ← tryCatchRuntimeEx (withHb 200000 do
        let gs ← Tactic.run goals.head! (do setGoals goals; evalTactic t')
        if (← Core.getMessageLog).hasErrors then
          trace s!"copy: probe: {← (← Core.getMessageLog).toList.mapM fun m => m.data.toString}"
          return #[]
        let mut out : Array Expr := #[]
        for g in goals do
          let e ← instantiateMVars (mkMVar g)
          -- (the goals the tactic leaves are metavariables in it)
          if e.hasSyntheticSorry then
            trace "copy: probe: an error inside"
            return #[]
          for s in (sorriesIn e).filter (!·.hasLooseBVars) do
            let T ← instantiateMVars (← inferType s)
            -- a labelled `sorry` is `sorryAx (Name → T) _ name`
            let T := if T.isForall && T.bindingDomain!.isConstOf ``Name then T.bindingBody! else T
            if T.hasLooseBVars || T.hasExprMVar then return #[]
            if !(← isProp T) then return #[]
            let ok := !T.hasAnyFVar (fun f => !header.contains f)
            if !ok then
              trace s!"copy: probe: not over the header: {← ppStr T 200}"
              return #[]
            unless ← out.anyM (isDefEq · T) do out := out.push T
        trace s!"copy: probe: {out.size} premises; goals left {gs.length}"
        pure out)
      (fun e => do trace s!"copy: probe: {← e.toMessageData.toString}"; pure #[])
    saved.restore
    modifyThe Core.State fun s => { s with messages := msgs }
    return r

/-- Milliseconds spent probing for premises inside sub-terms, in this process: probing stops at
`probeBudgetMs`, so that it does not take the time of the antiunifier's other pairs. -/
initialize probeMsRef : IO.Ref Nat ← IO.mkRef 0

def probeBudgetMs : Nat := 40000

/-- Runs a probe within the budget; `#[]` when the budget is spent. -/
def withProbeBudget {α : Type} (k : TermElabM (Array α)) : TermElabM (Array α) := do
  if (← probeMsRef.get) ≥ probeBudgetMs then return #[]
  let t0 ← IO.monoMsNow
  let r ← k
  probeMsRef.modify (· + ((← IO.monoMsNow) - t0))
  return r

/-- The identifiers of a piece of syntax, in order. -/
partial def identsOf (s : Syntax) (acc : Array Syntax := #[]) : Array Syntax :=
  if s.isIdent then acc.push s else s.getArgs.foldl (fun a c => identsOf c a) acc

/-- The identifiers of a piece of syntax that are arguments, not the function of an application. -/
partial def argIdentsOf (s : Syntax) (acc : Array Syntax := #[]) : Array Syntax :=
  if s.isIdent then acc.push s
  else if s.getKind == ``Parser.Term.app then s[1].getArgs.foldl (fun a c => argIdentsOf c a) (argHead s[0] acc)
  else s.getArgs.foldl (fun a c => argIdentsOf c a) acc
where
  argHead (f : Syntax) (acc : Array Syntax) : Array Syntax :=
    if f.isIdent then acc else argIdentsOf f acc

/-- Arguments of a failing tactic that must become premises: the tactic is run with them as
`sorry`, first all the local facts about the values that became parameters (`cfg.B_in_ω` for
`cfg.B`), then each other identifier alone (`le_sup_left`); what the `sorry`s stand for, over the
header, with the identifiers' text. -/
def probeArgs (goals : List MVarId) (t : Syntax) (header : Array FVarId) (vals : Array (Expr × Expr)) :
    TermElabM (Array (String × Expr)) := do
  let ids := (argIdentsOf t).filter (·.getPos?.isSome)
  trace s!"copy: probe args: {ids.size} identifiers"
  if ids.isEmpty || ids.size > 60 then return #[]
  let g := goals.head!
  -- proofs among the arguments; the facts about values: proofs of statements naming a value
  let mut factIds : Array Syntax := #[]
  let mut proofIds : Array Syntax := #[]
  -- a hypothesis the replayed proof made itself (`h` of `have h := cfg.h_acute_ABC`) is not
  -- such a fact: as a premise it would state what the instance proves
  let lctx ← g.withContext getLCtx
  let ids := ids.filter fun i => match lctx.findFromUserName? i.getId.getRoot with
    | some d => header.contains d.fvarId
    | none => true
  for i in ids do
    let kind ← g.withContext <| withoutModifyingState do
      try
        let e ← Term.withoutErrToSorry <| Term.elabTerm i none
        let T ← instantiateMVars (← inferType e)
        let T ← instantiateForall T (← forallMetaTelescope T).1
        if !(← isProp T) then return 0
        if T.hasExprMVar then return 1
        return if vals.any (fun (v, _) => !v.isFVar && (T.find? (· == v)).isSome) then 2 else 1
      catch _ => return 0
    if kind == 2 then factIds := factIds.push i
    if kind ≥ 1 then proofIds := proofIds.push i
  let tryWith (rep : Array Syntax) : TermElabM (Option (Array (String × Expr))) := do
    let mut out : Array (String × Expr) := #[]
    -- all at once, reading each `sorry`'s statement in order of the identifiers
    let srep ← `(term| sorry)
    let t' := Id.run <| t.replaceM fun s => pure (if rep.contains s then some srep.raw else none)
    let Ts ← probeOne goals t' header
    trace s!"copy: probe args {rep.map (·.getId)}: {Ts.size}"
    if Ts.size != rep.size then return none
    for (i, T) in rep.zip Ts do out := out.push (i.getId.toString, T)
    return some out
  if !factIds.isEmpty then
    if let some r ← tryWith factIds then return r
  for i in proofIds.extract 0 3 do
    if factIds.contains i then continue
    if let some r ← tryWith #[i] then return r
  return #[]
where
  /-- the statements of the `sorry`s in the proof the tactic gives, in order -/
  probeOne (goals : List MVarId) (t' : Syntax) (header : Array FVarId) : TermElabM (Array Expr) := do
    let saved ← saveState
    let msgs ← Core.getMessageLog
    Core.resetMessageLog
    let r ← tryCatchRuntimeEx (withHb 200000 do
        let _ ← Tactic.run goals.head! (do setGoals goals; evalTactic t')
        if (← Core.getMessageLog).hasErrors then
          trace s!"copy: probe args: {← (← Core.getMessageLog).toList.take 2 |>.mapM fun m => m.data.toString}"
          return #[]
        let mut out : Array Expr := #[]
        for g in goals do
          let e ← instantiateMVars (mkMVar g)
          if e.hasSyntheticSorry then
            trace "copy: probe args: an error inside"
            return #[]
          for s in sorriesIn e do
            if s.hasLooseBVars then
              trace s!"copy: probe args: under binders: {← ppStr s 200}"
              return #[]
            let T ← instantiateMVars (← inferType s)
            let T := if T.isForall && T.bindingDomain!.isConstOf ``Name then T.bindingBody! else T
            if T.hasLooseBVars || T.hasExprMVar || !(← isProp T) then
              trace s!"copy: probe args: not a closed statement: {← ppStr T 200}"
              return #[]
            if T.hasAnyFVar (fun f => !header.contains f) then
              trace s!"copy: probe args: not over the header: {← ppStr T 200}"
              return #[]
            out := out.push T
        pure out)
      (fun _ => pure #[])
    saved.restore
    modifyThe Core.State fun s => { s with messages := msgs }
    return r

def fallbackCalls : List String := ["grind", "simp_all", "omega"]

/-- Close a goal by one call that uses the local hypotheses (the facts among them). -/
def closeByCall (g : MVarId) : TermElabM (Option String) := do
  for tac in fallbackCalls do
    let saved ← saveState
    if let some [] ← runOn [g] (← parseTac tac) 50000 then return some tac
    saved.restore
  return none

def accessible (n : Name) : Bool :=
  !n.isAnonymous && !n.hasMacroScopes && !n.isInaccessibleUserName

/-- Make the goal a premise of the lemma: closed over the local variables it needs and the
hypotheses about them, and used by `exact hPi …`. -/
def liftGoal (g : MVarId) (rest : Option String) : RM String := do
  let st ← get
  let (P, args, names) ← g.withContext do
    let lctx ← getLCtx
    let T ← instantiateMVars (← g.getType)
    let locals := lctx.foldl (init := #[]) fun acc d =>
      if d.isImplementationDetail || st.header.contains d.fvarId || st.steps.contains d.fvarId then acc
      else acc.push d
    let mut data : Array LocalDecl := #[]
    for d in locals.reverse do
      if ← isProp d.type then continue
      if T.containsFVar d.fvarId || data.any (fun d' => d'.type.containsFVar d.fvarId ||
          (d'.value?.map (·.containsFVar d.fvarId)).getD false) then
        data := data.push d
    data := data.reverse
    let inScope (t : Expr) : Bool :=
      !t.hasAnyFVar (fun f => !(st.header.contains f || data.any (·.fvarId == f)))
    let mut chosen : Array LocalDecl := #[]
    for d in locals do
      if data.any (·.fvarId == d.fvarId) then chosen := chosen.push d
      else if (← isProp d.type) && inScope (← instantiateMVars d.type) then chosen := chosen.push d
    let P ← instantiateMVars (← mkForallFVars (chosen.map (·.toExpr)) T)
    if P.hasMVar || P.hasAnyFVar (fun f => !st.header.contains f) then
      throwError "a premise is not closed"
    let mut args := #[]
    for d in chosen do
      if d.isLet then continue
      if ← isProp d.type then args := args.push "(by assumption)"
      else args := args.push (if accessible d.userName then d.userName.toString else "_")
    let names := chosen.map fun d => if accessible d.userName then d.userName.toString else "_"
    pure (P, args, names)
  g.admit
  let i := st.prems.size
  let inst := rest.map fun r => if names.isEmpty then r else s!"intro {" ".intercalate names.toList}; {r}"
  modify fun s => { s with prems := s.prems.push (P, inst) }
  return s!"exact hP{i}" ++ String.join (args.toList.map (" " ++ ·))

def closeOrLift (g : MVarId) (rest : Option String) : RM String := do
  trace s!"copy: closing {← ppGoal g}"
  if let some c ← closeByCall g then
    trace s!"copy: closed by {c}"
    modify fun s => { s with calls := s.calls + 1 }
    return c
  liftGoal g rest

def bullets (col : Nat) (cs : List String) : Array String :=
  match cs with
  | [c] => #[indentBy col ++ c]
  | _ => cs.toArray.map (indentBy col ++ "· " ++ ·)

/-- Replay a tactic sequence of the first instance on the generalised goal `g`; the lines of
the lemma's proof (each tactic at its original column). -/
partial def replay (d : DeclSrc) (vals : Array (Expr × Expr)) (tacs : Array Syntax) (g : MVarId) :
    RM (Array String) := do
  let mut lines : Array String := #[]
  let mut goals : List MVarId := [g]
  let col0 := ((tacs[0]?).bind (srcOf d ·)).map (·.2) |>.getD 2
  let mut k := 0
  let mut split : Option (Term.SavedState × RSt × List MVarId × Nat × Nat) := none
  while k < tacs.size do
    let t := tacs[k]!
    if goals.isEmpty then break
    if isShow t then
      k := k + 1
      continue
    let some (txt, col) := srcOf d t | throwError "no source"
    -- `classical` takes the rest of the block: replay it inside
    if t.getKind == ``Parser.Tactic.classical && goals.length == 1 then
      if let some inner := seqOf t[1] then
        let sub ← Tactic.classical (replay d vals inner goals.head!)
        return (lines.push (indentBy col ++ "classical")) ++ sub
    -- a bullet: its sequence on the main goal
    if t.getKind == ``Lean.cdot then
      if let some inner := seqOf t[1] then
        let sub ← replay d vals inner goals.head!
        lines := (lines.push (indentBy col ++ "·")) ++ sub
        goals := goals.tail!
        k := k + 1
        continue
    if let some (id, tyS, valS) := haveParts t then
      let g0 := goals.head!
      -- the step's statement, generalised; when it does not elaborate on the general goal (it
      -- names a value's type) or does not print back, the rest is closed or lifted from here
      let saved : Term.SavedState ← (saveState : TermElabM _)
      let msgs ← Core.getMessageLog
      Core.resetMessageLog
      let stmt? ← tryCatchRuntimeEx (g0.withContext <| withHb 200000 <| Term.withoutErrToSorry do
          let T ← Term.elabType tyS
          Term.synthesizeSyntheticMVarsNoPostponing
          let T ← instantiateMVars T
          if T.hasSyntheticSorry || T.hasExprMVar || (← Core.getMessageLog).hasErrors then
            return none
          let T' ← gen vals T
          let some s ← ppSrc T' (asType := true) | return none
          return some (T', s))
        (fun _ => pure none)
      modifyThe Core.State fun st => { st with messages := msgs }
      let some (T', tyText) := stmt? | do
        trace s!"copy: step {id} does not carry over"
        (saved.restore : TermElabM Unit)
        return ← finishWith goals lines k col split
      let m ← g0.withContext (mkFreshExprSyntheticOpaqueMVar T')
      match tacsOf valS with
      | some ts =>
        let sub ← replay d vals ts m.mvarId!
        lines := (lines.push (indentBy col ++ s!"have {id} : {tyText} := by")) ++ sub
      | none =>
        let some (vt, _) := srcOf d valS | throwError "no source"
        let saved : Term.SavedState ← (saveState : TermElabM _)
        let ok ← tryCatchRuntimeEx (m.mvarId!.withContext do
            let e ← withHb 200000 <| Term.withoutErrToSorry do
              let e ← Term.elabTermEnsuringType valS T'
              Term.synthesizeSyntheticMVarsNoPostponing
              instantiateMVars e
            if e.hasExprMVar || e.hasSyntheticSorry then return false
            m.mvarId!.assign e
            return true)
          (fun _ => pure false)
        if ok then
          lines := lines.push (indentBy col ++ s!"have {id} : {tyText} := {vt}")
        else
          (saved.restore : TermElabM Unit)
          let c ← closeOrLift m.mvarId! none
          lines := (lines.push (indentBy col ++ s!"have {id} : {tyText} := by")).push (indentBy (col + 2) ++ c)
      let g1 ← g0.assert id T' m
      let (fv, g2) ← g1.intro1P
      modify fun s => { s with steps := s.steps.push fv }
      goals := g2 :: goals.tail!
      k := k + 1
      continue
    let before : Term.SavedState ← (saveState : TermElabM _)
    let rBefore ← get
    match ← runOn goals t with
    | some gs =>
      if goals.length == 1 && gs.length > 1 then
        split := some (before, rBefore, goals, lines.size, k)
      lines := lines.push (indentBy col ++ txt)
      goals := gs
      k := k + 1
    | none =>
      -- A2: the tactic's text names a value that became a parameter (`⟨I.a - a, …⟩` for
      -- `x0'`): the text with the parameter's name in its place
      if let some (txt', gs) ← substVals goals txt col vals (← get).argFacts then
        lines := lines.push (indentBy col ++ txt')
        goals := gs
        k := k + 1
        continue
      -- what its nested `by` blocks could not prove, for a second replay with it as premises
      trace s!"copy: fails at {txt.take 120}"
      let header := (← get).header
      let sub ← withProbeBudget (probeSub goals t header)
      if !sub.isEmpty then
        trace s!"copy: premises inside the tactic: {← sub.mapM fun T => ppStr T 200}"
        modify fun s => { s with subPrems := s.subPrems ++ sub }
      else
        let args ← withProbeBudget (probeArgs goals t header vals)
        if !args.isEmpty then
          trace s!"copy: premises for arguments: {← args.mapM fun (n, T) => do return s!"{n} : {← ppStr T 200}"}"
          modify fun s => { s with subPrems := s.subPrems ++ args.map (·.2), argFacts := s.argFacts ++ args }
      return ← finishWith goals lines k col split
  if !goals.isEmpty then
    return ← finishWith goals lines tacs.size col0 split
  return lines
where
  /-- the text of the tactics from `i` on, on one line -/
  restFrom (i : Nat) : Option String :=
    let restT := ((tacs.extract i tacs.size).filter (!isShow ·)).filterMap (srcOf d ·)
    if !restT.isEmpty && restT.all (fun (s, _) => !s.contains '\n') then
      some ("; ".intercalate (restT.toList.map (·.1))) else none
  /-- Goals the sequence did not close from tactic `k` on: when they are the arms of a split
  (`cases h : b.dir <;> simp`), the one goal before the split; else each goal. -/
  finishWith (goals : List MVarId) (lines : Array String) (k col : Nat)
      (split : Option (Term.SavedState × RSt × List MVarId × Nat × Nat)) : RM (Array String) := do
    if goals.length > 1 then
      if let some (sv, rs, gs, n, i) := split then
        (sv.restore : TermElabM Unit)
        set rs
        let colI := ((tacs[i]?).bind (srcOf d ·)).map (·.2) |>.getD col
        let c ← closeOrLift gs.head! (restFrom i)
        return (lines.extract 0 n).push (indentBy colI ++ c)
    let rest := if goals.length == 1 then restFrom k else none
    let mut cs := []
    for g' in goals do cs := cs ++ [← closeOrLift g' rest]
    return lines ++ bullets col cs

/-! ## The lemma -/

/-- Every binder explicit except instance binders (as `finish` does). -/
def explicitAll : Expr → Expr
  | .forallE x t b bi => .forallE x t (explicitAll b) (if bi == .instImplicit then bi else .default)
  | .letE x t v b nd => .letE x t v (explicitAll b) nd
  | e => e

structure CopyOut where
  stmt : Expr
  source : String
  body : String
  name : String
  apps : Array String
  facts : Nat
  premises : Nat
  calls : Nat
  shallow : Bool
  lemmas : Array Name

/-- Proofs, by one call, of a statement an instance has to supply. -/
def firstProof (t : Expr) (extra : List String) : MetaM (Option String) := do
  for c in extra ++ ["decide", "simp", "grind", "omega", "norm_num", "intros; simp_all", "intros; grind"] do
    if ← tryTac t c then return some c
  return none

/-- Why the tactic text does not prove `t` (for the trace): its error messages and the goals left. -/
def tacErrors (t : Expr) (s : String) : MetaM String := withoutModifyingState do
  let .ok stx := Parser.runParserCategory (← getEnv) `tactic s!"({s})" | return "does not parse"
  let msgs ← Core.getMessageLog
  Core.resetMessageLog
  let r ← tryCatchRuntimeEx (withTheReader Core.Context (fun c => { c with maxHeartbeats := 400000 * 1000 }) <|
      withCurrHeartbeats do
        let mv ← mkFreshExprMVar t
        let gs ← (Tactic.run mv.mvarId! (Tactic.evalTactic stx)).run'
        let ms ← (← Core.getMessageLog).toList.mapM fun m => do
          return s!"{m.pos.line}:{m.pos.column}: {← m.data.toString}"
        let gs ← gs.mapM fun g => do return toString (← ppGoal g)
        return s!"errors: {ms}\ngoals left: {gs}")
    (fun e => do return s!"exception: {← e.toMessageData.toString}")
  modifyThe Core.State fun st => { st with messages := msgs }
  return r

def noCopy {α : Type} (i : Nat) : MetaM (Option α) := do
  trace s!"copy: no ({i})"
  return none

/-- The theorem's binders a value under binders is a function of, by name (`fun E E' i => E i`
over the binders `E`, `E'`, `i`), when it is a function of them alone. -/
def overBinders (v : Expr) (bs : Array Expr) : MetaM (Option (Array Expr)) := do
  let mut e := v
  let mut ys := #[]
  while e.isLambda do
    let n := e.bindingName!
    let mut found := none
    for b in bs do
      if (← b.fvarId!.getDecl).userName == n then found := some b
    let some b := found | return none
    ys := ys.push b
    e := e.bindingBody!
  try
    check (v.beta ys)
    return some ys
  catch _ => return none

/-- Route (c) for a pair of sibling theorems whose statements anti-unify to `g`. -/
def copyRoute (g : Gen) (c1 c2 : AUnit) (d1 d2 : DeclSrc) (sc1 sc2 : DeclScope) :
    MetaM (Option CopyOut) := do
  unless g.kinds.all (· == "hole") && !g.xs.isEmpty && g.xs.size ≤ 4 do return (← noCopy 10)
  -- only the parameters: the shared context holds every binder of the file
  withLCtx (subLCtx g.lctx (g.xs.map (·.fvarId!))) {} do
  let env ← getEnv
  for x in g.xs do
    let t ← inferType x
    if t.isSort || (← isClass? t).isSome then return (← noCopy 14)
  let some n1 := (sigBinderNames d1.stx).bind (numSigBinders c1.type) | return (← noCopy 1)
  let some n2 := (sigBinderNames d2.stx).bind (numSigBinders c2.type) | return (← noCopy 2)
  let some tacs := bodyTacs' d1.stx | return (← noCopy 3)
  let col0 := ((tacs[0]?).bind (srcOf d1 ·)).map (·.2) |>.getD 2
  forallBoundedTelescope g.concl n1 fun bs body => do
    if bs.size != n1 then return (← noCopy 16)
    -- the conclusion must not be a bare parameter
    if let .fvar f := (conclusion body).getAppFn then
      if g.xs.any (·.fvarId! == f) then
        trace s!"copy: the conclusion is a parameter: {← ppExpr body}"
        return (← noCopy 17)
    -- each value with what replaces it: a closed value by its parameter; a value that is a
    -- function of the theorem's binders (`E i`) by the parameter applied to them; any other
    -- value under binders by matching its body
    -- A2, binders before the colon: a parameter whose value is a function of the theorem's
    -- binders (`fun V Pt … => cfg.A`) is lowered to a plain parameter after those binders, so the
    -- lemma reads `∀ V Pt … (x0 : Pt)` rather than `∀ (x0 : (V : Type) → … → Pt)`
    let mut lowerAt : Array (Expr × Array Nat) := #[]
    for (v, x) in g.v1.zip g.xs do
      if v.isLambda then
        if let some ys ← overBinders v bs then
          if !ys.isEmpty then
            lowerAt := lowerAt.push (x, ys.filterMap fun y => bs.idxOf? y)
    let lowTys ← lowerAt.mapM fun (x, is) => do
      return (x.fvarId!, ← instantiateForall (← inferType x) (is.map (bs[·]!)))
    withLocalDeclsD (lowTys.mapIdx fun i (f, ty) => (Name.mkSimple s!"x{i}'", fun _ => pure ty)) fun lows => do
    let lowOf (x : Expr) : Option (Expr × Array Expr) := Id.run do
      for i in [0:lowerAt.size] do
        if lowerAt[i]!.1 == x then return some (lows[i]!, lowerAt[i]!.2.map (bs[·]!))
      return none
    let body := body.replace fun e =>
      match lowOf e.getAppFn with
      | some (l, ys) => if e.getAppArgs == ys then some l else none
      | none => none
    let mut vals : Array (Expr × Expr) := #[]
    for (v, x) in g.v1.zip g.xs do
      if !v.isLambda then
        vals := vals.push (v, x)
        continue
      match ← overBinders v bs with
      | some ys => vals := vals.push (v.beta ys, (lowOf x).map (·.1) |>.getD (mkAppN x ys))
      | none =>
        -- a bound variable (`fun i j => j`) matches anything: left as it is in the steps
        unless (lamBody v).getAppFn.isBVar do vals := vals.push (v, x)
    -- the lemma's binders in dependency order: plain parameters, the theorem's binders, the lowered
    -- parameters, each as early as its type allows
    let plain := g.xs.filter fun x => (lowOf x).isNone
    let pref := plain ++ bs ++ lows
    let mut order : Array Expr := #[]
    let mut left := pref
    while !left.isEmpty do
      let mut picked := none
      for c in left do
        let ty ← instantiateMVars (← inferType c)
        if !ty.hasAnyFVar (fun f => left.any (·.fvarId! == f)) then picked := some c; break
      let some c := picked | return (← noCopy 23)
      order := order.push c
      left := left.filter (· != c)
    let facts0 ← valueFacts c1.e vals (plain ++ lows)
    -- A2: premises inside sub-terms. When the replay finds goals of nested `by` blocks that it
    -- cannot prove over the parameters (`a < x`), they are added to the facts and it is replayed
    -- again, with them in context
    withLocalDeclsD (facts0.mapIdx fun i t => (Name.mkSimple s!"hv{i}", fun _ => pure t)) fun fs0 => do
    let mv0 ← mkFreshExprSyntheticOpaqueMVar body
    let (lines0, st0) ← withScope sc1 <|
      ((replay d1 vals tacs mv0.mvarId!).run { header := (order ++ fs0).map (·.fvarId!) }).run'
    let ok (T : Expr) : Bool := !T.hasAnyFVar (fun f => fs0.any (·.fvarId! == f))
    let sub := st0.subPrems.filter ok
    let useSub := st0.prems.size > 0 && !sub.isEmpty && sub.size ≤ 4
    let extra := if useSub then sub else #[]
    let facts := facts0 ++ extra
    withLocalDeclsD (extra.mapIdx fun i t => (Name.mkSimple s!"hv{facts0.size + i}", fun _ => pure t)) fun fsX => do
    let fs := fs0 ++ fsX
    let (lines, st) ← if useSub then do
        let mv ← mkFreshExprSyntheticOpaqueMVar body
        let header := (order ++ fs).map (·.fvarId!)
        withScope sc1 <| ((replay d1 vals tacs mv.mvarId!).run
          { header, argFacts := st0.argFacts.filter (ok ·.2) }).run'
      else pure (lines0, st0)
    if st.prems.size > 4 then return (← noCopy 18)
    withLocalDeclsD (st.prems.mapIdx fun i (P, _) => (Name.mkSimple s!"hP{i}", fun _ => pure P)) fun ps => do
    for p in ps do
      if ← isDefEq (← inferType p) body then return (← noCopy 19)
    let bname (y : Expr) : MetaM String := do
      let n := (← y.fvarId!.getDecl).userName
      return if accessible n then n.toString else "_"
    let mkStmtO (order fk : Array Expr) : MetaM Expr := do
      tidyStmt (explicitAll (← mkForallFVars (order ++ fk ++ ps) body))
    let mkTextO (order fk : Array Expr) : MetaM String := do
      let names ← (order ++ fk ++ ps).mapM bname
      return "\n" ++ indentBy col0 ++ "intro " ++ " ".intercalate names.toList ++ "\n" ++
        "\n".intercalate lines.toList ++ "\n"
    let provesO (order fk : Array Expr) : MetaM Bool := do
      withLCtx {} {} <| withScope sc1 <| tryTac (← mkStmtO order fk) (← mkTextO order fk) 400000
    let mkStmt (fk : Array Expr) : MetaM Expr := mkStmtO order fk
    let mkText (fk : Array Expr) : MetaM String := mkTextO order fk
    let proves (fk : Array Expr) : MetaM Bool := provesO order fk
    trace s!"copy: {st.prems.size} premises, {st.calls} calls; statement {← ppStr (← mkStmt fs) 600}\n{← mkText fs}"
    unless ← proves fs do
      if (← IO.getEnv "PACLIB_AU_TRACE").isSome then
        trace (← withLCtx {} {} <| withScope sc1 <| tacErrors (← mkStmt fs) (← mkText fs)) return (← noCopy 12)
    -- facts the proof does without
    let mut fk := fs
    for f in fs do
      let fewer := fk.filter (· != f)
      if ← proves fewer then fk := fewer
    -- A2: the theorem's binders the lemma does without (`I`, `haa` once the point is a
    -- parameter with its own premise); a binder some other binder's type mentions stays
    let mut order := order
    if !lows.isEmpty || !facts.isEmpty then
      for b in bs.reverse do
        let rest := order.filter (· != b)
        let mut used := body.containsFVar b.fvarId!
        for o in rest ++ fk ++ ps do
          if (← instantiateMVars (← inferType o)).containsFVar b.fvarId! then used := true
        if used then continue
        if ← provesO rest fk then order := rest
    let stmt ← mkStmtO order fk
    let body' ← mkTextO order fk
    let some source ← withLCtx {} {} <| withScope sc1 <| ppSrc stmt (asType := true) | return (← noCopy 4)
    let shallow ← withLCtx {} {} <| withScope sc1 do
      pure ((← tryTac stmt "intros; grind") || (← tryTac stmt "intros; simp"))
    let name := nameFor env stmt
    let factTs ← fk.mapM inferType
    -- each instance: the lemma applied to its values, facts, binders and premises
    let appFor (c : AUnit) (vs : Array Expr) (sc : DeclScope) (ni : Nat) : MetaM (Option String) :=
      withLCtx {} {} <| withScope sc <| forallBoundedTelescope c.type n1 fun ys concl => do
        if ys.size != n1 then return (← noCopy 20)
        -- each lowered parameter's value: the instance's value at its own binders
        let lowVs := lowerAt.map fun (x, is) =>
          match g.xs.idxOf? x with
          | some i => (vs[i]!).beta (is.map (ys[·]!))
          | none => x
        let sub (e : Expr) : Expr := e.replaceFVars (g.xs ++ bs ++ lows) (vs ++ ys ++ lowVs)
        unless ← isDefEq (sub body) concl do return (← noCopy 13)
        let mut args := #[]
        -- the instance's binders: by name when they are in scope in its proof, else bound here
        let mut lams := #[]
        for o in order do
          if let some j := bs.idxOf? o then
            let dcl ← ys[j]!.fvarId!.getDecl
            if dcl.binderInfo.isInstImplicit then
              if j ≥ ni then return (← noCopy 21)
              continue
            if j < ni then args := args.push (← bname ys[j]!)
            else
              let n := if accessible dcl.userName then dcl.userName.toString else s!"y{j}"
              lams := lams.push n
              args := args.push n
          else
            let v := if let some i := lows.idxOf? o then lowVs[i]! else
              match g.xs.idxOf? o with
              | some i => vs[i]!
              | none => o
            let some t ← ppSrc v (maxLen := 300) | return (← noCopy 5)
            args := args.push (paren t)
        for F in factTs do
          let some p ← firstProof (sub F) [] | return (← noCopy 6)
          args := args.push s!"(by {p})"
        for (P, rest) in st.prems do
          let some p ← firstProof (sub P) rest.toList | return (← noCopy 7)
          args := args.push s!"(by {p})"
        -- binders in scope beyond the lemma's own: applied to the rest of its statement
        if ni > n1 then
          let extra ← forallBoundedTelescope concl (ni - n1) fun zs _ => zs.mapM bname
          if extra.size != ni - n1 then return (← noCopy 22)
          args := args ++ extra
        let app := " ".intercalate (name :: args.toList)
        return some (if lams.isEmpty then app else s!"fun {" ".intercalate lams.toList} => {app}")
    let some a1 ← appFor c1 g.v1 sc1 n1 | return (← noCopy 8)
    let some a2 ← appFor c2 g.v2 sc2 n2 | return (← noCopy 9)
    return some { stmt, source, body := body', name, apps := #[a1, a2], facts := fk.size,
                  premises := st.prems.size, calls := st.calls, shallow,
                  lemmas := instanceLemmas env c1.e c2.e }

/-! ## Steps -/

/-- The `have` tactics of a declaration, in order, with the top-level ones marked. -/
partial def haveSteps (stx : Syntax) : Array (Name × Syntax × Bool) := Id.run do
  let top : Array Syntax := ((bodyTacs stx).getD #[]).flatMap fun t =>
    if t.getKind == ``Parser.Tactic.classical then (seqOf t[1]).getD #[t] else #[t]
  let rec go (s : Syntax) (acc : Array (Name × Syntax × Bool)) : Array (Name × Syntax × Bool) :=
    let acc := match haveParts s with
      | some (id, _, v) => acc.push (id, v, top.contains s)
      | none => acc
    s.getArgs.foldl (fun a c => go c a) acc
  return go stx #[]

/-- The proof (value syntax) of a step unit in its declaration's source. -/
def stepValue (d : DeclSrc) (u : AUnit) : Option Syntax :=
  let all := haveSteps d.stx
  let named := all.filter (·.1.toString == u.name)
  if u.name == u.step then
    (named.filter (·.2.2)).toList[u.stepOcc]? |>.map (·.2.1)
  else if named.size == 1 then some named[0]!.2.1 else none

/-- Route (c) for a pair of steps (in one theorem or two) whose closed statements anti-unify to
`g`: the first step's own proof, replayed on the generalised statement. The lemma's binders are
the generalisation's (shared variables, holes, paired hypotheses), named as the first instance's
variables where a binder stands for one, so that its proof reads them by name. -/
def copyStep (g : Gen) (c1 c2 : AUnit) (d1 : DeclSrc) (shared : LocalContext) (sc1 sc2 : DeclScope) :
    MetaM (Option CopyOut) := do
  if g.kinds.contains "let" || g.holes > 6 || g.xs.size > 16 then return (← noCopy 30)
  let some valS := stepValue d1 c1 | return (← noCopy 31)
  let tacs := (tacsOf valS).getD #[]
  if tacs.size < 2 then return (← noCopy 32)
  let env ← getEnv
  -- the binders, named after the first instance's variables
  let mut lctx := subLCtx g.lctx (g.xs.map (·.fvarId!))
  let mut used : Std.HashSet Name := {}
  for i in [0:g.xs.size] do
    let v := g.v1[i]!
    if g.kinds[i]! == "var" then used := used.insert (lctx.get! g.xs[i]!.fvarId!).userName
    else if v.isFVar then
      if let some dcl := shared.find? v.fvarId! then
        if accessible dcl.userName && !used.contains dcl.userName then
          lctx := lctx.setUserName g.xs[i]!.fvarId! dcl.userName
          used := used.insert dcl.userName
  withLCtx lctx {} do
  for i in [0:g.xs.size] do
    if g.kinds[i]! == "hole" then
      let t ← inferType g.xs[i]!
      if t.isSort || (← isClass? t).isSome then return (← noCopy 33)
  -- values in terms of the binders: an instance variable a binder stands for is that binder
  let fvVals := (List.range g.xs.size).toArray.filter fun i => g.v1[i]!.isFVar && g.kinds[i]! != "var"
  let toHeader (e : Expr) : Expr :=
    e.replaceFVars (fvVals.map (g.v1[·]!)) (fvVals.map (g.xs[·]!))
  let mut vals : Array (Expr × Expr) := #[]
  for i in [0:g.xs.size] do
    if g.kinds[i]! != "hole" || g.v1[i]!.isFVar then continue
    let v := toHeader g.v1[i]!
    if v.isLambda && (lamBody v).getAppFn.isBVar then continue
    vals := vals.push (v, g.xs[i]!)
  let facts ← valueFacts c1.e vals g.xs
  withLocalDeclsD (facts.mapIdx fun i t => (Name.mkSimple s!"hv{i}", fun _ => pure t)) fun fs => do
  let body := g.concl
  let mv ← mkFreshExprSyntheticOpaqueMVar body
  let header := (g.xs ++ fs).map (·.fvarId!)
  let (lines, st) ← withScope sc1 <| ((replay d1 vals tacs mv.mvarId!).run { header }).run'
  if st.prems.size > 4 then return (← noCopy 34)
  withLocalDeclsD (st.prems.mapIdx fun i (P, _) => (Name.mkSimple s!"hP{i}", fun _ => pure P)) fun ps => do
  for p in ps do
    if ← isDefEq (← inferType p) body then return (← noCopy 35)
  let bname (y : Expr) : MetaM String := do
    let n := (← y.fvarId!.getDecl).userName
    return if accessible n then n.toString else "_"
  -- a hypothesis that repeats an earlier one (`hN : 2 ≤ N` twice) is that one
  let mut dups : Array (Expr × Expr) := #[]
  for i in [0:g.xs.size] do
    if g.kinds[i]! != "prem" then continue
    let t ← inferType g.xs[i]!
    for j in [0:i] do
      if dups.any (·.1 == g.xs[j]!) then continue
      if (← isProp (← inferType g.xs[j]!)) && (← isDefEq (← inferType g.xs[j]!) t) then
        dups := dups.push (g.xs[i]!, g.xs[j]!)
        break
  let xs := g.xs.filter fun x => !dups.any (·.1 == x)
  let col0 := ((tacs[0]?).bind (srcOf d1 ·)).map (·.2) |>.getD 2
  let mkStmt (fk : Array Expr) : MetaM Expr := do
    let e ← mkForallFVars (xs ++ fk ++ ps) body (usedLetOnly := false)
    let e := e.replaceFVars (dups.map (·.1)) (dups.map (·.2))
    tidyStmt (explicitAll e)
  let mkText (fk : Array Expr) : MetaM String := do
    let names ← (xs ++ fk ++ ps).mapM bname
    let mut aliases := ""
    for (a, b) in dups do
      aliases := aliases ++ s!"  have {← bname a} := {← bname b}\n"
    -- the step's own lines, moved to the lemma's indentation
    let shift (l : String) : String :=
      let cs := l.toList
      let n := (cs.takeWhile (· == ' ')).length
      indentBy (n + 2 - min n col0) ++ String.ofList (cs.drop n)
    let phys := lines.toList.flatMap (·.splitOn "\n")
    return "\n  intro " ++ " ".intercalate names.toList ++ "\n" ++ aliases ++
      "\n".intercalate (phys.map shift) ++ "\n"
  let proves (fk : Array Expr) : MetaM Bool := do
    let t ← mkStmt fk
    if t.hasFVar then return false
    withLCtx {} {} <| withScope sc1 <| tryTac t (← mkText fk) 400000
  trace s!"copy step: {st.prems.size} premises, {st.calls} calls; statement {← ppStr (← mkStmt fs) 600}\n{← mkText fs}"
  unless ← proves fs do
    if (← IO.getEnv "PACLIB_AU_TRACE").isSome then
      let t ← mkStmt fs
      unless t.hasFVar do
        trace (← withLCtx {} {} <| withScope sc1 <| tacErrors t (← mkText fs))
    return (← noCopy 36)
  let mut fk := fs
  for f in fs do
    let fewer := fk.filter (· != f)
    if ← proves fewer then fk := fewer
  let stmt ← mkStmt fk
  let body' ← mkText fk
  let some source ← withLCtx {} {} <| withScope sc1 <| ppSrc stmt (asType := true) | return (← noCopy 37)
  let shallow ← withLCtx {} {} <| withScope sc1 do
    pure ((← tryTac stmt "intros; grind") || (← tryTac stmt "intros; simp"))
  let name := nameFor env stmt
  let factTs ← fk.mapM inferType
  let instB ← g.xs.mapM fun x => do return (← x.fvarId!.getDecl).binderInfo.isInstImplicit
  let appFor (u : AUnit) (vs : Array Expr) (sc : DeclScope) : MetaM (Option String) := do
    let l := subLCtx shared u.scope
    withLCtx l (← localInsts l) <| withScope sc do
      let sub (e : Expr) : Expr := e.replaceFVars g.xs vs
      let mut args := #[]
      for i in [0:g.xs.size] do
        if instB[i]! || dups.any (·.1 == g.xs[i]!) then continue
        let v := vs[i]!
        if g.kinds[i]! == "prem" then
          let t ← if v.isFVar then ppSrc v else ppSrc v (maxLen := 400) (proofsShown := true)
          let some t := t | return (← noCopy 38)
          args := args.push (paren t)
        else
          let some t ← ppSrc v (maxLen := 300) | return (← noCopy 39)
          args := args.push (paren t)
      for F in factTs do
        let some p ← firstProof (sub F) [] | return (← noCopy 40)
        args := args.push s!"(by {p})"
      for (P, rest) in st.prems do
        let some p ← firstProof (sub P) rest.toList | return (← noCopy 41)
        args := args.push s!"(by {p})"
      return some (" ".intercalate (name :: args.toList))
  let some a1 ← appFor c1 g.v1 sc1 | return (← noCopy 42)
  let some a2 ← appFor c2 g.v2 sc2 | return (← noCopy 43)
  return some { stmt, source, body := body', name, apps := #[a1, a2], facts := fk.size,
                premises := st.prems.size, calls := st.calls, shallow,
                lemmas := instanceLemmas env c1.e c2.e }

end Paclib.AU
