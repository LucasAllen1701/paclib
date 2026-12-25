import Paclib.Tactic.Collapse

/-!
# E1, batch work: what the reshaping passes need from a file

For one file, re-elaborate it and report, for each theorem's main chain:

* **items:** each top-level tactic with its kind: a step (`have`, `obtain`, `set`, …); a tactic
  that only reshapes the goal (one goal before and after, the same hypotheses); a tactic that
  rewrites hypotheses (`… at h`), with the new type of each hypothesis it changed and whether it
  changed the goal too; or another tactic.
* **final:** the goal before the last item, for a `show` line.
* **lifts:** main-chain steps whose proof starts with `intro`/`rintro` or contains an `obtain`,
  with the variables and hypotheses their proof uses (closed under the types they mention), to
  become lemmas.
-/

namespace Paclib.Shape

open Lean Meta Elab Paclib.Census Paclib.Collapse

/-- The goal's type and context before and after a tactic node (main goal only). -/
def goalPair (c : ContextInfo) (ti : TacticInfo) :
    IO (Option (LocalContext × Expr × LocalContext × Expr)) := do
  let (some gb, some ga) := (ti.goalsBefore.head?, ti.goalsAfter.head?) | return none
  let (some db, some da) := (ti.mctxBefore.findDecl? gb, ti.mctxAfter.findDecl? ga) | return none
  let some tb ← instWith c db.lctx [ti.mctxBefore] db.type | return none
  let some ta ← instWith c da.lctx [ti.mctxAfter] da.type | return none
  return some (db.lctx, tb, da.lctx, ta)

/-- The witnesses a `use`/`exists`/`refine ⟨…⟩` gave, from the final proof: for each, the name
of the `∃` binder it fills and its type. -/
def witnesses (c : ContextInfo) (ti : TacticInfo) (rootM : MetavarContext) : IO (Array Json) := do
  let some g := ti.goalsBefore.head? | return #[]
  let some d := ti.mctxBefore.findDecl? g | return #[]
  try
    ({ c with mctx := rootM } : ContextInfo).runMetaM d.lctx do
      let mut e ← instantiateMVars (mkMVar g)
      let mut out : Array Json := #[]
      for _ in [0:12] do
        e := e.headBeta
        if e.isAppOfArity ``Exists.intro 4 then
          let p := e.getArg! 1
          let w := e.getArg! 2
          let nm := match p with
            | .lam n _ _ _ => n.toString
            | _ => "w"
          let ty ← instantiateMVars (← inferType w)
          if ty.hasExprMVar then return out
          let some t ← ppPaste { c with mctx := rootM } d.lctx ty | return out
          out := out.push (Json.mkObj [("binder", toJson nm), ("type", toJson t)])
          e := e.getArg! 3
        else return out
      return out
  catch _ => return #[]

def itemInfo (src : String) (n : Nodes) (it : Syntax) (rootM : MetavarContext) : IO Json := do
  let some (a, b) := rangeOf it | return Json.null
  let w := wordOf src it
  let base := [("range", rngJ (a, b)), ("word", toJson w)]
  if isChainWord w then return Json.mkObj (base ++ [("kind", Json.str "step")])
  let some (c, ti) := tacOf n it | return Json.mkObj (base ++ [("kind", Json.str "other")])
  if ["use", "exists", "existsi", "refine", "refine'", "exact"].contains w then
    let ws ← witnesses c ti rootM
    if !ws.isEmpty then
      return Json.mkObj (base ++ [("kind", Json.str "witness"), ("witnesses", Json.arr ws)])
  if ti.goalsBefore.length != 1 || ti.goalsAfter.length != 1 then
    return Json.mkObj (base ++ [("kind", Json.str "other"), ("goalsAfter", toJson ti.goalsAfter.length)])
  let some (Lb, tb, La, ta) ← goalPair c ti | return Json.mkObj (base ++ [("kind", Json.str "other")])
  let new := La.foldl (init := #[]) fun acc d =>
    if d.isImplementationDetail || Lb.contains d.fvarId then acc else acc.push d
  let gone := Lb.foldl (init := #[]) fun acc d =>
    if d.isImplementationDetail || La.contains d.fvarId then acc else acc.push d
  if new.isEmpty && gone.isEmpty then
    -- a definitional change (`unfold … at h`, `change … at h`) keeps the hypothesis but not its type
    let mut hyps : Array Json := #[]
    for db in Lb do
      if db.isImplementationDetail then continue
      let some da := La.find? db.fvarId | continue
      let some t0 ← instWith c Lb [ti.mctxBefore] db.type | continue
      let some t1 ← instWith c La [ti.mctxAfter] da.type | continue
      if t0 == t1 then continue
      if db.userName.hasMacroScopes || db.isLet then return Json.mkObj (base ++ [("kind", Json.str "other")])
      let some pp ← ppPaste { c with mctx := ti.mctxAfter } La t1 | return Json.mkObj (base ++ [("kind", Json.str "other")])
      hyps := hyps.push (Json.mkObj [("name", toJson db.userName.toString), ("type", toJson pp)])
    if hyps.isEmpty then
      return Json.mkObj (base ++ [("kind", Json.str "goal"), ("changed", toJson (tb != ta))])
    return Json.mkObj (base ++ [("kind", Json.str "at"), ("hyps", Json.arr hyps), ("goalChanged", toJson (tb != ta))])
  -- hypotheses rewritten in place: copies map back, the rest are the changed ones
  let mc ← try
      ({ c with mctx := ti.mctxAfter } : ContextInfo).runMetaM La
        (some <$> matchCopies Lb new (fun o => !La.contains o.fvarId))
    catch _ => pure none
  let some (from_, to_, rest) := mc | return Json.mkObj (base ++ [("kind", Json.str "other")])
  let ta' := ta.replaceFVars from_ to_
  let mut hyps : Array Json := #[]
  for h in rest do
    -- a changed hypothesis must replace one of the same name that went away
    if h.userName.hasMacroScopes || h.isLet || !gone.any (·.userName == h.userName) then
      return Json.mkObj (base ++ [("kind", Json.str "other")])
    let some hty ← instWith c La [ti.mctxAfter] h.type | return Json.mkObj (base ++ [("kind", Json.str "other")])
    let hty := hty.replaceFVars from_ to_
    if (collectFVars {} hty).fvarIds.any (!Lb.contains ·) then return Json.mkObj (base ++ [("kind", Json.str "other")])
    let some pp ← ppPaste { c with mctx := ti.mctxAfter } Lb hty | return Json.mkObj (base ++ [("kind", Json.str "other")])
    hyps := hyps.push (Json.mkObj [("name", toJson h.userName.toString), ("type", toJson pp)])
  if (collectFVars {} ta').fvarIds.any (!Lb.contains ·) then return Json.mkObj (base ++ [("kind", Json.str "other")])
  return Json.mkObj (base ++ [("kind", Json.str "at"), ("hyps", Json.arr hyps), ("goalChanged", toJson (tb != ta'))])

/-- A main-chain step to lift: the variables and hypotheses its proof uses. -/
def liftInfo (src : String) (fm : FileMap) (thm : Name) (c : ContextInfo) (ti : TacticInfo)
    (rootM : MetavarContext) : IO (Option Json) := do
  let some p := afterAssign? ti.stx | return none
  if p.getKind != ``Lean.Parser.Term.byTactic then return none
  let items := seqStx p
  let some it0 := items[0]? | return none
  let w0 := wordOf src it0
  let some (pa, pb) := rangeOf p | return none
  let body := slice src pa pb
  let hasObtain := (body.splitOn "obtain ").length > 1 || (body.splitOn "rcases ").length > 1
  if !(isIntro w0 || hasObtain) then return none
  let some g := ti.goalsBefore.head? | return none
  let some d := ti.mctxBefore.findDecl? g | return none
  -- the step's type and proof: the value assigned to the step's goal
  let some (sa, sb) := rangeOf ti.stx | return none
  let some v ← instWith c d.lctx [rootM] (mkMVar g) | return none
  let res ← try
      ({ c with mctx := rootM } : ContextInfo).runMetaM d.lctx do
        -- `have h : T := pf; rest` elaborates to `(fun h => rest) pf` or a `let_fun`: find `pf : T`
        let rec find (e : Expr) (fuel : Nat) : MetaM (Option (Expr × Expr)) := do
          if fuel == 0 then return none
          match e with
          | .letE _ t v _ _ => return some (t, v)
          | .app (.lam _ t _ _) v => return some (t, v)
          | .mdata _ b => find b (fuel - 1)
          | .app f _ => find f (fuel - 1)
          | _ => return none
        find v 20
    catch _ => pure none
  let some (ty, pf) := res | return none
  -- closure: free variables of type and proof, closed under the types of those they mention
  let mut todo := (collectFVars {} ty).fvarIds ++ (collectFVars {} pf).fvarIds
  let mut closure : Array FVarId := #[]
  while !todo.isEmpty do
    let f := todo.back!
    todo := todo.pop
    if closure.contains f then continue
    closure := closure.push f
    if let some dd := d.lctx.find? f then
      todo := todo ++ (collectFVars {} dd.type).fvarIds
      -- a `let`/`set` variable brings the variables of its value (its definition goes into the
      -- lemma's statement, the owner's decision of 2026-12-18)
      if dd.isLet then todo := todo ++ (collectFVars {} dd.value).fvarIds
  let ordered := d.lctx.foldl (init := #[]) fun acc dd => if closure.contains dd.fvarId then acc.push dd else acc
  let mut binders : Array Json := #[]
  for dd in ordered do
    -- a `let`/`set` variable becomes an ordinary argument (its value is not needed unless the
    -- proof unfolds it; the compile check decides)
    let some bty ← ppPaste c d.lctx dd.type | return none
    let (isProp, isInst) ← try
        c.runMetaM d.lctx do
          return (← Meta.isProp dd.type, (← isClass? dd.type).isSome)
      catch _ => pure (false, false)
    let val ← if dd.isLet then ppPaste c d.lctx dd.value else pure none
    binders := binders.push (Json.mkObj [("name", toJson dd.userName.toString),
      ("type", toJson bty), ("prop", toJson isProp), ("inst", toJson isInst),
      ("accessible", toJson (!dd.userName.hasMacroScopes)), ("let", toJson dd.isLet),
      ("value", match val with | some v => toJson v | none => Json.null)])
  let some tpp ← ppPaste c d.lctx ty | return none
  return some (Json.mkObj [("decl", toJson thm.toString), ("line", toJson (lineOf fm sa)),
    ("range", rngJ (sa, sb)), ("proof", rngJ (pa, pb)), ("type", toJson tpp),
    ("binders", Json.arr binders), ("intro", toJson (isIntro w0)), ("obtain", toJson hasObtain)])

/-- Relation symbols a `calc` step can use. -/
def relOps : List String :=
  ["=", "≤", "<", "≠", "≥", ">", "∣", "↔", "⊆", "⊂", "∈", "→", "≃", "≅", "≡", "≍", "⊇", "⊃", "≪", "≫",
   "≈", "~", "⟶", "=ᶠ[", "≤ᶠ[", "=ᵐ[", "≤ᵐ["]

/-- The left side, relation and right side of a calc step's relation `a op b`, read from the
syntax tree (the owner's decision of 2026-12-18: the text search missed an `=` at the end of a
line and split at the `∈` of `∑ x ∈ s, …`). -/
def relParts (rel : Syntax) : Json :=
  let args := rel.getArgs
  if args.size == 3 && args[1]!.isAtom && relOps.contains (trimS args[1]!.getAtomVal) then
    match rangeOf args[0]!, rangeOf args[2]! with
    | some l, some r => Json.mkObj [("lhs", rngJ l), ("op", toJson (trimS args[1]!.getAtomVal)), ("rhs", rngJ r)]
    | _, _ => Json.null
  else Json.null

/-- The steps of a `calc` (tactic or term): each step's relation and proof ranges. -/
def calcSteps (c : Syntax) : Array Json :=
  -- only this calc's own steps, not those of a calc nested in a proof
  let sq := (findNodes (fun s => s.getKind == ``Lean.calcSteps) c)[0]?.getD Syntax.missing
  let firsts := #[sq[0]].filter (·.getKind == ``Lean.calcFirstStep)
  let rest := sq[1].getArgs.filter (·.getKind == ``Lean.calcStep)
  let f := firsts.filterMap fun st =>
    (rangeOf st[0]).map fun r => Json.mkObj [("rel", rngJ r), ("parts", relParts st[0]),
      ("proof", match (if st[1].getNumArgs ≥ 2 then rangeOf st[1][1] else none) with
        | some p => rngJ p | none => Json.null)]
  let r := rest.filterMap fun st =>
    match rangeOf st[0], rangeOf st[2] with
    | some a, some b => some (Json.mkObj [("rel", rngJ a), ("parts", relParts st[0]), ("proof", rngJ b)])
    | _, _ => none
  f ++ r

/-- `calc` blocks of a theorem's main chain: an item that is a `calc`, or a step whose whole proof
is a `calc`. -/
def calcsOf (items : Array Syntax) : Array Json := Id.run do
  let mut out := #[]
  for i in [0:items.size] do
    let it := items[i]!
    let some r := rangeOf it | continue
    let isCalc := fun (s : Syntax) => s.getKind == ``Lean.calcTactic || s.getKind == ``Lean.calc
    if isCalc it then
      out := out.push (Json.mkObj [("where", Json.str (if i + 1 == items.size then "final" else "item")),
        ("item", rngJ r), ("steps", Json.arr (calcSteps it))])
    else if isStepStx it then
      match afterAssign? it with
      | some p =>
        let inner := if p.getKind == ``Lean.Parser.Term.byTactic then
            (match (seqStx p) with | #[x] => some x | _ => none) else some p
        match inner with
        | some x =>
          if isCalc x then
            if let some pr := rangeOf p then
              out := out.push (Json.mkObj [("where", Json.str "step"), ("item", rngJ r), ("proof", rngJ pr),
                ("steps", Json.arr (calcSteps x))])
        | none => pure ()
      | none => pure ()
  return out

/-- `calc` blocks at any depth (the owner's decision of 2026-12-18): those of the main chain and
of every nested tactic block (a step's proof, a case arm, a bullet), each found once. -/
def calcsDeep (root : Syntax) : Array Json := Id.run do
  let seqs := findNodes (fun s => s.getKind == ``Lean.Parser.Tactic.tacticSeq1Indented ||
    s.getKind == ``Lean.Parser.Tactic.tacticSeqBracketed) root
  let mut out := #[]
  let mut seen : Std.HashSet Nat := {}
  for sq in seqs do
    let items := (if sq.getKind == ``Lean.Parser.Tactic.tacticSeqBracketed then sq[1] else sq[0]).getSepArgs
    -- `calcsOf` decides final/item/step from the item's place in its own block
    for j in calcsOf items do
      let k := match j.getObjValAs? (Array Nat) "item" with
        | .ok a => a[0]?.getD 0
        | .error _ => 0
      if seen.contains k then continue
      seen := seen.insert k
      out := out.push j
  return out

def run (path : System.FilePath) (module : Name) (opts : Options) : IO Json := do
  let t0 ← IO.monoMsNow
  let src ← IO.FS.readFile path
  let fm := FileMap.ofString src
  let opts := opts.set `Elab.async false |>.set `maxHeartbeats (400000 : Nat)
  let inputCtx := Parser.mkInputContext src path.toString
  let (header, parserState, messages) ← Parser.parseHeader inputCtx
  let (env, messages) ← processHeader header opts messages inputCtx (trustLevel := 1024)
    (mainModule := module)
  if messages.hasErrors then
    for m in messages.toList do IO.eprintln (← m.toString)
    throw (IO.userError s!"failed to import the header of {path}")
  let cmdState := { Command.mkState env messages opts with infoState := { enabled := true } }
  let mut st : Frontend.State := { commandState := cmdState, parserState, cmdPos := parserState.pos }
  let mut thms : Array Json := #[]
  let mut lifts : Array Json := #[]
  let mut errs := 0
  repeat
    let envBefore := st.commandState.env
    let (done, st') ← (Frontend.processCommand { inputCtx }).run st
    st := st'
    let envAfter := st.commandState.env
    let newThms := envAfter.constants.map₂.foldl (init := #[]) fun acc n ci =>
      if ci matches .thmInfo _ && !n.isInternal && !envBefore.constants.map₂.contains n then
        acc.push n else acc
    errs := errs + (st.commandState.messages.reportedPlusUnreported.toList.filter
      (·.severity == .error)).length
    if !newThms.isEmpty then
      let nodes ← collectNodes st.commandState.infoState.trees
      let n := indexNodes nodes
      for thm in newThms do
        let some (rc, root) := n.roots.get? thm | continue
        let items := seqStx root.stx
        let mut infos : Array Json := #[]
        for it in items do infos := infos.push (← itemInfo src n it root.mctxAfter)
        -- the goal before the last item
        let mut final := Json.null
        if let some last := items.back? then
          if let some (c, ti) := tacOf n last then
            if let some g := ti.goalsBefore.head? then
              if let some dg := ti.mctxBefore.findDecl? g then
                if let some ty ← instWith c dg.lctx [ti.mctxBefore] dg.type then
                  if let some pp ← ppPaste { c with mctx := ti.mctxBefore } dg.lctx ty then
                    final := Json.mkObj [("range", rngJ ((rangeOf last).getD (0, 0))), ("goal", toJson pp),
                      ("word", toJson (wordOf src last))]
        let some (ra, rb) := rangeOf root.stx | continue
        thms := thms.push (Json.mkObj [("decl", toJson thm.toString), ("line", toJson (lineOf fm ra)),
          ("range", rngJ (ra, rb)), ("items", Json.arr infos), ("final", final),
          ("calcs", Json.arr (calcsDeep root.stx))])
        -- main-chain steps (not inside another step's proof) to lift
        let steps := n.steps.filter fun (c, ti) => c.parentDecl? == some thm && ti.stx.getKind != ``Lean.calcTactic
        let proofR : Array (Nat × Nat) := steps.filterMap fun (_, ti) => afterAssign? ti.stx >>= rangeOf
        let itemR : Array Nat := items.filterMap fun it => (rangeOf it).map (·.1)
        let mut seen : Std.HashSet Nat := {}
        for (c, ti) in steps do
          let some r := rangeOf ti.stx | continue
          if seen.contains r.1 || !itemR.contains r.1 then continue
          seen := seen.insert r.1
          if proofR.any (fun p => p.1 ≤ r.1 && r.1 < p.2) then continue
          if let some j ← liftInfo src fm thm c ti root.mctxAfter then lifts := lifts.push j
        let _ := rc
    st := { st with commandState := { st.commandState with infoState := { enabled := true }, messages := {} } }
    if done then break
  return Json.mkObj [("module", toString module), ("elabErrors", errs),
    ("seconds", toJson (Float.ofNat ((← IO.monoMsNow) - t0) / 1000)),
    ("theorems", Json.arr thms), ("lifts", Json.arr lifts)]

end Paclib.Shape
