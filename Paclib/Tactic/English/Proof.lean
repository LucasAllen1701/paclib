import Paclib.Tactic.English.Place

/-!
# `paclib english`: proofs

Goes through the text of a proof, and asks Lean what each part of it proves. The style is the project owner's (docs/english.md): a sentence has
the reason first, "Since F, by theorem T, we have C", and the text does not mention tactics, steps or the names of hypotheses.

* A term made of lemmas and facts is one sentence. The facts are said again, or by their number if they are long. Lemmas keep their names. What only
  puts facts together, such as `Iff.mp` or `le_trans`, is left out (`glue`), and so is a rule such as "a larger base gives a larger power"
  (`isRule`), where the facts that it got are said instead.
* A part of a term that needs more than that is said on its own: what it proves, and then why.
* A tactic is described by what it did: the new facts, the new goal, or that there is nothing left. So a tactic that this file does not
  know still gives the right goals.
* A `have` that only one case uses is said in that case, and one that a case only applies is the proof of the case.
-/

namespace Paclib.English

open Lean Meta Elab Paclib.Census

/-! ### Proofs -/

/-- Say in the text that the variables of a step are the same as others. -/
def identify (p : Place) (fixed : Array (LocalDecl × FVarId)) : P Unit := do
  for (d, v) in fixed do
    let n? ← at? p (do if (← roleOf (.fvar v)) == .obj then return some (← any (.fvar v)).doc else return none)
    if let some (some #[(_, n)]) := n? then modify fun s => { s with names := s.names.insert d.fvarId n }
    modify fun s => { s with known := s.known.insert d.fvarId v }

partial def conj (e : Expr) : Array Expr :=
  let e := e.consumeMData
  if e.isAppOfArity ``And 2 then conj (e.getArg! 0) ++ conj (e.getArg! 1) else #[e]
/-- What `obtain` and the like take apart. -/
def sourceOf (it : Syntax) : Option Syntax := do
  let w := firstAtom it
  let e ← if w == "obtain" then afterAssign? it else if w == "choose" then usingTerm? it else some it[1]
  let e := ((findNodes (fun s => s.getKind == ``Lean.Parser.Tactic.elimTarget || s.getKind == ``Lean.Parser.Tactic.rcasesPatLo) e)[0]?.map fun t => t.getArgs.back!).getD e
  return if e.getKind == nullKind then e[0] else e

/-- Does the proof only take the step apart, to get what exists by it? -/
def isSource (it : Syntax) (x : String) (rest : List Syntax) : P Bool := do
  let mut n := 0
  for r in rest do n := n + (← usedIn x r).size
  if n != 1 then return false
  let some u := rest.find? fun r => !(namedIn x r).isEmpty | return false
  if !["obtain", "rcases", "choose"].contains (firstAtom u) then return false
  let some e := sourceOf u | return false
  let some { binders := ds, .. } ← stepOf? it | return false
  let some (_, #[_]) ← effect u | return false
  return ds.isEmpty && e.isIdent && cleanName e.getId.eraseMacroScopes == x

/-- What comes later, with the steps that are said where the proof applies them. -/
def withInline (rest : List Syntax) : P (List Syntax) := do
  let inline := (← get).inline
  let step? (it : Syntax) : Option Syntax := do
    if firstAtom it != "exact" then none
    let e := noParens it[1]
    let hd := if e.getKind == ``Lean.Parser.Term.app then e[0] else e
    if !hd.isIdent then none
    return (← inline.reverse.find? (·.1 == cleanName hd.getId.eraseMacroScopes)).2
  return rest.flatMap fun it => match step? it with | some u => [u, it] | none => [it]

/-- Is the step one direction `x` of `exact ⟨x, y⟩`? -/
def isDirection (it : Syntax) (x : String) (rest : List Syntax) : P Bool := do
  let some e := rest.getLast? | return false
  if firstAtom e != "exact" then return false
  let some (a, b) ← directions e[1] | return false
  if !(a.isIdent && cleanName a.getId == x) && !(b.isIdent && cleanName b.getId == x) then return false
  let mut n := 0
  for r in rest do n := n + (← usedIn x r).size
  let some { binders := ds, .. } ← stepOf? it | return false
  return n == 1 && !ds.isEmpty

/-- The rules of a `rw`: the place where Lean keeps the goals before and after it, and its lemma. -/
def rulesOf (it : Syntax) : Array (Syntax × Syntax) := Id.run do
  let some sq := (findNodes (·.getKind == ``Lean.Parser.Tactic.rwRuleSeq) it)[0]? | return #[]
  let args := sq[1].getArgs
  let mut out := #[]
  for i in [0:(args.size + 1) / 2] do
    out := out.push (mkNullNode #[args[2 * i]!, args.getD (2 * i + 1) .missing], args[2 * i]!.getArgs.back!)
  return out

/-- Is this the name of an induction hypothesis: `ih`, `ihn`, `h_ih`? -/
def isHypothesis (n : Name) : Bool :=
  let s := (cleanName n).toLower
  s.startsWith "ih" || s.endsWith "ih"

/-- What the variables such as `y` in the proof `h` of "`y` can be reached from `x`" are in the case `g` of an induction on `h`. A new variable in place of `y` is
called `y` again, and is not in `ds` any more. -/
def indexValues (g0 g : Goal) (h : Syntax) (ds : Array LocalDecl) : P (Array Doc × Array LocalDecl) := do
  if !h.isIdent then return (#[], ds)
  let some d := g0.lctx.findFromUserName? h.getId | return (#[], ds)
  let r ← at? g.toPlace do
    let t ← instantiateMVars d.type
    -- `a ≤ b` is `Nat.le a b`
    let t ← if t.getAppFn.constName?.bind (← getEnv).find? matches some (.inductInfo _) then pure t else whnf t
    let some (.inductInfo v) := t.getAppFn.constName?.bind (← getEnv).find? | return #[]
    let ys := (t.getAppArgs.extract v.numParams t.getAppNumArgs).filter (·.isFVar)
    let holes ← ys.mapM fun y => do mkFreshExprMVar (← inferType y)
    discard <| withReducible (isDefEq ((← instantiateMVars g0.type).replaceFVars ys holes) (← instantiateMVars g.type))
    let mut out := #[]
    for (y, m) in ys.zip holes do
      let v ← instantiateMVars m
      if v.hasExprMVar || v == y then continue
      out := out.push (cleanName (← y.fvarId!.getUserName), y, v, (← any v).doc)
    return out
  let vs := r.getD #[]
  let mut left := ds
  let mut out := #[]
  for (y, old, v, doc) in vs do
    if v.isFVar && left.any (·.fvarId == v.fvarId!) && (vs.filter (·.2.2.1 == v)).size == 1 then
      modify fun s => { s with names := s.names.insert v.fvarId! y, replaced := s.replaced.insert v.fvarId! old.fvarId! }
      left := left.filter (·.fvarId != v.fvarId!)
    else out := out.push (math (y ++ " = ") ++ doc)
  return (out, left)

/-- Without ", as required", which is for the end of a whole proof. -/
partial def notRequired (bs : Array Block) : Array Block :=
  let clean (d : Doc) : Doc := d.map fun (k, s) => (k, if k == .text then s.replace ", as required." "." else s)
  bs.filterMap fun
    | .para d => if d.render == "As required." || d.render == "as required." then none else some (.para (clean d))
    | .claim d p => some (.claim d (notRequired p))
    | .list is => some (.list (is.map notRequired))
    | b => some b

/-- The proof `bs` of a step in the middle of a proof. If it ends with cases, a sentence says that this was all. -/
def closed (number : Option Doc) (bs : Array Block) : Array Block :=
  let bs := notRequired bs
  match bs.back? with
  | some (.list _) | some (.claim ..) => bs.push (.para (text "This proves " ++ number.getD (text "the claim") ++ text "."))
  | _ => bs

mutual

/-- The proof `e`, after the reader has been told what it proves. -/
partial def proofTerm (e : Syntax) : P (Array Block) := kept do
  let e := noParens e
  let k := e.getKind
  if k == ``Lean.Parser.Term.byTactic then return ← tactics (items e)
  let p ← placeOf e
  if k == ``Lean.calc then return ← chain e
  if let some b ← against e then return #[b]
  let isPair := k == ``Lean.Parser.Term.anonymousCtor
  let objs ← if isPair then e[1].getSepArgs.filterM fun a => return !(← pat (Patterns.isFact a)) else pure #[]
  -- "Take `x`" comes first, so the last fact is not the last one any more
  let last := (← get).last
  if !objs.isEmpty then moveOn
  let (rs, hs) ← reasons p (gather e)
  if let some (a, b) ← directions e then
    let isFun (e : Syntax) : Bool := (noParens e).getKind == ``Lean.Parser.Term.fun
    let isStep (e : Syntax) : P Bool := return (← get).moved.any (·.1 == startOf (underFuns e)) || (e.isIdent && (← get).inline.any (·.1 == cleanName e.getId))
    if !hs.isEmpty || (← isStep a) || (← isStep b) || ((isFun a || isFun b) && rs.any (·.kind == .lemma)) then return ← bothWays p a b
  -- what is needed for a lemma without any other facts
  let rs ← if hs.isEmpty && objs.isEmpty && !rs.isEmpty && rs.all (·.kind == .lemma) then pure (addRefs rs (← within p (← conditions e))) else pure rs
  if hs.isEmpty && objs.isEmpty then return #[← why rs]
  -- `⟨x, h⟩` for `y ∈ im(f)`, where `h` says that `f(x) = y`
  if hs.isEmpty && isPair && rs.any (fun r => r.kind == .fact || r.kind == .place) then
    if let some (p, t) ← factOf e then
      if !(instantiateGoal p.c.mctx t).consumeMData.isAppOf ``Exists then return #[.why rs last]
  if hs == #[e] || !objs.isEmpty then
    if k == ``Lean.Parser.Term.syntheticHole then
      let some its := (← get).holes[0]? | return #[]
      modify fun s => { s with holes := s.holes.extract 1 s.holes.size }
      return ← tactics its
    if k == ``Lean.Parser.Term.fun then
      if e[1].getKind == ``Lean.Parser.Term.basicFun then
        let body := e[1][3]
        let o ← opening p (← placeOf body)
        let c ← claimOf body
        moveOn
        return caseOf o c (← proofTerm body) (again := false)
      return ← alternatives p (findNodes (·.getKind == ``Lean.Parser.Term.matchAlt) e[1])
    if isPair then
      let facts ← e[1].getSepArgs.filterM fun a => pat (Patterns.isFact a)
      let mut lead : Doc := #[]
      if !objs.isEmpty then
        let ds ← objs.filterMapM fun a => do
          if (noParens a).getKind == ``Lean.Parser.Term.hole then return none
          objDoc a
        if !ds.isEmpty then lead := text "Take " ++ listOf ds ++ text "."
      if hs.isEmpty then
        let that := text (if lead.isEmpty then "the required properties hold" else "this has the required properties")
        moveOn
        return #[.para (sentences #[lead, sentence (causes rs ++ that)])]
      moveOn
      return before lead (← parts facts)
    if k == ``Lean.Parser.Term.structInst then
      return ← parts ((findNodes (·.getKind == ``Lean.Parser.Term.structInstFieldDef) e).map (·.getArgs.back!))
    if k == ``Lean.Parser.Term.have || k == ``Lean.Parser.Term.let || k == ``Lean.Parser.Term.suffices then
      let body := e.getArgs.back!
      let some a := p | return ← proofTerm body
      let some b ← placeOf body | return ← proofTerm body
      let first ← haveStep e a b
      return first ++ (← proofTerm body)
    if k == ``termDepIfThenElse || k == ``termIfThenElse then
      let args := e.getArgs
      let case (a : Syntax) : P (Array Block) := part do return caseOf (← opening p (← placeOf a)) (← claimOf a) (← proofTerm a) (again := false)
      return #[.list #[← case args[args.size - 3]!, ← case args[args.size - 1]!]]
    if k == ``Lean.Parser.Term.match then
      return ← alternatives p (topNodes (·.getKind == ``Lean.Parser.Term.matchAlt) e)
    if k == ``Lean.Parser.Term.show then
      let inner := e.getArgs.back!
      if let some b := (findNodes (fun s => s.getKind == ``Lean.Parser.Term.byTactic' || s.getKind == ``Lean.Parser.Term.byTactic) inner)[0]? then
        return ← tactics (items b)
    return ← inLean e
  -- lemmas with parts that need a proof
  if hs.size == 1 then
    let h := hs[0]!
    let c ← claimOf h
    if let some b ← underFun h (again := false) then
      return match c with
        | some c => #[.enough rs c] ++ b
        | none => b
    moveOn
    let b ← proofTerm h
    return match c with
      | some c => enoughThen rs c b
      | none => b
  let lead := causes rs ++ text "it is enough to show these facts:"
  return #[.para (capital lead)] ++ (← parts hs)

/-- `h e`, where `h` says that something is false and `e` proves it, or `h.not_ge e`, where the two cannot be true together. -/
partial def against (e : Syntax) : P (Option Block) := do
  let isApp := e.getKind == ``Lean.Parser.Term.app
  if !isApp && e.getKind != `«term_<|_» && e.getKind != `«term_$__» then return none
  let args := if isApp then e[1].getArgs else #[e[2]]
  let hd := e[0]
  let opposites := [`not_ge, `not_gt, `not_le, `not_lt]
  let isIt (h q : Syntax) (isSure : Bool) : P (Option Block) := do
    if (noParens q).isIdent then return none
    let old ← get
    let last := old.last
    let r ← (do
      let some p ← placeOf e | return none
      let (rs', hs') ← reasons (some p) (gather h)
      if !hs'.isEmpty then return none
      -- what `h x` needs for `x` are reasons too
      let f := noParens h
      let f := if isSure && f.getKind == ``Lean.Parser.Term.app then f[0] else f
      let r? ← match if f.isIdent && rs'.size > 1 then p.lctx.findFromUserName? f.getId else none with
        | some d => nameRef p d.fvarId
        | none => pure (if rs'.size == 1 then rs'[0]? else none)
      let some r := r? | return none
      if r.kind == .lemma || !rs'.any (·.id == r.id) then return none
      if !isSure then
        let some d := p.lctx.findFromUserName? h.getId | return none
        let isNeg ← at? p (do let t := (← instantiateMVars d.type).consumeMData; return t.isAppOfArity ``Not 1 || t.isAppOfArity ``Ne 3)
        if isNeg != some true || rs'.size > 1 then return none
      let (rs, hs) ← reasons (some p) (gather q)
      let some c ← claimOf q | return none
      let rs := addRefs rs (rs'.filter (·.id != r.id))
      if !hs.isEmpty || rs.all (·.kind == .method) || c.isTrivial || rs.any (·.id == c.key) then return none
      let f := r.clause.whole
      let isClear := r.kind == .fact && (!isSure || r.clause.key == last)
      return some (.against rs last c (if isClear then none else some (if r.kind != .fact then r.doc else if f.isMath then f else text "the fact that " ++ f))))
    if r.isNone then set old
    return r
  if args.size == 2 && hd.isIdent && ["absurd", "not_le_of_gt", "not_lt_of_ge", "not_lt_of_le", "not_lt_of_gt"].contains hd.getId.getString! then
    if let some b ← isIt args[0]! args[1]! true then return some b
    return ← isIt args[1]! args[0]! true
  let #[q] := args | return none
  if hd.getKind == ``Lean.Parser.Term.proj && opposites.contains hd[2].getId then
    if let some b ← isIt hd[0] q true then return some b
    if !(noParens hd[0]).isIdent then return ← isIt q hd[0] true
    return none
  if !hd.isIdent then return none
  if let .str (.str _ _) f := hd.getId then if opposites.contains (.mkSimple f) then return ← isIt hd q true
  isIt hd q false

/-- The two directions of an equivalence. -/
partial def bothWays (p : Option Place) (a b : Syntax) : P (Array Block) := do
  let one (e : Syntax) (first : Doc) (suffix : String) : P (Array Block) := part do
    let e := noParens e
    let body := underFuns e
    let moved ← takeMoved (startOf body)
    moveOn
    -- a step without anything before it
    if body.isIdent && e.isIdent then
      if let some (_, u) := (← get).inline.reverse.find? (·.1 == cleanName e.getId) then
        if let some s ← stepOf? u then
          return caseOf (← opened s.place s.binders) (← at? s.place (clause s.goal)) (← tactics (moved.toList ++ s.proof)) first (suffix := suffix)
    let o ← opening p (← placeOf body)
    let its := moved.toList ++ [exactNode body]
    let c ← claimOf body
    if body.getKind == ``Lean.Parser.Term.fun then return caseOf {} (← claimOf e) (← proofTerm e) first (suffix := suffix)
    return caseOf o c (← tactics its) first (again := o.lets.isEmpty) suffix
  return #[.list #[← one a #[] "", ← one b (text "for the other direction, ") ", as required"]]

/-- The steps that were moved to the place `k`. -/
partial def takeMoved (k : Nat) : P (Array Syntax) := do
  let ms := (← get).moved.filter (·.1 == k)
  modify fun s => { s with moved := s.moved.filter (·.1 != k) }
  return ms.map (·.2)

/-- Each fact and its proof, as a list. -/
partial def parts (es : Array Syntax) : P (Array Block) := do
  if es.size == 1 then return ← item es[0]!
  return #[.list (← es.mapM (part <| item ·))]

partial def item (e : Syntax) : P (Array Block) := do
  moveOn
  if let some b ← underFun e then return b
  let c ← claimOf e
  return caseOf {} c (← proofTerm e)

/-- "Let `x ∈ s`. We show that …", for a function with a longer proof. -/
partial def underFun (e : Syntax) (again : Bool := true) : P (Option (Array Block)) := do
  let e := noParens e
  if e.getKind != ``Lean.Parser.Term.fun || e[1].getKind != ``Lean.Parser.Term.basicFun then return none
  let p ← placeOf e
  let body := e[1][3]
  let (_, hs) ← withScope p (gather body)
  if hs.isEmpty then return none
  let some c ← claimOf body | return none
  let q ← if (noParens body).getKind == ``Lean.Parser.Term.syntheticHole then holePlace else placeOf body
  let o ← opening p q
  if o.lets.isEmpty && o.facts.isEmpty then return none
  moveOn
  return some (caseOf o c (← proofTerm body) (again := again))
where holePlace : P (Option Place) := do
  for it in ((← get).holes[0]?).getD [] do
    if let some (g, _) ← effect it then return some g.toPlace
  return none

/-- An object in the text of a proof. -/
partial def objDoc (a : Syntax) : P (Option Doc) := do
  let some r := rangeOf (noParens a) | return none
  let some (c, ti) := (((← read).pat.terms.get? r).getD #[])[0]? | return none
  return (← at? { c, lctx := ti.lctx } (do any (← instantiateMVars ti.expr))).map (·.doc)

/-- What is new at `b`. -/
partial def opening (a b : Option Place) : P Opening := do
  let (some a, some b) := (a, b) | return {}
  opened b (← fresh a b)

partial def alternatives (p : Option Place) (alts : Array Syntax) : P (Array Block) := do
  let is ← alts.mapM fun a => part do
    let rhs := a.getArgs.back!
    let isSeq := rhs.getKind == ``Lean.Parser.Tactic.tacticSeq
    let body := if isSeq then (Patterns.itemsOf rhs).toList else []
    let mut g? := none
    if isSeq then for it in body do
      if let some (g, _) ← effect it then g? := some g; break
    let q ← if isSeq then pure (g?.map (·.toPlace)) else placeOf rhs
    let o ← opening p q
    let c ← match g? with
      | some g => some <$> goalClause g
      | none => claimOf rhs
    moveOn
    let b ← if isSeq then tactics body else proofTerm rhs
    if alts.size == 1 then return caseOf o c b (again := false)
    -- "if `x = y`, then …" says which case it is
    let name ← pat (Patterns.textOf a[1])
    return caseOf o c b (if o.lets.isEmpty && o.facts.isEmpty then text "in the case " ++ lean name ++ text ", " else #[])
  if let #[i] := is then return i
  return #[.list is]

/-- `calc` -/
partial def chain (e : Syntax) : P (Array Block) := do
  let mut lhs := #[]
  let mut lines := #[]
  let mut more := #[]
  for (t, q) in calcParts e do
    let some (p, x) ← factOf q | continue
    let isFirst := lines.isEmpty
    let d ← at? p do
      let x := (← instantiateMVars x).consumeMData
      let (args, _) ← splitArgs x
      if args.size < 2 then return ((#[] : Doc), (← prop x).doc, ← clause x)
      -- a calculation is a formula
      let side (x : Expr) : E Doc := return (← symbolic x (← any x)).doc
      return (← side args[args.size - 2]!, ← side args.back!, ← clause x)
    let some (l, r, c) := d | continue
    let op := match t.getArgs[1]? with
      | some a => if a.isAtom then a.getAtomVal.trimAscii.toString else "="
      | none => "="
    if isFirst then lhs := l
    let (rs, hs) ← reasons (← placeOf q) (gather q)
    let isIt := rs.any (·.id == c.key)
    lines := lines.push { op, rhs := r, refs := if !hs.isEmpty then #[] else if isIt then #[method "assumption"] else rs }
    if !hs.isEmpty then more := more.push (c, q)
  moveOn
  let mut out := #[Block.calc lhs lines]
  for (c, q) in more do
    out := out ++ showing (text (if more.size == 1 && lines.size > 1 then "here is why " else "we show that ") ++ c.whole) (← part (proofTerm q))
  return out

/-- A `have`: from the place `a` to the place `b`. `later` is what comes after it. -/
partial def haveStep (it : Syntax) (a b : Place) (later : List Syntax := []) : P (Array Block) := do
  let ds ← fresh a b
  let p? := afterAssign? it
  -- a condition that is there already in another form
  if let #[d] := ds then
    if ← (do
        let r ← at? b (do return (← isClass? d.type).isSome && !(← isProp d.type))
        return r.getD false) then return #[]
  let isObj ← match p? with
    | some q => return_ (!(← pat (Patterns.isFact q)))
    | none => pure false
  if ds.isEmpty then return #[]
  if isObj && ds.any (·.isLet) then moveOn; return #[.para (← suppose b ds)]
  if isPattern it || ds.size > 1 then
    let some q := p? | return #[.para (← suppose b ds)]
    return ← obtained q b ds
  let d := ds.back!
  let last := (← get).last
  let given := (← get).eng.given
  let cur ← contextOf later
  let fixed ← match cur with
    | some cur => fixedIn it later cur.lctx
    | none => pure #[]
  let mut c? : Option Clause := none
  -- what the text says here, where its conditions can get numbers. Later sentences have it without those
  let mut said? : Option Clause := none
  let step ← stepOf? it
  let binders := match step with | some s => s.binders | none => #[]
  -- a variable with the name of another one that is there has a different name in the proof
  let clash := binders.any fun d => (a.lctx.findFromUserName? d.userName).isSome
  let isOwn := clash || (step.map (·.isRenamed)).getD false
  if let (true, some s) := (!fixed.isEmpty || isOwn, step) then
    if let some cur := cur then identify cur fixed
    if !binders.isEmpty then
        let left := (binders.filter fun d => !fixed.any (·.1.fvarId == d.fvarId)).map (·.toExpr)
        let r ← at? s.place do
          let t ← mkForallFVars left (← Core.betaReduce (← instantiateMVars s.goal))
          return (← clause t, ← clause t (numbers := true))
        c? := r.map (·.1)
        said? := r.map (·.2)
  if c?.isNone then
    let r := (← at? b (do if ← skipped d.type then return none else return some (← clause d.type, ← clause d.type (numbers := true)))).join
    c? := r.map (·.1)
    said? := r.map (·.2)
  let some c := c? | return #[]
  if c.isTrivial then return #[]
  -- its own number
  let mut said := said?.getD c
  let mut mine : Option Nat := none
  if (← read).eng.used.contains c.key && !given.contains c.key then
    let k := (← get).eng.count + 1
    mine := some k
    let tag (d : Doc) : Doc := d ++ text s!" ({k})"
    said := { said with whole := tag said.whole, body := { said.body with doc := tag said.body.doc } }
    modify fun s => { s with eng := { s.eng with count := k } }
  let bs ← match step, p? with
    | some s, _ => part (tactics s.proof)
    | none, some q => part (proofTerm q)
    | none, none => pure #[]
  let known := (← get).known
  let filter (rs : Array Ref) : Array Ref := withinPlace known (fun x => a.lctx.contains x || (cur.map (·.lctx.contains x)).getD false) rs
  let mut out := #[]
  let mut isLast := true
  match bs with
  | #[] => out := #[.para (sentence said.claim)]
  | #[.why rs _] =>
    -- the same fact in another form, such as `0 < n` for another kind of number
    if mine.isNone && rs.any (·.id == c.key) then isLast := last == c.key
    else out := #[.para (sentence (because last (filter rs) said.claim))]
  | _ =>
    let isChain := match bs with
      | #[.calc ..] => mine.isNone && (!c.pre.isEmpty || c.whole.render == c.body.doc.render && !startsWith c.whole ["if "])
      | _ => false
    if let (true, #[.calc lhs ls]) := (isChain, bs) then
      out := #[putChain (if c.pre.isEmpty then #[] else c.pre ++ text ", ") lhs (ls.map fun l => { l with refs := filter l.refs })]
    else
      isLast := bs.size > 1 && (bs.back? matches some (.why ..))
      -- its variables are known at the end of its proof
      let inner := (← match step with | some s => at? s.place (do clause (← Core.betaReduce (← instantiateMVars s.goal))) | none => pure none).getD c
      out := showing (text "we show that " ++ said.whole) (conclude inner bs)
      let isDeep := out.any fun b => b matches .list _ || b matches .claim ..
      if out.size > 1 && isDeep then
        out := closed (mine.map fun k => text s!"({k})") out
        out := match out[0]? with
          | some (Block.para d) => #[.claim d (out.extract 1 out.size)]
          | _ => #[.claim (sentence (text "we show that " ++ said.whole)) out]
  modify fun s => { s with
    steps := s.steps.push (cleanName d.userName, if fixed.isEmpty && !isOwn then none else some (c, fixed.map (·.2))), count := s.count + 1, last := if isLast then c.key else ""
    eng := { s.eng with given := match mine with | some k => given.insert c.key k | none => given } }
  return out
where return_ (b : Bool) : P Bool := pure b

/-- The parts of what `q` proves. -/
partial def obtained (q : Syntax) (b : Place) (ds : Array LocalDecl) (vs : Array Doc := #[]) : P (Array Block) := do
  let last := (← get).last
  let (rs, hs) ← reasons (← placeOf q) (gather q)
  let eng := (← get).eng
  let some (objs, f) ← found b ds | return #[]
  let isNumbered := (← get).eng.count != eng.count
  let f := if vs.isEmpty then f else f ++ text (if ["such that", "with"].any fun w => (f.render.splitOn s!" {w} ").length > 1 then " and " else " such that ") ++ listOf vs
  -- taking apart a fact that says the same
  if let #[r] := rs then if hs.isEmpty && !objs && r.clause.whole.render == f.render then return #[]
  let mut out := #[]
  let mut rs := rs
  if !hs.isEmpty then
    let c := (← claimOf q).getD { key := "", whole := text "this holds", body := { doc := text "this holds" } }
    moveOn
    let bs := showing (text "we show that " ++ c.whole) (conclude c (← part (proofTerm q)))
    let isDeep := bs.any fun b => b matches .list _ || b matches .claim ..
    let bs := if bs.size == 1 || !isDeep then bs else closed none bs
    out := if bs.size == 1 || !isDeep then bs else match bs[0]? with
      | some (Block.para d) => #[.claim d (bs.extract 1 bs.size)]
      | _ => bs
    rs := #[]
    modify fun s => { s with count := s.count + 1 }
  moveOn
  showed b ds
  if !objs then return out.push (.para (sentence (because last rs (if rs.isEmpty then text "therefore, " ++ having f else having f))))
  -- a variable from a fact that is there says no more than the fact
  if let #[r] := rs then
    if r.kind != .lemma then
      -- the last sentence said that it exists, with the same names
      if r.id == last && !isNumbered && r.clause.whole.render == f.render then return out
      modify fun s => { s with eng }
      let o ← opened b ds
      let isStep := (← get).steps.any fun (x, _) => (findNodes (·.isIdent) q).any fun i => cleanName i.getId.getRoot == x
      if r.id == last || !isStep then
        let lead : Doc := if r.id == last then #[] else text "by assumption, "
        return out.push (.para (if lead.isEmpty then o.doc else sentence (lead ++ f)))
      return out.push (.para (sentence (text "as we have shown, " ++ f)))
  if !hs.isEmpty then return out.push (.para (← suppose b ds))
  return out.push (.para (sentence (because last rs f)))

partial def inLean (it : Syntax) : P (Array Block) := do
  let t := Patterns.squeeze (← pat (Patterns.textOf it))
  modify fun s => { s with inLean := s.inLean.push (firstAtom it) }
  return #[.para (text "This is " ++ lean (if t.length > 120 then (t.take 110).toString ++ " …" else t) ++ text " in Lean.")]

/-- The goals `new`, each with the tactics that prove it. -/
partial def goals (g0 : Goal) (new : Array Goal) (rest : List Syntax) (rs : Array Ref) (word : String := "cases") (newNames : Std.HashSet String := {}) : P (Array Block) := do
  let arms := rest.takeWhile Patterns.isBullet
  let after := rest.drop arms.length
  let mut bodies := (arms.map bodyOf).toArray
  let mut tail := []
  if bodies.size < new.size && !after.isEmpty then bodies := bodies.push after else tail := after
  let isIff ← if new.size == 2 && isIffGoal (instantiateGoal g0.c.mctx g0.type) then pure !(← new.anyM (sameGoal g0 ·)) else pure false
  let mut out := #[]
  let mut clear := true
  for h : i in [0:new.size] do
    let mut g := new[i]
    let mut body := bodies[i]?.getD []
    let mut names := newNames
    if isIff then
      if let it :: its := body then
        if ["intro", "intros", "rintro"].contains (firstAtom it) then
          if let some (_, #[g']) ← effect it then
            let k := startOf it
            let k' := (its.head?.map startOf).getD 0
            modify fun s => { s with moved := s.moved.map fun (j, m) => (if j == k then k' else j, m) }
            for n in (← givenNames it) do names := names.insert n
            g := g'; body := its
    let same ← sameGoal g0 g
    let vs ← values g0 g
    let o ← opened g.toPlace (← fresh g0.toPlace g.toPlace (newNames := names)) vs
    if !o.lets.isEmpty || o.facts.isEmpty then clear := false
    let c ← goalClause g
    moveOn
    let (first, suffix) := if isIff && i == 1 then (text "for the other direction, ", ", as required") else (#[], "")
    out := out.push (caseOf o (some c) (← part (tactics body)) first (again := !same && !(isIff && !o.lets.isEmpty)) suffix)
  let n := match new.size with | 2 => "two" | 3 => "three" | 4 => "four" | k => toString k
  let isPlain := isIff || (clear && rs.all (fun r => r.kind == .lemma || r.kind == .method)) || (causes rs).isEmpty
  return (if isPlain then #[] else #[.para (sentence (causes rs ++ text s!"there are {n} {word}"))]) ++ #[.list out] ++ (← tactics tail)

/-- One new goal, or none. -/
partial def goOn (g0 : Goal) (new : Array Goal) (rest : List Syntax) (rs : Array Ref) (changed : Bool := false) (word : String := "goals") (newNames : Std.HashSet String := {}) : P (Array Block) := do
  match new.size with
  | 0 => return #[← why rs] ++ (← tactics rest)
  | 1 =>
    let some g := new[0]? | return #[]
    let last := (← get).last
    let vs ← values g0 g
    let ds ← fresh g0.toPlace g.toPlace changed newNames
    let same ← sameGoal g0 g
    if !ds.isEmpty then
      showed g.toPlace ds
      if same then
        let some (objs, f) ← found g.toPlace ds | return ← tactics rest
        moveOn
        return before (sentences #[sentence (because last rs (if objs then f else having f)), if vs.isEmpty then #[] else sentence (text "here " ++ listOf vs)]) (← tactics rest)
      let c ← goalClause g
      if !vs.isEmpty && rs.any (·.kind != .method) then
        if let some (true, f) ← found g.toPlace ds then
          moveOn
          return #[.para (sentence (because last rs (f ++ text " such that " ++ listOf vs)))] ++ enoughThen #[] c (← tactics rest)
      let o ← opened g.toPlace ds vs
      moveOn
      return before o.doc (enoughThen rs c (← tactics rest))
    if !vs.isEmpty then
      let c ← goalClause g
      moveOn
      let b ← tactics rest
      return before (sentence (because last rs (having (listOf vs)))) (if same then b else enoughThen #[] c b)
    if same then return ← tactics rest
    let c ← goalClause g
    moveOn
    return enoughThen rs c (← tactics rest)
  | _ => goals g0 new rest (rs.filter (·.doc.render != "looking at each case")) (if ← new.allM (sameGoal g0 ·) then "cases" else word) newNames

partial def tactics (its : List Syntax) : P (Array Block) := do
  let it :: rest := its | return #[]
  let moved ← takeMoved (startOf it)
  if !moved.isEmpty then return ← tactics (moved.toList ++ its)
  let k := it.getKind
  let w := firstAtom it
  if w == "exact" && k != ``Lean.Parser.Tactic.«tactic_<;>_» then
    let e := noParens it[1]
    let hd := if e.getKind == ``Lean.Parser.Term.app then e[0] else e
    if hd.isIdent then
      if let some (_, u) := (← get).inline.reverse.find? (·.1 == cleanName hd.getId.eraseMacroScopes) then
        if let (some s, some p) := (← stepOf? u, ← placeOf e) then
          identify p (← fixedIn u [it] p.lctx)
          if e.isIdent && !s.binders.isEmpty then
            -- the goal is all of the step
            -- a condition that is there already, such as that a type is nonempty
            let keys (p : Place) (ds : Array LocalDecl) : P (Array (LocalDecl × String)) := ds.filterMapM fun d => do
              let k? ← at? p (do if (← roleOf d.toExpr) == .obj then return none else return some (← keyOf d.type))
              return k?.join.map (d, ·)
            let old ← keys p ((p.lctx.foldl (init := #[]) fun ds d => ds.push d).filter fun d => !s.before.contains d.fvarId && !d.isImplementationDetail)
            let known := ((← keys s.place s.binders).filter fun (_, k) => old.any (·.2 == k)).map (·.1.fvarId)
            return caseOf (← opened s.place (s.binders.filter (!known.contains ·.fvarId))) (← at? s.place (clause s.goal)) (← kept (tactics s.proof)) (again := false) ++ (← tactics rest)
          return (← kept (tactics s.proof)) ++ (← tactics rest)
    return (← proofTerm it[1]) ++ (← tactics rest)
  if k == ``Lean.Parser.Tactic.paren then return ← tactics ((Patterns.itemsOf it[1]).toList ++ rest)
  if Patterns.isBullet it || w == "all_goals" || w == "any_goals" || w == "on_goal" then
    let some sq := (findNodes (·.getKind == ``Lean.Parser.Tactic.tacticSeq) it)[0]? | return ← tactics rest
    let b ← kept (tactics (Patterns.itemsOf sq).toList)
    return (if w == "all_goals" || w == "any_goals" then before (text "For each goal that is left:") b else b) ++ (← tactics rest)
  let some (g0, new) ← effect it | return (← inLean it) ++ (← tactics rest)
  let g? := new[0]?
  if silent.contains w then
    -- `open … in tac`
    let inner := if w == "open" || w == "set_option" then (findNodes (·.getKind == ``Lean.Parser.Tactic.tacticSeq) it)[0]? else none
    return ← tactics ((inner.map fun sq => (Patterns.itemsOf sq).toList).getD [] ++ rest)
  if w == "show" then
    let some g := g? | return ← tactics rest
    let c ← goalClause g
    let isNew := !(← sameGoal g0 g)
    let count := (← get).count
    if count == 0 && !isNew then return ← tactics rest
    let last := (← get).last
    moveOn
    let bs ← tactics rest
    if count == 0 then return showing (text "we show that " ++ c.whole) (conclude c bs)
    if let #[.why rs _] := bs then
      -- the parts of the goal are what was shown
      let ps := (← at? g.toPlace do ((conj (← instantiateMVars g.type)).mapM fun e => return (← clause e).key)).getD #[]
      if rs.all (·.kind != .lemma) && !ps.isEmpty && ps.all fun p => rs.any fun r => r.clause.key == p then
        return if last == c.key then #[] else #[.para (sentence (text "therefore, " ++ c.claim))]
      -- what the text said last needs no number here
      if last != "" && rs.any fun r => r.kind == .place && r.clause.key == last then
        return #[.para (sentence (because last (rs.map fun r => if r.clause.key == last then { r with kind := .fact } else r) c.claim))]
    return showing (text "it remains to show that " ++ c.whole) (conclude c bs) ", but this "
  if w == "have" || w == "let" || w == "set" || w == "have'" then
    let its' ← inOrder its
    if its'.head?.map startOf != some (startOf it) || its'.map startOf != its.map startOf then return ← tactics its'
    let some g := new.back? | return ← tactics rest
    if new.size > 1 then return ← goals g0 new rest #[] "goals"
    if w == "set" then return before (← suppose g.toPlace ((← fresh g0.toPlace g.toPlace).filter (·.isLet))) (← tactics rest)
    if let some x := haveName it then
      if (← isLastStep it rest) || (← isDirection it x rest) || (← isSource it x rest) then
        modify fun s => { s with inline := s.inline.push (x, it) }
        return ← tactics rest
      if let some k ← homeOf it rest then
        modify fun s => { s with moved := s.moved.push (k, it) }
        return ← tactics rest
      if let some (by_, since) ← isAside x it g rest then
        modify fun s => { s with asides := s.asides.push (x, by_, since) }
        return ← tactics rest
    return (← haveStep it g0.toPlace g.toPlace (← withInline rest)) ++ (← tactics rest)
  if w == "suffices" then
    let some g := g? | return ← tactics rest
    let from_ := (findNodes (fun s => s.getKind == ``Lean.Parser.Term.fromTerm || s.getKind == ``Lean.Parser.Term.byTactic' || s.getKind == ``Lean.Parser.Term.byTactic) it)[0]?
    moveOn
    let b ← match from_ with
      | some f => kept (if firstAtom f == "by" then tactics (items f) else proofTerm f[1])
      | none => pure #[]
    let c ← goalClause g
    return before (sentence (text "it is enough to show that " ++ c.whole)) (finish b) ++ before (if isLong c.whole then text "Now we show it." else sentence (text "now we show that " ++ c.whole)) (← tactics rest)
  if w == "calc" then
    let c ← chain it
    let some g := g? | return c ++ (← tactics rest)
    return c ++ enoughThen #[] (← goalClause g) (← tactics rest)
  tacticsTaking g0 new it rest

/-- A short step that uses no other step and that only the last sentence uses, after other steps. Its lemmas, and what they need. -/
partial def isAside (x : String) (it : Syntax) (g : Goal) (rest : List Syntax) : P (Option (Array Doc × Array Doc)) := do
  if (← get).count == 0 then return none
  let e :: before := rest.reverse | return none
  if firstAtom e != "exact" || before.any (firstAtom · != "show") || (← usedIn x e).size != 1 then return none
  let some { binders := #[], .. } ← stepOf? it | return none
  let some q := afterAssign? it | return none
  if (noParens q).getKind == ``Lean.Parser.Term.byTactic then return none
  if ← (← get).steps.anyM fun (y, _) => return !(← usedIn y q).isEmpty then return none
  let some d := g.lctx.lastDecl | return none
  let old ← get
  let r ← (do
    let some c ← at? g.toPlace (clause d.type) | return none
    if !c.pre.isEmpty || width c.whole > 40 then return none
    let (_, hs) ← reasons (← placeOf e[1]) (gather e[1])
    if !hs.isEmpty then return none
    let #[.why rs _] ← kept (proofTerm q) | return none
    let by_ := rs.filter (·.kind == .lemma)
    let since := rs.filter (·.kind == .fact)
    if by_.isEmpty || by_.size + since.size != rs.size || since.any (!·.clause.pre.isEmpty) then return none
    return some (by_.map (·.doc), since.map (·.clause.body.doc)))
  if r.isNone then set old
  return r

/-- A tactic that takes a fact or a variable apart, and what comes after it. -/
partial def tacticsTaking (g0 : Goal) (new : Array Goal) (it : Syntax) (rest : List Syntax) : P (Array Block) := do
  let k := it.getKind
  let w := firstAtom it
  let g? := new[0]?
  if k == ``Lean.Parser.Tactic.«tactic_<;>_» && isSplit w then return ← tacticsOther g0 new it rest
  if w == "obtain" || w == "rcases" || w == "cases'" || w == "choose" then
    let inline := (← get).inline
    let e? := (sourceOf it).map fun e =>
      if !e.isIdent then e else ((inline.reverse.find? (·.1 == cleanName e.getId.eraseMacroScopes)).bind (afterAssign? ·.2)).getD e
    let isFact ← match e? with | some e => pat (Patterns.isFact e) | none => pure false
    let newNames ← givenNames it
    if let #[g] := new then
      let ds ← fresh g0.toPlace g.toPlace (newNames := newNames)
      let same ← sameGoal g0 g
      if let (some e, true, true) := (e?, isFact, !ds.isEmpty) then
        let vs ← values g0 g
        let c ← goalClause g
        -- "there is `y` such that `x = f(y)`"
        let old := (← get).eng
        let isPlain ← match ← found g.toPlace ds with
          | some (true, f) => pure !(["for every ", "for all ", "if "].any fun w => (f.render.splitOn w).length > 1)
          | _ => pure false
        modify fun s => { s with eng := old }
        let bs ← obtained e g.toPlace ds (if isPlain then vs else #[])
        let vs := if isPlain then #[] else vs
        let b ← tactics rest
        return bs ++ before (if vs.isEmpty then #[] else sentence (text "here " ++ listOf vs)) (if same then b else enoughThen #[] c b)
    if let (some e, true) := (e?, isFact) then
      let (rs, hs) ← reasons (some g0.toPlace) (gather e)
      if hs.isEmpty then return ← goOn g0 new rest rs (word := "cases") (newNames := newNames)
      let c := (← claimOf e).getD { key := "", whole := text "this holds", body := { doc := text "this holds" } }
      let b := showing (text "we show that " ++ c.whole) (conclude c (← part (proofTerm e)))
      return b ++ (← goOn g0 new rest #[{ kind := .fact, clause := c }] (word := "cases") (newNames := newNames))
    return ← goOn g0 new rest #[] (word := "cases") (newNames := newNames)
  if w == "induction" || w == "cases" || w == "match" then
    let targetAt := (findNodes (·.getKind == ``Lean.Parser.Tactic.elimTarget) it)[0]?
    let isOnFact ← match targetAt with | some t => pat (Patterns.isFact t.getArgs.back!) | none => pure false
    let target ← match targetAt with
      | some t => do
        let e := t.getArgs.back!
        if ← pat (Patterns.isFact e) then pure ((← claimOf e).map fun c => text "the proof that " ++ c.whole) else objDoc e
      | none => pure none
    let lead := if w == "induction" then (match target with | some t => text "We use induction on " ++ t ++ text "." | none => text "We use induction.") else #[]
    if w == "match" then
      return before lead (← alternatives (some g0.toPlace) (topNodes (·.getKind == ``Lean.Parser.Term.matchAlt) it)) ++ (← tactics rest)
    let alts := topNodes (·.getKind == ``Lean.Parser.Tactic.inductionAlt) it
    if alts.isEmpty then
      if new.size == 1 then return ← goOn g0 new rest #[]
      return ← goals g0 new rest #[]
    let lastOne := (alts.back?.map startOf).getD 0
    let is ← alts.mapM fun a => part do
      let body := bodyOf a
      let name := (((Patterns.squeeze (← pat (Patterns.textOf a[0]))).splitOn " ").getD 1 "_").replace "@" ""
      let isTwo := w == "induction" && alts.size == 2
      let first := if isTwo && ["zero", "nil", "empty", "base", "refl"].contains name then text "for the base case, "
        else if isTwo && ["succ", "cons", "insert", "tail", "step"].contains name then text "for the induction step, "
        else if alts.size == 1 then #[] else text "in the case " ++ lean name ++ text ", "
      moveOn
      for t in body do
        if let some (g, _) ← effect t then
          let ds ← fresh g0.toPlace g.toPlace (isCase := true)
          let (vs, ds) ← match targetAt with
            | some t => if isOnFact && w == "induction" then indexValues g0 g t.getArgs.back! ds else pure (#[], ds)
            | none => pure (#[], ds)
          -- "for the base case, `y = x`, and …"
          let first := if vs.isEmpty || first.isEmpty || !ds.isEmpty then first else first ++ listOf vs ++ text ", and "
          let o ← opened g.toPlace ds
          let same ← sameGoal g0 g
          let c ← goalClause g
          if w == "induction" then for d in ds do
            if isHypothesis d.userName then
              if let some k ← at? g.toPlace (keyOf d.type) then modify fun s => { s with hypotheses := s.hypotheses.push k }
          return caseOf o (some c) (← tactics body) first (again := !same) (if isTwo && startOf a == lastOne then ", as required" else "")
      return before (if first.isEmpty then #[] else sentence first) (← tactics body)
    if let #[i] := is then return before lead i ++ (← tactics rest)
    return (if lead.isEmpty then #[] else #[.para lead]) ++ #[.list is] ++ (← tactics rest)
  tacticsOpening g0 new it rest

/-- A tactic that starts a part of a proof. -/
partial def tacticsOpening (g0 : Goal) (new : Array Goal) (it : Syntax) (rest : List Syntax) : P (Array Block) := do
  let k := it.getKind
  let w := firstAtom it
  let g? := new[0]?
  if w == "intro" || w == "intros" || (w == "rintro" && new.size == 1) || ((w == "ext" || w == "funext" || w == "ext1") && new.size == 1) then
    let some g := g? | return ← tactics rest
    let vs ← values g0 g
    let o ← opened g.toPlace (← fresh g0.toPlace g.toPlace (newNames := ← givenNames it)) vs
    let c ← goalClause g
    let isExt := w == "ext" || w == "funext" || w == "ext1"
    let same ← sameGoal g0 g
    moveOn
    return caseOf o (some c) (← tactics rest) (again := !same && (isExt || (o.lets.isEmpty && o.facts.isEmpty)))
  if w == "by_contra" || w == "by_contra!" then
    let some g := g? | return ← tactics rest
    let ds ← fresh g0.toPlace g.toPlace
    let some (_, f) ← found g.toPlace ds | return ← tactics rest
    let c ← goalClause g
    let keys := (← opened g.toPlace ds).keys
    modify fun s => { s with last := if h : keys.size = 1 then keys[0] else "" }
    let bs ← tactics rest
    let lead := text "Suppose, for a contradiction, that " ++ f ++ text "."
    if let #[.why rs _] := bs then
      return #[.para (lead ++ text " " ++ sentence (text "then " ++ because "" (rs.filter fun r => !keys.contains r.id) c.claim))]
    if let #[.against rs _ c but] := bs then
      return #[.para (lead ++ text " " ++ sentence (text "then " ++ because "" (rs.filter fun r => !keys.contains r.id) c.claim ++ contradicting but))]
    return before lead (conclude c bs)
  if w == "contrapose" || w == "contrapose!" then
    let some g := g? | return ← tactics rest
    let o ← opened g.toPlace (← fresh g0.toPlace g.toPlace)
    let c ← goalClause g
    moveOn
    return before (sentences #[text "We show the contrapositive.", o.doc]) (enoughThen #[] c (← tactics rest))
  if w == "exfalso" then
    moveOn
    return before (text "It is enough to derive a contradiction.") (← tactics rest)
  if w == "left" || w == "right" then
    let some g := g? | return ← tactics rest
    return enoughThen #[] (← goalClause g) (← tactics rest)
  if w == "use" || w == "exists" || w == "existsi" then
    let ds ← (it[1].getSepArgs ++ it.getArgs.flatMap (·.getSepArgs)).filterMapM objDoc
    let lead := match ds[0]? with | some d => text "Take " ++ d ++ text "." | none => #[]
    moveOn
    if new.isEmpty then return #[.para (sentences #[lead, text "This has the required properties by definition."])] ++ (← tactics rest)
    return before lead (← goOn g0 new rest #[])
  tacticsUsing g0 new it rest

/-- A tactic that uses lemmas. -/
partial def tacticsUsing (g0 : Goal) (new : Array Goal) (it : Syntax) (rest : List Syntax) : P (Array Block) := do
  let k := it.getKind
  let w := firstAtom it
  let g? := new[0]?
  if w == "refine" || w == "refine'" || w == "apply" || w == "convert" || w == "filter_upwards" || w == "convert_to" then
    let e := if w == "convert" then (it.getArgs.find? fun a => !a.isAtom && (rangeOf a).isSome && a.getKind != ``Lean.Parser.Tactic.optConfig).getD it[1] else it[1]
    if w == "refine" || w == "refine'" || w == "apply" then
      let k := (findNodes (·.getKind == ``Lean.Parser.Term.syntheticHole) e).size
      if k == new.size && k > 0 then
        let arms := rest.takeWhile Patterns.isBullet
        let after := rest.drop arms.length
        let bodies := arms.map bodyOf ++ (if after.isEmpty then [] else [after])
        if bodies.length == k then
          let old := (← get).holes
          modify fun s => { s with holes := bodies.toArray }
          let b ← proofTerm e
          modify fun s => { s with holes := old }
          return b
      if new.isEmpty && k == 0 then return (← proofTerm e) ++ (← tactics rest)
    let (rs, hs) ← reasons (some g0.toPlace) (if w == "filter_upwards" then usesOf it else gather e)
    let hs := hs.filter fun h => (noParens h).getKind != ``Lean.Parser.Term.syntheticHole
    if hs.isEmpty then return ← goOn g0 new rest rs
    let first ← parts hs
    return first ++ (← goOn g0 new rest rs)
  if w == "constructor" then
    return ← goals g0 new rest #[] "parts"
  if w == "simpa" || w == "simp" then
    if let some u := usingTerm? it then
      let (_, hs) ← withScope (some g0.toPlace) (gather u)
      if !hs.isEmpty then
        let rs := addRefs (← reasons (some g0.toPlace) (usesOf it)).1 #[method "simplification"]
        let c ← claimOf u
        moveOn
        let b ← proofTerm u
        return (match c with | some c => enoughThen rs c b | none => b) ++ (← tactics rest)
  if let some bs ← rewriting g0 (it :: rest) then return bs
  -- `rw [a]; rw [b]` is one rewriting
  if let some rs ← withScope (some g0.toPlace) (flatTac it) then
    return ← goOn g0 new rest (← within (some g0.toPlace) rs) (changed := !(findNodes (·.getKind == ``Lean.Parser.Tactic.location) it).isEmpty)
  tacticsOther g0 new it rest

/-- A sequence of rewrites that proves `a = b`, as a calculation with a line for each rewrite that changes the text. What changes `b` comes at the end, the other
way round. Nothing if that has less than two lines, or if a line would be too long. -/
partial def rewriting (g0 : Goal) (its : List Syntax) : P (Option (Array Block)) := do
  let isRw (it : Syntax) : Bool := ["rw", "rwa"].contains (firstAtom it) && it.getKind != ``Lean.Parser.Tactic.«tactic_<;>_» &&
    (findNodes (·.getKind == ``Lean.Parser.Tactic.location) it).isEmpty
  let rws := its.takeWhile isRw
  let rest := its.drop rws.length
  let some last := rws.getLast? | return none
  if rest.length > 2 then return none
  let old ← get
  let r? ← (do
    let some (op, (l0, lk0), (r0, rk0)) ← sides g0 | return none
    if l0.render == r0.render then return none
    let mut (lk, rk) := (lk0, rk0)
    let mut goal := g0
    -- each side with the reasons for the change to it
    let mut ls : Array (Doc × Array Ref) := #[(l0, #[])]
    let mut rs : Array (Doc × Array Ref) := #[(r0, #[])]
    let mut waiting : Array Ref := #[]
    for it in rws do
      for (rule, term) in rulesOf it do
        let some (_, #[g]) ← effect rule | return none
        let some (op', (l, lk'), (r, rk')) ← sides g | return none
        -- `a ≤ b ↔ c ≤ d` changes the claim, and not its sides
        if op' != op || (← aboutClaims goal.toPlace term) then return none
        let (refs, hs) ← reasons (some goal.toPlace) (gather term)
        if !hs.isEmpty then return none
        let (isL, isR) := (lk != lk', rk != rk')
        (lk, rk) := (lk', rk')
        if isL || isR then
          if isL then ls := ls.push (l, addRefs waiting refs)
          if isR then rs := rs.push (r, addRefs waiting refs)
          waiting := #[]
        -- a rule that changes nothing in the text explains the line before it
        else if ls.size > 1 then ls := ls.modify (ls.size - 1) fun (l, old) => (l, addRefs old refs)
        else waiting := addRefs waiting refs
        goal := g
    let some (_, new) ← effect last | return none
    let (l, r) := (ls.back!.1, rs.back!.1)
    let mut lines : Array Line := (ls.extract 1 ls.size).map fun (d, refs) => { op := "=", rhs := d, refs }
    if new.isEmpty then
      if !rest.isEmpty then return none
      if firstAtom last == "rwa" then lines := lines.push { op, rhs := r, refs := addRefs waiting (← assumed goal) }
      else if l.render != r.render then lines := lines.push { op, rhs := r, refs := waiting }
    else
      moveOn
      match ← tactics rest with
      | #[.why refs _] => lines := lines.push { op, rhs := r, refs := addRefs waiting refs }
      | #[.calc l' more] =>
        if l'.render != l.render || !((more.back?.map fun m => m.rhs.render == r.render).getD false) then return none
        lines := lines ++ more
      | _ => return none
    for i in [1:rs.size] do
      let k := rs.size - i
      lines := lines.push { op := "=", rhs := rs[k - 1]!.1, refs := rs[k]!.2 }
    -- rules such as `add_assoc` have no note, and they are one line with what comes next
    let isBare (l : Line) : Bool := l.op == "=" && l.refs.all (·.kind == .method)
    let mut out : Array Line := #[]
    for l in lines do
      if let some m := out.back? then if isBare m then out := out.pop.push l; continue
      out := out.push l
    let far := out.foldl (fun n l => max n (width l.rhs)) (width l0)
    if out.size < 2 || far + 4 > lineWidth then return none
    return some (l0, out))
  let some (l0, lines) := r? | set old; return none
  moveOn
  return some #[.calc l0 lines]
where
  /-- is the rule about claims, like `a = b ↔ b = a`? -/
  aboutClaims (p : Place) (e : Syntax) : P Bool := do
    let isClaims (t : Expr) : MetaM Bool := do
      forallTelescopeReducing (← instantiateMVars t) fun _ b => return b.isAppOf ``Iff || (b.isAppOfArity ``Eq 3 && (b.getArg! 0).isProp)
    if let some (p, t) ← factOf e then return ((← at? p (isClaims t)).getD false)
    let some n ← pat (Patterns.spine' e) | return false
    let some ci := (← read).pat.env.find? n | return false
    return (← at? p (isClaims ci.type)).getD false
  /-- the relation of a goal and its two sides, as formulas and with the same names for all bound variables -/
  sides (g : Goal) : P (Option (String × (Doc × String) × (Doc × String))) := do
    let r ← at? g.toPlace do
      let e := (← Core.betaReduce (← instantiateMVars g.type)).consumeMData
      let some op := (match e.getAppFn.constName? with
        | some ``Eq => some "=" | some ``LE.le => some "≤" | some ``LT.lt => some "<" | some ``GE.ge => some "≥" | some ``GT.gt => some ">" | some ``HasSubset.Subset => some "⊆"
        | _ => none) | return none
      if e.getAppNumArgs < 3 || (e.isAppOf ``Eq && (e.getArg! 0).isProp) then return none
      let side (x : Expr) : E Out := do symbolic x (← any x)
      let l ← side e.appFn!.appArg!
      let r ← side e.appArg!
      if !l.doc.isMath || !r.doc.isMath then return none
      let key (x : Expr) : E String := return (← side (← anonymous x)).doc.render
      let old ← get
      let (lk, rk) := (← key e.appFn!.appArg!, ← key e.appArg!)
      -- `≤` is `⊆` for some things
      let whole := ((← prop e).doc.toList.map (·.2)).foldl (· ++ ·) ""
      set old
      let str (d : Doc) : String := (d.toList.map (·.2)).foldl (· ++ ·) ""
      let (a, b) := (str (l.at 51), str (r.at 51))
      let op := if whole.startsWith a && whole.endsWith b then ((whole.drop a.length).dropEnd b.length).trimAscii.toString else op
      return some (op, (l.at 51, lk), (r.at 51, rk))
    return r.join
  /-- the hypothesis that closes the goal -/
  assumed (g : Goal) : P (Array Ref) := do
    let t := instantiateGoal g.c.mctx g.type
    for d in g.lctx do
      if !d.isImplementationDetail && instantiateGoal g.c.mctx d.type == t then return (← nameRef g.toPlace d.fvarId).toArray
    return #[method "assumption"]

/-- Any other tactic. -/
partial def tacticsOther (g0 : Goal) (new : Array Goal) (it : Syntax) (rest : List Syntax) : P (Array Block) := do
  let k := it.getKind
  let w := firstAtom it
  let g? := new[0]?
  if k == ``Lean.Parser.Tactic.«tactic_<;>_» then
    if let some (_, parts) ← effect it[0] then
      if parts.size > 1 && new.isEmpty then
        -- the same reason for each case
        if let some rs ← withScope (some g0.toPlace) (forMany (flatTac it[2])) then
          let rs := rs.filter (·.kind != .method)
          let is ← parts.mapM fun g => do
            let vs ← values g0 g
            let o ← opened g.toPlace (← fresh g0.toPlace g.toPlace) vs
            return caseOf o (some (← goalClause g)) #[.why rs ""]
          return #[.list is] ++ (← tactics rest)
    let a ← tactics [it[0]]
    let b ← tactics [it[2]]
    return a ++ before (text "In each case:") b ++ (← tactics rest)
  if ["specialize", "replace", "injection", "injections", "symm", "symm_saturate", "trans", "transitivity", "by_cases", "by_cases!", "ext", "funext", "ext1", "split_ifs", "split", "rintro", "swap", "generalize", "apply_fun", "nontriviality", "wlog", "peel", "fin_cases", "interval_cases", "lift", "refine_lift", "induction'", "induction_on"].contains w then
    if w == "specialize" then return ← goOn g0 new rest (← reasons (some g0.toPlace) (gather it[1])).1 (changed := true)
    if w == "replace" then if let some g := g? then return (← haveStep it g0.toPlace g.toPlace) ++ (← tactics rest)
    return ← goOn g0 new rest (← reasons (some g0.toPlace) (usesOf it)).1
  -- its lemmas have parts that need a proof
  if let some (_, m) := methods.find? (·.1 == w) then
    let (rs, hs) ← reasons (some g0.toPlace) (usesOf it)
    if !hs.isEmpty && (usingTerm? it).isNone then
      let first ← parts hs
      return first ++ (← goOn g0 new rest (addRefs rs #[method m]))
  -- a tactic without a word for it
  let t := Patterns.squeeze (← pat (Patterns.textOf it))
  modify fun s => { s with inLean := s.inLean.push w }
  goOn g0 new rest #[{ kind := .defn, doc := lean (if t.length > 120 then (t.take 110).toString ++ " …" else t) }]

end

/-- The proof of a theorem. `val` is what follows its statement. -/
def proof (val : Syntax) : P (Array Block) := do
  if val.getKind == ``Lean.Parser.Command.declValEqns then
    return finish (← alternatives none (topNodes (·.getKind == ``Lean.Parser.Term.matchAlt) val))
  if val.getKind == ``Lean.Parser.Command.whereStructInst then
    return finish (← parts ((findNodes (·.getKind == ``Lean.Parser.Term.structInstFieldDef) val).map (·.getArgs.back!)))
  return finish (← proofTerm val[1])

end Paclib.English
