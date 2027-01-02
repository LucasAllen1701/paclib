import Paclib.Tactic.English.Render
import Lean.Meta.Eqns

/-!
# `paclib english`: whole declarations

`intros` writes variables and hypotheses as sentences. Conditions on a type are said together with it: `{G : Type*} [Group G] [Finite G]` is
"Let `G` be a finite group". `statement` writes a theorem, a definition, a structure or an inductive type.
-/

namespace Paclib.English

open Lean Meta

/-- What is said about a type: "a `finite` `commutative ring` that `is local`". -/
structure Desc where
  adjs : Array String := #[]
  /-- singular and plural -/
  noun : Option (Doc × Doc) := none
  /-- verbs for one and for several, and what follows them -/
  more : Array (String × String × Doc × Doc) := #[]
  /-- conditions that do not start with the type -/
  facts : Array Out := #[]

def Desc.text (d : Desc) (plural : Bool) (base : Doc × Doc) : Doc := Id.run do
  let (one, many) := d.noun.getD base
  let mut out := (if plural then many else one)
  if !d.adjs.isEmpty then out := English.text (" ".intercalate d.adjs.toList ++ " ") ++ out
  if !d.more.isEmpty then
    let parts := d.more.map fun (v, vs, a, b) => English.text ((if plural then vs else v) ++ " ") ++ (if plural then b else a)
    out := out ++ English.text " that " ++ listOf parts
  return if plural then out else English.text (article out) ++ out

/-- Find conditions among `conds` that the patterns fit. The answer has the phrase's arguments and the conditions that it says. -/
partial def matchJoint (pats : List Pattern) (conds : Array Expr) (own : Expr → Bool) (used : Array Expr) (bs : Bindings) :
    E (Option (Bindings × Array Expr)) := do
  match pats with
  | [] => return some (bs, used)
  | p :: ps =>
    for c in conds do
      if used.contains c || (!p.only && !own c) then continue
      let t ← instantiateMVars (← inferType c)
      let r ← matchPattern p t bs fun bs _ => matchJoint ps conds own (if p.only then used else used.push c) bs
      if r.isSome then return r
    return none

/-- Add the phrase `p` about the type `T` to `d`. -/
def Desc.add (d : Desc) (T : Expr) (p : Phrase) (bs : Bindings) : E Desc := do
  let isT (n : String) : Bool := bs.any fun (m, e) => m == n && e == T
  let rest (s : String) : E (Doc × Doc) := do
    let q := { p with pieces := #[.lit .text s] ++ p.pieces.extract 2 p.pieces.size }
    return ((← fill q bs).doc, (← fill q bs true).doc)
  let fact : E Desc := return { d with facts := d.facts.push { ← fill p bs with prec := 10 } }
  match (p.pieces[0]? : Option Piece), (p.pieces[1]? : Option Piece) with
  | some (.slot _ n _), some (.lit .text s) =>
    if !isT n then return ← fact
    for a in [" is a ", " is an "] do
      if s.startsWith a then
        let r ← rest (s.drop a.length).toString
        if d.noun.isNone then return { d with noun := some r }
        return { d with more := d.more.push ("is also " ++ (article r.1).trimAsciiEnd.toString, "are also", r.1, r.2) }
    if s.startsWith " is " then
      let w := (s.drop 4).toString
      if p.pieces.size == 2 && !w.contains ' ' then return { d with adjs := d.adjs.push w }
      let r ← rest w
      return { d with more := d.more.push ("is", "are", r.1, r.2) }
    if s.startsWith " has " then
      let r ← rest (s.drop 5).toString
      return { d with more := d.more.push ("has", "have", r.1, r.2) }
    fact
  | _, _ => fact

/-- What the conditions `conds` say about `T`. `all` has every condition of the statement. -/
def describe (T : Expr) (conds all : Array Expr) : E Desc := do
  let mut d : Desc := {}
  let mut left := conds
  for en in (← read).phrases.joint do
    let l := left
    if let some (bs, used) ← matchJoint en.pats.toList (l ++ all.filter (!l.contains ·)) (l.contains ·) #[] #[] then
      -- the phrase is about `T`, and not about another type that has the same conditions
      left := left.filter (!used.contains ·)
      if let some p := en.main then d ← d.add T p bs
  for c in left do
    let t ← instantiateMVars (← inferType c)
    if ← skipped t then continue
    let r ← lookup t fun en bs rest => return if rest.isEmpty then en.main.map (·, bs) else none
    match r with
    | some (p, bs) => d ← d.add T p bs
    | none => d := { d with facts := d.facts.push (← prop t) }
  return d

def capital (d : Doc) : Doc :=
  match (d[0]? : Option (Kind × String)) with
  | some (.text, s) => (#[(Kind.text, s.capitalize)] : Doc) ++ d.extract 1 d.size
  | _ => d

def sentence (d : Doc) : Doc := capital d ++ text "."

/-- Are these the same type, or both `Type` or both families of types? -/
def sameKind (a b : Expr) : Bool :=
  let f (e : Expr) := e.replaceLevel fun _ => some .zero
  a == b || (a.getForallBody.isSort && f a == f b)

/-- "Let A, let B, and let C." -/
def letSentence (lets : Array Doc) : Doc :=
  sentence (joinWith (text ", ") (text ", and ") (lets.map (text "let " ++ ·)))

/-- The variables and hypotheses `xs`: a sentence with all variables, and one with all hypotheses. -/
def intros (xs : Array Expr) : E (Array Doc) := do
  let mut roles := #[]
  for x in xs do roles := roles.push (← roleOf x)
  let pos : Std.HashMap FVarId Nat := xs.foldl (init := {}) fun m x => m.insert x.fvarId! m.size
  -- the type that each condition is about: the last variable in it, if that is a type or a family of types
  let mut about : Std.HashMap Nat (Array Expr) := {}
  let mut folded : Std.HashSet Nat := {}
  let conds := (xs.zip roles).filterMap fun (x, r) => if r == .cond then some x else none
  for h : i in [0:xs.size] do
    if roles[i]! != .cond then continue
    let t ← instantiateMVars (← inferType xs[i])
    let args ← forallTelescope t fun _ b => return (← splitArgs b).1
    let mut last := none
    for a in args do
      for f in (collectFVars {} a).fvarIds do
        if let some j := pos.get? f then if last.all (· < j) then last := some j
    if let some j := last then
      let isType ← forallTelescope (← inferType xs[j]!) fun _ b => return (← whnfR b).isSort && !b.isProp
      if isType && roles[j]! == .obj then
        about := about.insert j ((about.getD j #[]).push xs[i]); folded := folded.insert i
  let mut lets : Array Doc := #[]
  let mut facts : Array Out := #[]
  let mut i := 0
  while i < xs.size do
    let x := xs[i]!
    if folded.contains i then i := i + 1; continue
    let name (y : Expr) : E String := return cleanName (← y.fvarId!.getUserName)
    let t ← inferType x
    match roles[i]! with
    | .obj =>
      -- the next variables of the same kind
      let next (j : Nat) : Nat := Id.run do
        let mut j := j
        while j < xs.size && folded.contains j do j := j + 1
        return j
      let isType ← forallTelescope t fun _ b => return (← whnfR b).isSort && !b.isProp
      if isType then
        let say (j : Nat) : E Desc := do
          let y := xs[j]!
          let cs := about.getD j #[]
          forallTelescope (← inferType y) fun is _ => do
            if is.isEmpty then return ← describe y cs conds
            -- a family: conditions on every member
            let mut d : Desc := {}
            for c in cs do
              if ← skipped (← inferType c) then continue
              d := { d with facts := d.facts.push (← prop (← inferType c)) }
            return d
        let base ← noun t
        let base := (base.sing, base.plur)
        let d ← say i
        let mut names := #[← name x]
        let mut more := d.facts
        let mut j := next (i + 1)
        while j < xs.size do
          if roles[j]! != .obj || !sameKind (← inferType xs[j]!) t then break
          let d' ← say j
          if (d'.text false base).render != (d.text false base).render then break
          names := names.push (← name xs[j]!); more := more ++ d'.facts
          j := next (j + 1)
        lets := lets.push (andMath names ++ text " be " ++ d.text (names.size > 1) base)
        facts := facts ++ more
        i := j
      else
        let mut names := #[← name x]
        let mut j := next (i + 1)
        while j < xs.size do
          if roles[j]! != .obj || !sameKind (← inferType xs[j]!) t then break
          names := names.push (← name xs[j]!); j := next (j + 1)
        let n ← noun t
        -- "Let `x ∈ s`" for `x` with the hypothesis `x ∈ s`
        if names.size == 1 && j < xs.size && roles[j]! == .fact then
          if let some o ← condOrFact (← inferType xs[j]!) then
            if let #[(.math, w)] := o.doc then
              if w.startsWith (names[0]! ++ " ∈ ") then
                lets := lets.push (math w)
                i := next (j + 1)
                continue
        lets := lets.push <| if n.isSet then n.named names else andMath names ++ text " be " ++ (if names.size > 1 then n.plur else n.a)
        i := j
    | _ =>
      if let some o ← condOrFact t then facts := facts.push (← numbered t o)
      i := i + 1
  return (if lets.isEmpty then #[] else #[letSentence lets]) ++ (if facts.isEmpty then #[] else #[sentence (text "suppose that " ++ factList facts)])

/-- What the text says about the names in its formulas. -/
structure Said where
  /-- whole sentences that go first: "Let `T_{t} : M → M` be the map `x ↦ t · x`." -/
  first : Array Doc := #[]
  /-- "`finRotate` n is the rotation", to go on with "here" or "where" -/
  here : Doc := #[]
  /-- the same, for what needs its own sentence -/
  more : Array Doc := #[]
deriving Inhabited

def Said.after (s : Said) : Array Doc := (if s.here.isEmpty then s.more else #[s.here] ++ s.more).map fun d => text "Here " ++ d ++ text "."

/-- What the names of Lean in the formulas of `texts` stand for: "`finRotate` n is the rotation of `{0, …, n − 1}` by one place". Each is said once, for the
shortest formula with it, and `done` has those that the reader knows. With `write`, something follows `texts`, and it is "write `finRotate` n for the rotation". A
letter for a function with a formula comes before the sentence, if the variables in it are known there. -/
def explain (names : Array Named) (done : NameSet) (texts : Array Doc) (write : Bool := false) : Said × NameSet := Id.run do
  let mut done := done
  let mut texts := texts
  let mut out : Array Doc := #[]
  let mut first : Array Doc := #[]
  let mut more : Array Doc := #[]
  let mut i := 0
  while i < texts.size do
    let has (n : Named) : Bool := texts[i]!.any fun (k, s) => k == .math && (s.splitOn n.short).length > 1
    -- a definition without a phrase has nothing that explains it, and "`degree` is the degree" says nothing
    for n in names.filter fun n => has n && (n.isOnce || n.arrow.isSome || !n.long.isMath) && (plain n.long.render).toLower != "the " ++ (plain (math n.short).render).toLower do
      if done.contains n.id then continue
      done := done.insert n.id
      let best := (names.filter fun m => m.id == n.id && has m).foldl (fun a b => if b.short.length < a.short.length then b else a) n
      let isFirst := write || (best.isKnown && best.long.any (·.1 == .math))
      if best.isOnce then
        if write then first := first.push (sentence (text "recall that " ++ best.long)) else more := more.push best.long
      else if let some a := best.arrow then
        if isFirst then first := first.push (sentence (text "let " ++ a ++ text " be " ++ best.long)) else out := out.push (a ++ text " is " ++ best.long)
      else out := out.push (if write then (if out.isEmpty then text "write " else #[]) ++ math best.short ++ text " for " ++ best.long else math best.short ++ text " is " ++ best.long)
      texts := texts.push best.long
    i := i + 1
  let here := joinWith (text ", ") (text ", and ") out
  return (if write then { first := if here.isEmpty then first else first.push (sentence here) } else { first, here, more }, done)

/-- What is new in a proof: "let `m` be a maximal ideal of `R` such that …", and the facts that are not about a new variable. -/
def openings (xs : Array Expr) : E (Array Doc × Array Out) := do
  let mut lets : Array Doc := #[]
  let mut free : Array Out := #[]
  let mut i := 0
  while i < xs.size do
    let x := xs[i]!
    if (← roleOf x) != .obj then
      if let some o ← condOrFact (← inferType x) then free := free.push (← numbered (← inferType x) o)
      i := i + 1
      continue
    let t ← inferType x
    let j ← sameType xs t (i + 1)
    let k ← notObj xs j
    let names ← (xs.extract i j).mapM fun y => return cleanName (← y.fvarId!.getUserName)
    let mut facts : Array Out := #[]
    for y in xs.extract j k do
      if let some o ← condOrFact (← inferType y) then facts := facts.push (← numbered (← inferType y) o)
    let n ← noun t
    let such (verb : String) (fs : Array Out) : Doc := if fs.isEmpty then #[] else
      if fs.all fun o => o.doc.isMath && width o.doc < 30 then text " with " ++ factList fs else text s!"{verb} such that " ++ factList fs
    -- `x ∈ s` in place of the name
    let mut head := math (", ".intercalate names.toList)
    let mut isSet := n.isSet
    if let some o := facts[0]? then
      if let #[(.math, s)] := o.doc then
        if names.size == 1 && s.startsWith (names[0]! ++ " ∈ ") then
          head := math s; isSet := true; facts := facts.extract 1 facts.size
        else if n.isSet && names.size == 1 && relations.any (fun r => s.startsWith (names[0]! ++ " " ++ r)) then
          head := math s; facts := facts.extract 1 facts.size
        else if n.isSet then head := n.named names
      else if n.isSet then head := n.named names
    else if n.isSet then head := n.named names
    if isSet then lets := lets.push (text "let " ++ head ++ such " be" facts)
    else if names.size == 1 then
      let (n, others) := n.absorb names[0]! facts
      lets := lets.push (text "let " ++ head ++ text " be " ++ n.a ++ such "" others)
    else lets := lets.push (text "let " ++ andMath names ++ text " be " ++ n.plur ++ such "" facts)
    i := k
  return (lets, free)

/-- The statement of a theorem. -/
def theoremText (type : Expr) : E (Array Doc) := do
  -- what follows the hypotheses that the file names is a part of the conclusion, but Lean does not keep the difference
  forallTelescope type fun xs b => do
    let start ← intros xs
    let end_ ← prop b
    return start.push (sentence (if start.isEmpty then end_.doc else text "then " ++ end_.doc))

/-- The phrase for `e`, or its name in Lean. -/
def nameFor (e : Expr) : E (Out × Bool) := do
  -- the variables of the pattern are only there inside `lookup`
  match ← lookup e fun en bs rest => do
      let some p := en.main | return none
      if rest.isEmpty then some <$> fill p bs else return none with
  | some o => return (o, true)
  | none =>
    let (args, _) ← splitArgs e
    return (← leanApp (e.getAppFn.constName?.getD `it) args, false)

def tooLong (d : Doc) : Bool := d.length > 700

/-- The equations of a definition by cases or by recursion. -/
def equations (n : Name) : E (Array Doc) := do
  let some eqs ← (try getEqnsFor? n catch _ => pure none) | return #[]
  if eqs.size > 8 then return #[]
  eqs.mapM fun q => do
    let (_, _, t) ← forallMetaTelescope (← inferType (← mkConstWithLevelParams q)) *> pure ((), (), ← inferType (← mkConstWithLevelParams q))
    forallTelescope t fun xs b => do
      let o ← prop b
      let rhs := b.getAppArgs.back!
      -- only the variables of the equation that are not on every one
      let xs ← xs.filterM fun x => return (← roleOf x) == .obj && !(← whnfR (← inferType x)).isSort && rhs.containsFVar x.fvarId!
      if xs.isEmpty || xs.size > 4 then return capital o.doc else return o.doc

/-- Does the definition only make sense in Lean, because it is written with recursors or matches? -/
def hasAux (e : Expr) : Bool := e.getUsedConstants.any fun c => isAux c && !(c matches .str _ "mk")

/-- The fields of a structure, for the values `fields`. -/
def fieldLines (names : Array Name) (fields : Array Expr) : E (Array Doc) := do
  let mut out := #[]
  for (n, v) in names.zip fields do
    if (← isProof v) || (← isClass? (← inferType v)).isSome then continue
    if hasAux v then out := out.push (lean (toString n) ++ text " is defined in Lean"); continue
    -- `f x = …` for a function
    let line ← lambdaTelescope v.eta fun xs b => do
      let l ← applied { doc := lean (toString n) } xs
      let o ← any b
      return l.doc ++ (if o.doc.isMath then math " = " else text " is ") ++ o.doc
    out := out.push line
  return out

/-- The text of a declaration: paragraphs, and lines of a list. -/
structure Text where
  paras : Array Doc
  items : Array Doc := #[]

def fieldsOf (env : Environment) (s : Name) : Array Name := (getStructureInfo? env s).map (·.fieldNames) |>.getD #[]

/-- A definition. -/
def definitionText (n : Name) (type value : Expr) : E Text := do
  let env ← getEnv
  let e ← mkConstWithLevelParams n
  forallTelescope type fun xs b => do
    let start ← intros xs
    let e := mkAppN e xs
    let v := (value.beta xs).consumeMData
    let (o, known) ← nameFor e
    let ty ← whnfR b
    if b.isProp then
      let lhs := if known then o.doc else o.doc ++ text " holds"
      let eqs ← if hasAux v then equations n else pure #[]
      if hasAux v && eqs.isEmpty then return { paras := start.push (text "The meaning of " ++ o.doc ++ text " is defined in Lean.") }
      if hasAux v then return { paras := start.push (o.doc ++ text " is defined by cases:"), items := eqs }
      let r ← prop v
      return { paras := start.push (sentence (text "we say that " ++ lhs ++ text " if " ++ r.doc)) }
    let what : Doc ← if ty.isSort then pure (text "a set") else pure (← noun b).a
    if hasAux v then
      let eqs ← equations n
      if eqs.isEmpty then return { paras := start.push (sentence (text "we define " ++ o.doc ++ text ", " ++ what ++ text ". The definition is in Lean")) }
      return { paras := start.push (text "We define " ++ o.doc ++ text ", " ++ what ++ text ", by:"), items := eqs }
    -- an object with several parts
    let w := v.getAppFn.constName?.bind (env.find? ·)
    if let some (.ctorInfo c) := w then
      if isStructure env c.induct && !ty.isSort then
        let lines ← fieldLines (fieldsOf env c.induct) (v.getAppArgs.extract c.numParams v.getAppNumArgs)
        let head := text "We define " ++ o.doc ++ text ", " ++ what
        if lines.isEmpty || lines.any tooLong then return { paras := start.push (head ++ text ". The definition is in Lean.") }
        return { paras := start.push (head ++ text ", by:"), items := lines }
    let r ← any v
    if tooLong r.doc then return { paras := start.push (sentence (text "we define " ++ o.doc ++ text ", " ++ what ++ text ". The definition is in Lean")) }
    if ty.isSort then return { paras := start.push (sentence (text "we write " ++ (← symbol e).doc ++ text " for " ++ r.doc)) }
    return { paras := start.push (sentence (text "we define " ++ o.doc ++ text ", " ++ what ++ text ", to be " ++ r.doc)) }

/-- A structure, a class or an inductive type. -/
def inductiveText (v : InductiveVal) : E Text := do
  let env ← getEnv
  let e ← mkConstWithLevelParams v.name
  forallTelescope v.type fun xs sort => do
    let ps := xs.extract 0 v.numParams
    let isProp := sort.isProp
    let e' := mkAppN e xs
    if isStructure env v.name then
      let start ← intros ps
      let ctor := mkAppN (← mkConstWithLevelParams v.ctors.head!) ps
      return ← forallTelescope (← inferType ctor) fun fs _ => do
        let mut items := #[]
        for f in fs do
          let t ← inferType f
          let nm := cleanName (← f.fvarId!.getUserName)
          let line : Doc ← match ← roleOf f with
            | .obj => do
              let n ← noun t
              pure (if n.isSet then n.named #[nm] else n.a ++ text " " ++ math nm)
            | _ => pure (← prop t).doc
          items := items.push line
        if isProp || isClass env v.name then
          let o ← prop e'
          return { paras := start.push (text "We say that " ++ o.doc ++ text (if fs.size == 1 then " if:" else " if all of this holds:")), items }
        let n ← noun e'
        return { paras := start.push (capital n.a ++ text " consists of:"), items }
    let start ← intros (if isProp then xs else ps)
    let mut items := #[]
    for c in v.ctors do
      let ct ← instantiateForall (← inferType (← mkConstWithLevelParams c)) ps
      let line : Doc ← if isProp then pure (capital (← prop ct).doc) else forallTelescope ct fun fs _ => do
        let short := lean (c.replacePrefix v.name .anonymous).toString
        if fs.isEmpty then return short
        withLCtx (← apart (← getLCtx)) (← getLocalInstances) do
        let objs ← fs.filterM fun f => return (← roleOf f) != .cond
        return short ++ text ", with " ++ (← quantified "" "" objs)
      items := items.push line
    if isProp then
      return { paras := start.push (text "The statement that " ++ (← prop e').doc ++ text " is defined by these rules, and holds only if they give it:"), items }
    return { paras := start.push (capital (← noun e').a ++ text " is one of these:"), items }

/-- The definitions that formulas have called by their names in Lean so far. -/
def namesOf (s : St) : NameSet := s.names.foldl (fun t n => if n.isOnce then t else t.insert n.name) {}

/-- `x`, with the same names of Lean in all formulas. -/
partial def withNames {α : Type} (x : E α) : E α := do
  let old ← get
  let named := (← read).named
  let a ← x
  let new := namesOf (← get)
  if new.all (named.contains ·) then return a
  set old
  withReader ({ · with named := new.foldl (·.insert ·) named }) (withNames x)

def statement' (ci : ConstantInfo) : E Text := do
  let n := ci.name
  match ci with
  | .inductInfo v => inductiveText v
  | .defnInfo v =>
    if isInstanceCore (← getEnv) n || (← isProp v.type) then return { paras := ← theoremText ci.type }
    definitionText n ci.type v.value
  | _ => return { paras := ← theoremText ci.type }

/-- Put what the names of Lean stand for after the last sentence of `d`: "…, where `finRotate` n is the rotation of `{0, …, n − 1}` by one place." -/
def withWhere (d : Doc) (said : Said) : Doc :=
  let e := said.here
  let d := joinWith (text " ") (text " ") (said.first.push d)
  if e.isEmpty then joinWith (text " ") (text " ") (#[d] ++ said.after) else
  let d := joinWith (text " ") (text " ") (#[d] ++ { said with here := #[] }.after)
  match (d.back? : Option (Kind × String)) with
  | some (.text, s) => if s.endsWith "." then d.pop ++ text ((s.dropEnd 1).toString ++ ", where ") ++ e ++ text "." else d ++ text " Here " ++ e ++ text "."
  | _ => d ++ text " Here " ++ e ++ text "."

/-- What a declaration says. The first sentence with a name of Lean in a formula says what that stands for. The answer also has the names that it explains. -/
def statement (ci : ConstantInfo) : E (Text × NameSet) := do
  let t ← withNames (statement' ci)
  let mut done := {}
  let mut paras := #[]
  for p in t.paras do
    let (e, d) := explain (← get).names done #[p]
    done := d
    paras := paras.push (withWhere p e)
  let (e, d) := explain (← get).names done t.items
  -- the last paragraph ends with a colon if there are items
  if !e.here.isEmpty then paras := paras.pop ++ #[sentence (text "in what follows, " ++ e.here)] ++ e.first ++ { e with here := #[] }.after ++ paras.back?.toArray
  return ({ t with paras }, d)

end Paclib.English
