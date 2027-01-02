import Paclib.Tactic.English.Reason

/-!
# `paclib english`: what is new at a place of a proof, and where its steps belong

A proof in H-form has all its steps first. `homeOf` finds the only case that uses a step, and `fixedIn` the variables of a step that always
stand for the same thing.
-/

namespace Paclib.English

open Lean Meta Elab Paclib.Census

/-! ### What is new at a place -/

/-- The variables and facts that are new in `b`, where `goal` is to be shown. -/
def newDecls (a b : LocalContext) (goal : Option Expr := none) : Array LocalDecl := Id.run do
  let mut out := #[]
  for d in b do
    if d.isImplementationDetail || a.contains d.fvarId then continue
    out := out.push d
  -- names that a proof cannot use, unless there is nothing else
  let named := out.filter fun d => !d.userName.hasMacroScopes
  if named.isEmpty then return out
  -- and the variables that the others or the goal are about
  let mut keep : Std.HashSet FVarId := {}
  if let some g := goal then for f in (collectFVars {} g).fvarIds do keep := keep.insert f
  for d in out.reverse do
    if !d.userName.hasMacroScopes || keep.contains d.fvarId then
      keep := keep.insert d.fvarId
      for f in (collectFVars {} d.type).fvarIds do keep := keep.insert f
  return out.filter (keep.contains ·.fvarId)

/-- The names in a text, and the parts of names with dots. -/
def namesIn (s : String) : Std.HashSet String :=
  (s.splitToList fun c => !(isIdentChar c)).foldl (init := {}) fun t w => if w == "" then t else t.insert w

/-- The names that a tactic gives to what is new. -/
def givenNames (it : Syntax) : P (Std.HashSet String) := do
  let t := Patterns.squeeze (← pat (Patterns.textOf it))
  let w := firstAtom it
  if w == "obtain" || w == "have" || w == "replace" then return namesIn ((t.splitOn ":=").headD "")
  if w == "choose" then return namesIn ((t.splitOn " using ").headD "")
  if ["rintro", "intro", "intros", "by_cases", "by_cases!", "by_contra", "by_contra!", "ext", "funext"].contains w then return namesIn t
  return namesIn ((t.splitOn " with ").drop 1 |>.getLastD "")

/-- The new facts and variables at `b`. A substitution makes everything again. That is only said for the tactics that really change a fact, with
`changed`, and for the names in `newNames`. In a case of an induction, with `isCase`, all variables are new. -/
def fresh (a b : Place) (changed : Bool := false) (newNames : Std.HashSet String := {}) (isCase : Bool := false) : P (Array LocalDecl) := do
  let ds := newDecls a.lctx b.lctx b.goal
  let mut out := #[]
  for d in ds do
    let isObj := (← at? b (do return (← roleOf d.toExpr) == .obj)).getD false
    -- `values` gave it a new name
    let hasNewName := (← get).names.contains d.fvarId
    if isObj && (isCase || hasNewName) then out := out.push d; continue
    if let some d' := a.lctx.findFromUserName? d.userName then
      if isObj && !b.lctx.contains d'.fvarId && newNames.contains (cleanName d.userName) then out := out.push d; continue
      if !changed && !b.lctx.contains d'.fvarId && !newNames.contains (cleanName d.userName) then continue
      let new ← at? b (do return (← any (← instantiateMVars d.type)).doc.render)
      let old ← at? a (do return (← any (← instantiateMVars d'.type)).doc.render)
      if new == old then continue
    out := out.push d
  return out

def goalClause (g : Goal) : P Clause := do
  let o ← at? g.toPlace (do clause (← Core.betaReduce (← instantiateMVars g.type)))
  return o.getD { key := "", whole := lean "the goal", body := { doc := lean "the goal" } }

def sameGoal (a b : Goal) : P Bool := do
  if a.type == b.type then return true
  return (← goalClause a).key == (← goalClause b).key

/-- What the variables of `g0` that are gone in `g` were replaced by: "`l = l₁ ++ l₂`". Lean keeps no record of that, so it is found by comparing
the goals and the facts with the same names. -/
partial def values (g0 g : Goal) : P (Array Doc) := do
  let gone := g0.lctx.foldl (init := #[]) fun ds d => if d.isImplementationDetail || g.lctx.contains d.fvarId then ds else ds.push d
  let names ← gone.filterMapM fun d => do
    let n? ← at? g0.toPlace (do if (← roleOf d.toExpr) == .obj then return some (← any d.toExpr).doc else return none)
    return n?.join.map (d.fvarId, ·)
  if names.isEmpty then return #[]
  let taken (name : Doc) : P (Array LocalDecl) := do
    let new := (← get).names
    return g.lctx.foldl (init := #[]) fun ds d => if !d.isImplementationDetail && math (new.getD d.fvarId (cleanName d.userName)) == name then ds.push d else ds
  let r ← at? g.toPlace do
    let mut olds : Array Expr := #[]
    let mut holes : Array Expr := #[]
    for d in gone do
      let m ← mkFreshExprMVar ((← instantiateMVars d.type).replaceFVars olds holes)
      olds := olds.push d.toExpr
      holes := holes.push m
    let same (a b : Expr) : MetaM Unit := do
      discard <| withReducible (isDefEq ((← instantiateMVars a).replaceFVars olds holes) (← instantiateMVars b))
    same g0.type g.type
    for d in gone do
      if let some d' := g.lctx.findFromUserName? d.userName then
        if ← isProof d'.toExpr then same d.type d'.type
    let mut out := #[]
    for (x, name) in names do
      let some i := olds.idxOf? (.fvar x) | continue
      let v ← instantiateMVars holes[i]!
      if v.hasExprMVar then continue
      out := out.push (name, v.isFVar, (← any v).doc)
    return out
  let r := r.getD #[]
  -- a new variable with the name of an old one that is something else now gets another name: "`n = n' + 1`"
  let mut again := false
  for (name, isVar, _) in r do
    if isVar then continue
    for d in ← taken name do
      if g0.lctx.contains d.fvarId then continue
      let mut n := cleanName d.userName ++ "'"
      while !(← taken (math n)).isEmpty do n := n ++ "'"
      modify fun s => { s with names := s.names.insert d.fvarId n }
      again := true
  if again then return ← values g0 g
  -- not the same variable, made again
  return (r.filter fun (name, isVar, v) => !(isVar && v.render == name.render)).map fun (name, _, v) => name ++ (if v.isMath then math " = " else text " is ") ++ v

/-- What is new at `p`: the variables and facts `ds`, and the values `vs` of old variables. -/
def opened (p : Place) (ds : Array LocalDecl) (vs : Array Doc := #[]) : P Opening := do
  let lets := ds.filter (·.isLet)
  let ds := ds.filter (!·.isLet)
  let r ← at? p do
    let (a, b) ← openings (ds.map (·.toExpr))
    let keys ← ds.filterMapM fun d => do
      if (← roleOf d.toExpr) != .fact || (← skipped d.type) then return none
      return some (← clause d.type).key
    return (a, b, keys)
  let (a, b, keys) := r.getD (#[], #[], #[])
  let mut a := a
  for d in lets do
    if let some v ← at? p (do any d.value) then a := a.push (text "write " ++ math (cleanName d.userName) ++ text " for " ++ v.doc)
  return { lets := a, facts := vs.map ({ doc := ·, prec := 10 }) ++ b, keys }

/-- "Let `x ∈ s`. Suppose that …" -/
def suppose (p : Place) (ds : Array LocalDecl) (vs : Array Doc := #[]) : P Doc := return (← opened p ds vs).doc

/-- "there exists `x ∈ s` such that …", or only the facts. -/
def found (p : Place) (ds : Array LocalDecl) : P (Option (Bool × Doc)) := do
  at? p do
    let xs := ds.map (·.toExpr)
    let objs ← xs.filterM fun x => return (← roleOf x) == .obj
    if objs.isEmpty then
      let fs ← xs.filterMapM fun x => do (← condOrFact (← inferType x)).mapM (numbered (← inferType x))
      return (false, factList fs)
    return (true, (← existing xs).doc)

/-- The facts `ds` were shown, and are not assumptions. -/
def showed (p : Place) (ds : Array LocalDecl) : P Unit := do
  let keys ← at? p (ds.filterMapM fun d => do if (← roleOf d.toExpr) == .fact then return some (← keyOf d.type) else return none)
  modify fun s => { s with shown := s.shown ++ keys.getD #[] }

/-- The names that the reader knows at a place. -/
def withScope {α : Type} (p : Option Place) (x : P α) : P α := do
  let old := (← get).scope
  if let some p := p then
    modify fun s => { s with scope := some p.lctx }
  let a ← x
  modify fun s => { s with scope := old }
  return a

def within (p : Option Place) (rs : Array Ref) : P (Array Ref) := do
  let some p := p | return rs
  return withinPlace (← get).known (p.lctx.contains ·) rs

/-- The reasons that are known at a place, and the parts that need more. -/
def reasons (p : Option Place) (x : P (Array Ref × Array Syntax)) : P (Array Ref × Array Syntax) := do
  let (rs, hs) ← withScope p x
  return (← within p rs, hs)

def why (rs : Array Ref) : P Block := return .why rs (← get).last

/-- The text says something else now. -/
def moveOn : P Unit := modify fun s => { s with last := "" }

def isPattern (it : Syntax) : Bool := !(findNodes (fun s => [`Lean.Parser.Term.havePatDecl, `Lean.Parser.Term.letPatDecl].contains s.getKind) it).isEmpty

/-- Nodes of a kind, without looking inside them for more. -/
partial def topNodes (p : Syntax → Bool) (stx : Syntax) : Array Syntax := if p stx then #[stx] else stx.getArgs.flatMap (topNodes p)

/-! ### Where a step belongs

A proof in H-form has all its steps first. A step that only one case uses is said in that case. -/

def startOf (s : Syntax) : Nat := ((rangeOf s).getD (0, 0)).1

/-- `exact e` -/
def exactNode (e : Syntax) : Syntax := .node .none ``Lean.Parser.Tactic.exact #[.atom (.fromRef e (canonical := true)) "exact", e]

/-- The name of a `have` with one. -/
def haveName (it : Syntax) : Option String := do
  if !(firstAtom it == "have") || isPattern it then none
  let decl := (topNodes (·.getKind == ``Lean.Parser.Term.letDecl) it)[0]?
  let x ← (topNodes (·.isIdent) (← decl))[0]?
  -- `have : p`, where the first name is in `p`
  let isFirst := (rangeOf x).map (·.1) == (rangeOf (← decl)).map (·.1)
  if isFirst then some (cleanName x.getId) else none

/-- The places where `s` names the step `x`. -/
def namedIn (x : String) (s : Syntax) : Array Nat :=
  (topNodes (·.isIdent) s).filterMap fun i =>
    if cleanName i.getId.eraseMacroScopes == x || (cleanName i.getId.eraseMacroScopes).startsWith (x ++ ".") then some (startOf i) else none

/-- The same, with the tactics that find it themselves. -/
def usedIn (x : String) (s : Syntax) : P (Array Nat) := do
  let some (a, b) := rangeOf s | return #[]
  return namedIn x s ++ ((← read).found.filter fun (n, k) => n == x && a ≤ k && k < b).map (·.2)

def bodyOf (it : Syntax) : List Syntax :=
  match (findNodes (·.getKind == ``Lean.Parser.Tactic.tacticSeq) it)[0]? with
  | some sq => (Patterns.itemsOf sq).toList
  | none => []

def isIffGoal (e : Expr) : Bool := e.consumeMData.isAppOfArity ``Iff 2

/-- The two directions `⟨a, b⟩` of a proof of an equivalence. -/
def directions (e : Syntax) : P (Option (Syntax × Syntax)) := do
  let e := noParens e
  if e.getKind != ``Lean.Parser.Term.anonymousCtor then return none
  let #[a, b] := e[1].getSepArgs | return none
  let some (p, t) ← factOf e | return none
  return if isIffGoal (instantiateGoal p.c.mctx t) then some (a, b) else none

/-- The body of `fun x => e`, or `e`. -/
def underFuns (e : Syntax) : Syntax :=
  let e := noParens e
  if e.getKind == ``Lean.Parser.Term.fun && e[1].getKind == ``Lean.Parser.Term.basicFun then noParens e[1][3] else e

/-- The parts of the rest of a proof that a step can move to: the cases, or what comes after a new variable. Each has the place where it starts. -/
partial def arms (rest : List Syntax) : P (Option (Array Syntax × Array (Nat × Array Syntax))) := do
  let rec go (pre : Array Syntax) (its : List Syntax) : P (Option (Array Syntax × Array (Nat × Array Syntax))) := do
    let it :: rest := its | return none
    let w := firstAtom it
    let of (its : List Syntax) : Nat × Array Syntax := ((its.head?.map startOf).getD 0, its.toArray)
    if w == "have" || w == "show" then return ← go (pre.push it) rest
    if w == "exact" then
      if let some (a, b) ← directions it[1] then return some (pre, #[(startOf (underFuns a), #[a]), (startOf (underFuns b), #[b])])
      return none
    let alts := topNodes (fun s => s.getKind == ``Lean.Parser.Tactic.inductionAlt) it
    if !alts.isEmpty then return some (pre ++ rest.toArray, alts.map fun a => of (bodyOf a))
    let bullets := rest.takeWhile Patterns.isBullet
    if !bullets.isEmpty then
      let after := rest.drop bullets.length
      let new := match ← effect it with | some (_, new) => new.size | none => 0
      let as := (bullets.map fun b => of (bodyOf b)).toArray
      if bullets.length < new && !after.isEmpty then return some (pre.push it, as.push (of after))
      return some ((pre.push it) ++ after.toArray, as)
    if ["obtain", "rcases", "choose", "intro", "rintro", "intros"].contains w && !rest.isEmpty then
      if let some (_, #[_]) ← effect it then return some (pre.push it, #[of rest])
    go (pre.push it) rest
  go #[] rest

/-- A step: what is known before it and in its proof, its variables and hypotheses, what it shows about them, and its proof. -/
structure Step where
  before : LocalContext
  place : Place
  binders : Array LocalDecl
  goal : Expr
  proof : List Syntax
  /-- the names of the variables are those of the proof, and the statement may have others -/
  isRenamed : Bool := false

/-- The step `have h (x : α) : p := …`. If it is `have h : ∀ x, p`, and the proof starts with `intro x` or `fun x`, then that is the same. -/
def stepOf? (it : Syntax) : P (Option Step) := do
  let some (g0, _) ← effect it | return none
  let some q := afterAssign? it | return none
  let new (p : Place) : Array LocalDecl :=
    p.lctx.foldl (init := #[]) fun ds d => if d.isImplementationDetail || g0.lctx.contains d.fvarId then ds else ds.push d
  let some (p, t) ← factOf q | return none
  let e := noParens q
  let its := if e.getKind == ``Lean.Parser.Term.byTactic then items e else [exactNode q]
  let ds := new p
  let plain : Step := { before := g0.lctx, place := p, binders := ds, goal := t, proof := its }
  if !ds.isEmpty then return some plain
  if e.getKind == ``Lean.Parser.Term.byTactic then
    if let u :: rest := its then
      if (firstAtom u == "intro" || firstAtom u == "intros") && !rest.isEmpty then
        if let some (_, #[g]) ← effect u then
          return some { plain with place := g.toPlace, binders := new g.toPlace, goal := g.type, proof := rest, isRenamed := true }
  else if e.getKind == ``Lean.Parser.Term.fun && e[1].getKind == ``Lean.Parser.Term.basicFun && e[1][0].getArgs.all (·.isIdent) then
    if let some (p, t) ← factOf e[1][3] then
      return some { plain with place := p, binders := new p, goal := t, proof := [exactNode e[1][3]], isRenamed := true }
  return some plain

/-- What the step whose name is at `k` is applied to there. -/
def argsAt (x : String) (k : Nat) : P (Array Expr) := do
  let mut best := #[]
  for ((a, _), infos) in (← read).pat.terms do
    if a != k then continue
    for (c, ti) in infos do
      let args ← try c.runMetaM ti.lctx (do
          let e := (← instantiateMVars ti.expr).consumeMData
          let .fvar f := e.getAppFn | return #[]
          if cleanName (← f.getUserName) != x then return #[]
          return e.getAppArgs.map (·.consumeMData))
        catch _ => pure #[]
      if args.size > best.size then best := args
  return best

/-- The variables of the step `it` that are the same thing in all its uses in `later`, and what they are. `cur` has what there is where the step is
said, and a use in another step counts if that is the same thing each time too. -/
partial def fixedIn (it : Syntax) (later : List Syntax) (cur : LocalContext) : P (Array (LocalDecl × FVarId)) := do
  let some x := haveName it | return #[]
  let some { binders := ds, .. } ← stepOf? it | return #[]
  if ds.isEmpty then return #[]
  let mut vals : Array (Option FVarId) := #[]
  let mut first := true
  let mut left := later
  for u in later do
    left := left.tail!
    let ks ← usedIn x u
    if ks.isEmpty then continue
    let inner ← if (haveName u).isSome then fixedIn u left cur else pure #[]
    for k in ks do
      let args ← argsAt x k
      let vs := ds.mapIdx fun i _ => match args[i]? with
        | some (.fvar v) => if cur.contains v then some v else (inner.find? (·.1.fvarId == v)).map (·.2)
        | _ => none
      vals := if first then vs else vals.zipWith (fun a b => if a == b then a else none) vs
      first := false
  if first then return #[]
  -- a condition such as `A < u` is about its variables, so it is only the same thing if they are
  let mut out := #[]
  for (d, v) in ds.zip vals do
    let some v := v | continue
    if (collectFVars {} d.type).fvarIds.any fun x => ds.any (·.fvarId == x) && !out.any fun (d', _) => d'.fvarId == x then continue
    out := out.push (d, v)
  return out

/-- The steps at the start of `its` in the order of the text: after a step comes one that uses it, if there is one that needs nothing else that is not
said yet. -/
def inOrder (its : List Syntax) : P (List Syntax) := do
  let isStep (it : Syntax) : Bool := (haveName it).isSome
  let run := (its.takeWhile isStep).toArray
  let names := run.filterMap haveName
  if run.size < 3 || names.toList.eraseDups.length != names.size then return its
  -- an instance can be used without its name
  for it in run do
    if let some x := haveName it then if ← its.anyM fun i => return !(← usedIn x i).isEmpty && startOf i != startOf it then continue
    if let some (g0, new) ← effect it then
      if let some g := new.back? then
        for d in newDecls g0.lctx g.lctx do
          if (← at? g.toPlace (do return (← isClass? d.type).isSome)).getD true then return its
  let uses ← run.mapM fun it => names.mapM fun x => return !(← usedIn x it).isEmpty
  let mut out := #[0]
  while out.size < run.size do
    let left := (Array.range run.size).filter (!out.contains ·)
    let isReady (i : Nat) : Bool := left.all fun j => j == i || !uses[i]![j]!
    let last := out.back!
    let some i := left.find? (fun i => isReady i && uses[i]![last]!) <|> left[0]? | break
    out := out.push i
  return (out.map (run[·]!)).toList ++ its.drop run.size

/-- What is known at the first of `its` that was not moved there. -/
def contextOf (its : List Syntax) : P (Option Place) := do
  for it in its do
    if (haveName it).isSome then continue
    if firstAtom it == "exact" then return ← placeOf it[1]
    return (← effect it).map (·.1.toPlace)
  return none

/-- Does the rest of the proof only apply the step at its end? Then the proof of the step is the end of the proof. -/
def isLastStep (it : Syntax) (rest : List Syntax) : P Bool := do
  let some x := haveName it | return false
  let some e := rest.getLast? | return false
  if firstAtom e != "exact" || e.getKind == ``Lean.Parser.Tactic.«tactic_<;>_» then return false
  if (rest.any Patterns.isBullet) then return false
  let e := noParens e[1]
  let hd := if e.getKind == ``Lean.Parser.Term.app then e[0] else e
  if !hd.isIdent || cleanName hd.getId.eraseMacroScopes != x then return false
  let mut n := 0
  for r in rest do n := n + (← usedIn x r).size
  if n != 1 then return false
  let some { binders := ds, .. } ← stepOf? it | return false
  if ds.isEmpty || e.isIdent then return e.isIdent
  let some p ← placeOf e | return false
  return (← fixedIn it rest p.lctx).size == ds.size && (← argsAt x (startOf hd)).size == ds.size

/-- The place of the only case that uses the step. -/
partial def homeOf (it : Syntax) (rest : List Syntax) : P (Option Nat) := do
  let some x := haveName it | return none
  let some (pre, as) ← arms rest | return none
  let mut home : Option Nat := none
  let mut left := rest
  for u in pre do
    left := left.drop 1
    if (← usedIn x u).isEmpty then continue
    if (haveName u).isNone then return none
    let some k ← (do
      if ← isLastStep u left then return as.back?.map (·.1)
      if let some k ← homeOf u left then return some k
      -- a case inside the proof of another step
      let some q := afterAssign? u | return none
      let its := if (noParens q).getKind == ``Lean.Parser.Term.byTactic then items (noParens q) else []
      let some (_, as) ← arms its | return none
      if as.size < 2 then return none
      homeOf it its) | return none
    if home.any (· != k) then return none
    home := some k
  for (k, its) in as do
    if (← its.anyM fun i => return !(← usedIn x i).isEmpty) then
      if home.any (· != k) then return none
      home := some k
  if as.size == 1 then
    -- after a new variable, it has to be about that
    let some (_, its) := as[0]? | return none
    let some cur ← contextOf its.toList | return none
    let some { before := a, .. } ← stepOf? it | return none
    let later := (rest.filter fun i => (haveName i).isSome) ++ its.toList
    if !(← fixedIn it later cur.lctx).any (fun (_, v) => !a.contains v) then return none
  return home

end Paclib.English
