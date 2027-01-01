import Paclib.Tactic.AU.Same
import Paclib.Tactic.Gen.JoinBatch
import Paclib.Tactic.Gen.RepeatsBatch
import Paclib.Tactic.StepText

/-!
# `paclib factor`: what is needed to turn a repeat into a lemma

Three tools find repeats in a file: `paclib same` (statements that are the same up to renaming), `paclib join` (statements that are cases of one
general lemma) and `#repeats` (steps of one proof that are cases of one lemma). For the one who writes the lemma into the file, all three say the
same thing: a closed statement, a way to prove it, and for each place where it is used what it is applied to. This file turns each of
them into that one form (`proposal`), as text, and `scripts/au/factor.py` does the writing.

A proposal has

* `variants`: the lemma as `BINDERS : STATEMENT`, with the place whose proof fits these binders (`member`), or the proof as a term (`proof`);
* `uses`: the places, each with its arguments twice: as one would write them, and the ones to use after `@`;
* `names`: what the naming tool suggests.

A text is only a suggestion. Whether the file still compiles with it is checked by the script.
-/

namespace Paclib.Factor

open Lean Meta Elab AU

/-- A place where the lemma is used. -/
structure Use where
  decl : Name
  /-- `theorem`; `step`, counted among the steps of this name that are not inside another one; or `inner`, counted among all -/
  kind : String
  step : String := ""
  occ : Nat := 0
  /-- how long its proof is now -/
  size : Nat := 0
  /-- for a theorem, how many of its binders are before the colon -/
  nsig : Nat := 0
  /-- for a step, how many binders of `call` are in scope; the others are of its own statement, `∀ i, …` -/
  arity : Option Nat := none
  /-- `fun Γ => lemma args`: the call, over what is in scope there -/
  call : Expr
  /-- hypotheses that the statement has once and the place twice: the second name and the first -/
  merged : Array (Name × Name) := #[]
deriving Inhabited

/-- How the arguments of a lemma are written. -/
structure Binders where
  text : String
  conclusion : String
  explicit : Array Bool
  levels : Array String
deriving Inhabited

/-! ## Arguments -/

/-- The tactics that are tried for a hypothesis, the plainest first. -/
def closers : List String := ["simp", "decide", "omega", "norm_num", "positivity", "ring", "linarith", "simp_all", "grind"]

/-- A proof `a` of `t` as an argument: a short term as it is, or else a tactic that proves it. -/
def proofText (a t : Expr) : MetaM String := do
  let a := a.headBeta
  if let some s ← ppSrc a (maxLen := 50) (proofsShown := true) then
    -- not the inside of a tactic
    unless ["of_decide", "Eq.refl", "id ", "Eq.mp", "propext", "rfl"].any fun w => (s.splitOn w).length > 1 do return paren s
  let t ← Core.betaReduce (← instantiateMVars t)
  for s in closers do
    if (← Gen.byTactic t s 20000).isSome then return s!"(by {s})"
  if let some s ← ppSrc a (maxLen := 600) (proofsShown := true) then return paren s
  return "(by first | assumption | simp_all | grind)"

/-- A proof as lines of tactics: a step for each `have` in it, and a last `exact`. -/
partial def proofSteps (e : Expr) (fuel : Nat := 60) : MetaM (Option (Array String)) := do
  let e := e.consumeMData
  let step (n : Name) (t v b : Expr) : MetaM (Option (Array String)) := do
    unless ← isProp t do return none
    let some s ← ppSrc t (asType := true) | return none
    let n' := if accessibleName n then n else Name.mkSimple s!"h_{fuel}"
    let p ← proofText v t
    withLocalDeclD n' t fun x => do
      let some rest ← proofSteps (b.instantiate1 x) (fuel - 1) | return none
      let p := if p.startsWith "(" && p.endsWith ")" && !(p.startsWith "(by first") then ((p.drop 1).dropEnd 1).toString else p
      return some (#[s!"have {n'} : {s} := {if (p.splitOn ") (").length > 1 && !p.startsWith "by " then s!"({p})" else p}"] ++ rest)
  if fuel > 0 then
    if let .letE n t v b _ := e then
      if let some r ← step n t v b then return some r
    if e.isAppOfArity ``letFun 4 then
      if let .lam n t b _ := e.appArg!.consumeMData then
        if let some r ← step n t (e.getArg! 2) b then return some r
    if e.isApp && e.getAppNumArgs == 1 then
      if let .lam n t b _ := e.getAppFn.consumeMData then
        if let some r ← step n t e.appArg! b then return some r
  let some s ← ppSrc e (maxLen := 6000) (proofsShown := true) | return none
  return some #["exact " ++ s]

/-- The arguments of a call as text, in the current context. Each one as it is written after `@`, and whether it is an instance. -/
def argTexts (args : Array Expr) : MetaM (Array String) := do
  args.mapM fun a => do
    let t ← inferType a
    if (← isClass? t).isSome then return "_"
    let prop ← isProp t
    if let .fvar f := a then
      let n ← f.getUserName
      if accessibleName n then return n.toString
      return if prop then "(by assumption)" else "_"
    if prop then proofText a t
    else match ← ppSrc a with
      | some s => return paren s
      | none => return "_"

/-- A place as JSON. `names` are given to the binders of a theorem after its colon, which have to be introduced. -/
def Use.toJson (u : Use) (sc : DeclScope) : MetaM Json := do
  lambdaTelescope u.call fun ys b => do
    let mut lctx ← getLCtx
    let mut intro : Array String := #[]
    for y in ys, i in [0:ys.size] do
      if i < (if u.kind == "theorem" then u.nsig else u.arity.getD ys.size) then continue
      let n ← y.fvarId!.getUserName
      let n := if accessibleName n then n else Name.mkSimple s!"x{i}"
      lctx := lctx.setUserName y.fvarId! n
      intro := intro.push n.toString
    let args ← withLCtx' lctx <| withScope sc <| argTexts b.getAppArgs
    return Json.mkObj [("decl", Lean.toJson u.decl.toString), ("kind", Lean.toJson u.kind), ("step", Lean.toJson u.step),
      ("stepOcc", Lean.toJson u.occ), ("size", Lean.toJson u.size), ("intro", Lean.toJson intro), ("args", Lean.toJson args),
      ("ns", Lean.toJson (if sc.1.isAnonymous then "" else sc.1.toString))]

/-! ## The lemma -/

/-- Does the library have `Type*`? -/
def hasTypeStar : MetaM Bool := return (Parser.runParserCategory (← getEnv) `term "Type*").toOption.isSome

/-- The first `n` binders of `type` and what comes after the colon, as text. Names that cannot be written, and names that are there twice, get new
ones. A variable is implicit if a later explicit binder and the conclusion both mention it. -/
def binders (type : Expr) (n : Nat) (sc : DeclScope) : MetaM (Option Binders) := do
  -- levels that no one else has a name for
  let ps := (collectLevelParams {} type).params
  let type := type.instantiateLevelParams ps.toList (ps.toList.mapIdx fun i _ => .param (Name.mkSimple s!"v_{i + 1}"))
  forallBoundedTelescope type (some n) fun xs body => do
    let mut lctx ← getLCtx
    let mut seen : Array String := #[]
    for x in xs, i in [0:xs.size] do
      let old ← x.fvarId!.getUserName
      let hyp ← isProp (← inferType x)
      let base := if accessibleName old then old.toString else if hyp then "h" else s!"x{i}"
      let mut new := base
      let mut k := 1
      while seen.contains new do
        new := s!"{base}_{k}"
        k := k + 1
      seen := seen.push new
      lctx := lctx.setUserName x.fvarId! new.toName
    withLCtx' lctx <| withScope sc do
      let types ← xs.mapM fun x => do instantiateMVars (← inferType x)
      let isInst ← types.mapM fun t => return (← isClass? t).isSome
      let isHyp ← types.mapM isProp
      let mut explicit := (isInst.map (!·))
      for i in (List.range xs.size).reverse do
        if isInst[i]! || isHyp[i]! then continue
        let f := xs[i]!.fvarId!
        let later := (List.range xs.size).any fun j => j > i && explicit[j]! && types[j]!.containsFVar f
        explicit := explicit.set! i !(later && (body.containsFVar f || (List.range xs.size).any fun j => j > i && explicit[j]! && !isHyp[j]! && types[j]!.containsFVar f))
      let mut texts := #[]
      for t in types do
        let some s ← ppSrc t (asType := true) | return none
        texts := texts.push s
      let some c ← ppSrc body (asType := true) (maxLen := 3000) | return none
      -- `Type*` for a level that is written once
      let times (ss : Array String) (l : String) : Nat := ss.foldl (fun k s => k + ((StepText.substId s l "\u0000").splitOn "\u0000").length - 1) 0
      let mut levels := (Array.range ps.size).map fun i => s!"v_{i + 1}"
      if ← hasTypeStar then
        for l in levels do
          if times (texts.push c) l == 1 && texts.contains s!"Type {l}" then texts := texts.map fun s => if s == s!"Type {l}" then "Type*" else s
      let now := texts.push c
      levels := levels.filter fun l => times now l > 0
      let mut out : Array (String × String × Array String) := #[]
      for i in [0:xs.size] do
        let s := texts[i]!
        let b := if isInst[i]! then "[" else if explicit[i]! then "(" else "{"
        let nm := seen[i]!
        match out.back? with
        | some (b', s', ns) =>
          if b == b' && s == s' && b != "[" then out := out.pop.push (b, s, ns.push nm) else out := out.push (b, s, #[nm])
        | none => out := out.push (b, s, #[nm])
      let text := " ".intercalate (out.map fun (b, s, ns) =>
        if b == "[" then s!"[{s}]" else s!"{b}{" ".intercalate ns.toList} : {s}{if b == "(" then ")" else "}"}").toList
      return some { text, conclusion := c, explicit, levels }

/-- One way to write the lemma. -/
structure Variant where
  /-- the statement, with the names of the binders that the proof needs -/
  type : Expr
  arity : Nat
  /-- the place whose proof it takes -/
  member : Option Nat := none
  /-- or the proof itself -/
  value : Option Expr := none
  /-- what stands in the proof of `member` for some of the binders: the text, and the binder -/
  put : Array (String × String) := #[]

def Variant.toJson (v : Variant) (uses : Array Use) (sc : DeclScope) : MetaM (Option Json) := do
  let some b ← binders v.type v.arity sc | return none
  let proof ← match v.value with
    | none => pure none
    | some p => do
      -- the names of the statement's binders
      let p ← forallBoundedTelescope v.type (some v.arity) fun xs _ => mkLambdaFVars xs (p.beta xs)
      withScope sc <| lambdaBoundedTelescope p v.arity fun _ b => proofSteps b
  if v.member.isNone && proof.isNone then return none
  let pre := match v.member with
    | some i => uses[i]!.merged.filterMap fun (a, b) => if accessibleName a && accessibleName b && a != b then some s!"have {a} := {b}" else none
    | none => #[]
  return some (Json.mkObj [("binders", Lean.toJson b.text), ("conclusion", Lean.toJson b.conclusion), ("arity", Lean.toJson v.arity), ("explicit", Lean.toJson b.explicit), ("levels", Lean.toJson b.levels),
    ("member", Lean.toJson v.member), ("proof", Lean.toJson proof), ("pre", Lean.toJson pre),
    ("put", Lean.toJson (v.put.map fun (a, b) => #[a, b]))])

/-- A repeat with everything that is needed to write its lemma. `extra` is for the report. -/
def proposal (nctx : Naming.Ctx) (scopes : Std.HashMap Name DeclScope) (way : String) (type : Expr) (variants : Array Variant) (uses : Array Use)
    (extra : List (String × Json) := []) : MetaM Json := do
  let sc (u : Use) : DeclScope := scopes.getD u.decl (.anonymous, [])
  let first := sc uses[0]!
  let names ← withLCtx {} {} <| nameCands nctx type (uses.map fun u => (sc u).1)
  let vs ← variants.filterMapM fun v => withLCtx {} {} do return (← budgeted (v.toJson uses first)).join
  let us ← uses.mapM fun u => withLCtx {} {} <| u.toJson (sc u)
  let shown ← withLCtx {} {} <| withScope first do return toString (← ppExpr (renameBinders type))
  return Json.mkObj ([("way", Lean.toJson way), ("statement", Lean.toJson shown), ("names", Json.arr names),
    ("name", Lean.toJson (nameFor (← getEnv) type)), ("variants", Json.arr vs), ("uses", Json.arr us)] ++ extra)

/-! ## The three kinds of repeats -/

/-- The statements that are the same up to renaming, with `all` also those that are there once: they may be in another file too. -/
def sameProposals (env : Environment) (fr : FileRun) (nctx : Naming.Ctx) (all : Bool) (emit : Json → IO Unit) : MetaM Unit := do
  let (units, lctx) ← collect env fr.thms { minSub := 1000000000, maxSub := 0 }
  withLCtx lctx {} do
    let mut groups : Std.HashMap String (Array SameMember) := {}
    let mut keys := #[]
    for u in units do
      if let some (.inl (some m)) ← budgeted (sameMember fr.srcs u) then
        unless groups.contains m.key do keys := keys.push m.key
        groups := groups.insert m.key ((groups.getD m.key #[]).push m)
    for k in keys do
      let ms := groups[k]!
      if ms.size < 2 && !all then continue
      let r ← budgeted do
        let mut uses := #[]
        let mut types := #[]
        let mut orders : Array Json := #[]
        for m in ms do
          let dummy := mkConst `_lemma
          let apply (xs : Array Expr) : MetaM Expr := do return mkAppN dummy (← xs.filterM fun x => return !(← x.fvarId!.getDecl).isLet)
          if m.u.kind == "theorem" then
            let (call, type, merged, perm, ex) ← forallTelescope (← instantiateMVars m.u.type) fun xs body => do
              let (order, perm, merged, s) ← canonical xs body
              return (← mkLambdaFVars xs (← apply order), s, merged, perm, ← xs.mapM fun x => return (← x.fvarId!.getBinderInfo).isExplicit)
            uses := uses.push { decl := m.u.decl, kind := "theorem", size := m.u.size, nsig := m.nsig, call, merged : Use }
            types := types.push (type, (perm.foldl max 0) + 1)
            orders := orders.push (Json.mkObj [("perm", Lean.toJson perm), ("explicit", Lean.toJson ex)])
          else
            let call ← mkLambdaFVars m.order (← apply m.order)
            uses := uses.push { decl := m.u.decl, kind := "step", step := m.u.step, occ := m.u.stepOcc, size := m.u.size,
                                call := ← zetaReduce call, merged := m.merged : Use }
            let n ← m.order.foldlM (fun n x => return if (← x.fvarId!.getDecl).isLet then n else n + 1) 0
            types := types.push (← zetaReduce m.stmt, n)
            orders := orders.push Json.null
        -- the shortest proofs first
        let ids := ((Array.range ms.size).filter fun i => ms[i]!.u.kind != "theorem").qsort fun i j => ms[i]!.u.size < ms[j]!.u.size || ms[i]!.u.size == ms[j]!.u.size && i < j
        let vs : Array Variant := (ids.extract 0 3).map fun i => { type := types[i]!.1, arity := types[i]!.2, member := some i }
        let (_, sown) := depsOf env ms[0]!.stmt
        -- does one call of a lemma prove it?
        let call ← ids.anyM fun i => do
          let m := ms[i]!
          Gen.isShallow (← instantiateMVars (← mkLambdaFVars m.order m.u.e))
        proposal nctx fr.scopes "same" types[0]!.1 vs uses [("key", Lean.toJson k), ("order", Json.arr orders), ("call", Lean.toJson call), ("own", Lean.toJson (sown.map toString))]
      if let some j := r then emit j

/-- New names for the hypotheses that a general lemma has more than its original: `hn` for one about the variable `n`. -/
def nameHyps (r : Gen.Result) (arity : Nat) : MetaM (Expr × Array (Name × Name)) := forallBoundedTelescope r.type (some arity) fun xs b => do
  let mut lctx ← getLCtx
  let mut used ← xs.mapM (·.fvarId!.getUserName)
  let mut out := #[]
  let isNew (n : Name) (p : Gen.Kind → Bool) : Bool := r.new.any fun b => b.name == n && p b.kind
  for x in xs do
    let n ← x.fvarId!.getUserName
    unless isNew n (·.isProof) do continue
    let t ← inferType x
    let mut about := none
    for y in xs do
      let m ← y.fvarId!.getUserName
      if about.isNone && isNew m (fun k => !k.isProof && k != .inst) && t.containsFVar y.fvarId! then about := some m
    let base := "h" ++ ((about.map toString).getD "")
    let mut m := base.toName
    let mut k := 1
    while used.contains m do
      m := (s!"{base}_{k}").toName
      k := k + 1
    used := used.push m
    out := out.push (n, m)
    lctx := lctx.setUserName x.fvarId! m
  return (← withLCtx' lctx <| mkForallFVars xs b, out)

/-- What `paclib join` keeps, as proposals. -/
def joinProposal (env : Environment) (fr : FileRun) (nctx : Naming.Ctx) (j : Gen.Joined) (items : Std.HashMap Name Gen.Item') : MetaM (List (String × Json)) := do
  let arity ← lambdaTelescope j.result.link fun _ b => return b.getAppNumArgs
  let mut uses := #[]
  for (f, call) in j.cases do
    let it := items[f.name]!
    let nsig ← if it.step.isEmpty then do
        match ← sameMember fr.srcs { id := 0, decl := it.decl, kind := "theorem", e := it.value, type := it.type, size := 0 } with
        | .inl (some m) => pure m.nsig
        | _ => pure 0
      else pure 0
    uses := uses.push { decl := it.decl, kind := if it.step.isEmpty then "theorem" else "step", step := it.step, occ := it.occ,
                        size := ProofAU.esize it.value, nsig, arity := if it.step.isEmpty then none else some it.arity, call : Use }
  -- the steps that say the same as one of these are cases too
  for (f, call) in j.cases do
    let it := items[f.name]!
    if it.step.isEmpty then continue
    let same := items.toArray.filterMap fun (n, x) => if x.key == it.key && n != f.name && !x.step.isEmpty && !j.cases.any (·.1.name == n) then some x else none
    for x in same.qsort fun a b => toString a.fact.name < toString b.fact.name do
      let call ← forallTelescope x.type fun xs _ => mkLambdaFVars xs (call.beta xs)
      uses := uses.push { decl := x.decl, kind := "step", step := x.step, occ := x.occ, size := ProofAU.esize x.value, arity := some x.arity, call : Use }
  let source := j.cases.findIdx? fun (f, _) => f.name == j.result.source
  let existing := if j.way == "case" then (items[j.result.source]?).filter (·.step.isEmpty) |>.map (toString ·.decl) else none
  let (type, renamed) ← nameHyps j.result arity
  let _ := env
  let scopeOf (n : Name) : DeclScope := fr.scopes.getD n (.anonymous, [])
  -- what the new variables and hypotheses are in the original, as its proof may write it
  let put ← lambdaTelescope j.result.link fun xs _ => j.result.new.filterMapM fun b => do
    if b.kind == .inst then return none
    let sc := scopeOf ((items[j.result.source]?).map (·.decl) |>.getD j.result.source)
    let some s ← withScope sc (ppSrc (b.orig.beta xs) (maxLen := 60) (proofsShown := true)) | return none
    return some (s, toString ((renamed.find? (·.1 == b.name)).map (·.2) |>.getD b.name))
  let member : Array Variant := match source with
    | some i => #[{ type, arity, member := some i, put }]
    | none => #[]
  let vs := member.push { type, arity, value := some j.result.value }
  let ex ← forallBoundedTelescope j.result.type (some arity) fun xs _ => xs.mapM fun x => return (← x.fvarId!.getBinderInfo).isExplicit
  let p ← proposal nctx fr.scopes "near" type vs uses [("existing", Lean.toJson existing), ("existingExplicit", Lean.toJson ex),
    ("new", Lean.toJson (j.result.new.filterMap fun b => if b.kind == .inst then none else some (toString b.name)))]
  return [("proposal", p)]

/-- What `#repeats` finds in the proof of `n`, as proposals. -/
def insideProposals (env : Environment) (fr : FileRun) (nctx : Naming.Ctx) (lines : Array String) (n : Name) : MetaM (Array Json) := do
  let (r, p) ← Repeats.repeatsOf n (Repeats.writtenIn env lines n)
  let mut out := #[]
  -- which of the entries with its name an entry is
  let occ (i : Nat) : Nat := (p.entries.extract 0 i).foldl (fun k e => if e.name == p.entries[i]!.name then k + 1 else k) 0
  for f in r.facts do
    let uses ← f.places.mapM fun q => do
      let e := p.entries[q.entry]!
      let call ← p.within e.scope do
        let b := mkAppN (mkConst `_lemma) q.args
        let xs ← ProofAU.closureFVars #[b] #[]
        -- a `let` is there under its name, so it stays a variable
        mkLambdaFVars xs b (usedLetOnly := false)
      let call := call.replace fun | .letE n t _ b _ => some (.lam n t b .default) | _ => none
      return { decl := n, kind := "inner", step := toString e.name, occ := occ q.entry, size := ProofAU.esize e.value, call : Use }
    let type := f.lem.type
    let arity := f.lem.binders.size
    let i := (f.places.findIdx? (·.entry == f.lem.entry)).getD 0
    let vs : Array Variant := (if f.lem.whole then #[] else #[{ type, arity, member := some i }]).push { type, arity, value := some f.lem.value }
    out := out.push (← proposal nctx fr.scopes "inside" type vs uses
      [("gone", Lean.toJson (f.gone.map fun i => toString p.entries[i]!.name)), ("saves", Lean.toJson f.saves)])
  return out

/-! ## Running it -/

/-- What the file says, to see afterwards that nothing of it has changed: the statement of each theorem and the type and value of everything else,
each with whether it uses `sorry`. -/
def contentJson (env : Environment) : Json :=
  Json.mkObj <| env.constants.map₂.foldl (init := []) fun acc n ci =>
    if n.isInternal || (declRangeExt.find? env n).isNone then acc else
    let keyOf (e : Expr) := stmtKey (e.replace fun | .const c us => if c.isInternal then some (.const `_aux us) else none | _ => none) (binders := true)
    let value := if ci matches .thmInfo _ then "" else (ci.value?.map keyOf).getD ""
    let sorry' := ci.type.hasSorry || ((ci.value? (allowOpaque := true)).any (·.hasSorry))
    (n.toString, toJson #[keyOf ci.type, value, toString sorry']) :: acc

/-- The theorems that the file writes out. One that an attribute makes from another, as `to_additive` does, has no text of its own. -/
def written (fr : FileRun) : Array Name :=
  fr.thms.filter fun n => match fr.srcs[n]? >>= (findKind ·.stx ``Parser.Command.declId) with
    | some d => match d[0].getId, n with
      | .str _ a, .str _ b => a == b
      | _, _ => true
    | none => true

/-- Write the proposals of some kinds (`near`, `same`, `inside`) for a file, one on each line, and a last line with where its declarations are. -/
def run (path : System.FilePath) (module : Name) (ways : List String) (all : Bool) (out : System.FilePath) (opts : Options) (cfg : Gen.JoinConfig) : IO Unit := do
  let opts := auOpts opts
  let fr ← elabFile path module opts
  let fr := { fr with thms := written fr }
  let env := fr.env
  let h ← IO.FS.Handle.mk out .write
  let emit (j : Json) : IO Unit := do h.putStrLn j.compress; h.flush
  let act (way : String) : MetaM Unit := do
    let nctx := Naming.mkCtx env
    match way with
    | "same" => sameProposals env fr nctx all emit
    | "near" =>
      let cfg := { cfg with onKept := fun j items => joinProposal env fr nctx j items }
      Gen.joinItems (← Gen.itemsOf env (fr.thms.map (·, module)) cfg.steps) cfg fun j => do
        if let .ok p := j.getObjVal? "proposal" then
          emit (p.mergeObj (Json.mkObj [("outcome", j.getObjValD "outcome"), ("differ", j.getObjValD "differ"), ("second", j.getObjValD "second")]))
    | "inside" =>
      let lines ← IO.FS.lines path
      let t0 ← IO.monoMsNow
      for n in fr.thms do
        if (← IO.monoMsNow) - t0 > cfg.seconds * 1000 then break
        if let some js ← Gen.bounded 1000000 (insideProposals env fr nctx lines n) then
          for j in js do emit j
    | _ => pure ()
  let ctx : Core.Context := { fileName := path.toString, fileMap := default, maxHeartbeats := 0, maxRecDepth := 20000, options := opts }
  for way in ways do
    let ctx := if way == "same" then { ctx with maxHeartbeats := 400000 * 1000 } else ctx
    discard <| ((act way).run' {} {}).toIO ctx { env }
  emit (Json.mkObj [("decls", declRanges env fr.thms), ("content", contentJson env)])

end Paclib.Factor
