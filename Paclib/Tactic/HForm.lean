import Paclib.Tactic.Collapse
import Paclib.Tactic.StepText

/-!
# E1: the H-formalizer as a metaprogram (prototype)

Instead of editing proof text, read what Lean recorded while it checked the proof: for every
tactic, the goal it worked on (its type and local context) and the goals it left. From that record,
write the proof in H-form:

* every goal whose first tactic closes it in one call is a **leaf**; it stays in the proof term as
  `(by call)`, unless its context holds a hypothesis that only a `have` put there;
* every goal whose first tactic builds a term (`intro`, `constructor`, `refine`, `exact`, `apply`,
  `use`, `ext`, `calc`, `have`, …) is **transparent**: the term Lean built is printed, with the
  goals it left replaced by their own proofs;
* a goal whose first tactic splits it into cases (`rcases`, `obtain`, `cases`, `induction`,
  `by_cases`, …) becomes a **step** `have c : ∀ Δ, T := by intro Δ; split; · arm…`, `Δ` the variables
  and hypotheses its proof needs that are not in scope at the top (Lean's `mkForallFVars`); each arm
  is one `exact` term;
* a goal whose first tactic rewrites it (`rw`, `simp only`, `unfold`, …) is closed by one call
  `simpa only [R] using E` (tested in Lean first), `E` the term of the rewritten goal; otherwise it
  becomes a step with the rewrite and the rest of its proof;
* at the top, `intro`s, `have`s, `obtain`s, `let`s and `set`s stay as they are (the proof of each
  `have` in H-form, recursively), goal rewrites are moved into the final call, and the final line is
  one call, an `exact` term or a case split with one call per arm.

Every new proof is checked in Lean before it is written out.
-/

namespace Paclib.HForm

open Lean Meta Elab Paclib.Census
open Paclib.StepText (isIdChar substId substAll mark resolve usesIn Source stateText? readsAs)

/-- Tactic words whose term binds the new variables (`fun`, `funext`, anonymous constructors). -/
def termBoundWords : List String :=
  ["intro", "intros", "ext", "funext", "by_contra", "by_contra!", "refine", "refine'", "exact", "apply",
   "use", "exists", "constructor", "left", "right", "exfalso", "show", "change", "calc", "existsi",
   "exacts", "trans", "symm", "congr", "gcongr"]

/-- Tactic words that put a hypothesis into the context without a binder in the term. -/
def haveWords : List String :=
  ["have", "haveI", "have'", "let", "letI", "set", "replace", "suffices", "generalize", "choose", "lift"]

def caseWords : List String := splitWords ++ ["rintro", "split_ands"]

def skipNode (src : String) (ti : TacticInfo) : Bool :=
  let k := ti.stx.getKind
  k == nullKind || k == ``Lean.Parser.Tactic.tacticSeq || k == ``Lean.Parser.Tactic.tacticSeq1Indented ||
  k == ``Lean.Parser.Tactic.tacticSeqBracketed || k == ``Lean.Parser.Term.byTactic ||
  k == ``Lean.Parser.Tactic.paren || ti.stx.isAtom || !((toString k).contains '.') ||
  (let a := firstAtom ti.stx
   ["·", ".", "focus", "classical", "case", "case'", "next", "all_goals", "any_goals", "on_goal", "{",
    "open", "set_option"].contains a) ||
  (src.length == 0)

inductive Kind where
  | verb (txt : String) (col : Nat)
  | struct
  /-- a case split: the tactic text up to its arms, then the arms (header for `| c =>` arms) -/
  | cases (head : String) (col : Nat) (arms : Array (Option String × MVarId))
  | other (head : String) (col : Nat) (subs : Array MVarId)
  /-- a goal rewrite merged with the proof of the rewritten goal (`simpa only [R] using E`), as a
  step of its own -/
  | merged (cand : String) (child : MVarId)
  deriving Inhabited

inductive Role where
  | trans
  | inline (txt : String)
  | merge (cand : String) (child : MVarId)
  | step (idx : Nat)
  /-- a rewritten hypothesis `h'` of the goal `g'` left, proved by hoisted step `idx` -/
  | hyp (g' : MVarId) (hs : Array (FVarId × Nat))
  deriving Inhabited

structure Step where
  g : MVarId
  name : String
  delta : Array FVarId
  kind : Kind
  /-- the statement, when it is not the goal's (a rewritten hypothesis) -/
  ty? : Option Expr := none
  /-- a term that gives the statement, so that it is never printed (`Finset.mem_image.mp h`) -/
  term? : Option String := none
  deriving Inhabited

inductive Item where
  | line (txt : String) (col : Nat)
  | step (idx : Nat)
  | have_ (head : String) (mP : MVarId)
  | final (g : MVarId)
  /-- a `have … := t` with a term proof: the `by` blocks inside `t` (byte ranges), each with its goal -/
  | haveTerm (txt : String) (a col : Nat) (bys : Array ((Nat × Nat) × MVarId))
  deriving Inhabited

structure GInfo where
  lctx : LocalContext
  type : Expr
  isProp : Bool
  deriving Inhabited

structure St where
  /-- hypotheses that a step proves, and what the step needs: their uses are uses of the step, and no other step takes them as a hypothesis -/
  proved : Std.HashMap FVarId (Array FVarId) := {}
  roles : Std.HashMap MVarId Role := {}
  steps : Array Step := #[]
  haveBound : Std.HashSet FVarId := {}
  infos : Std.HashMap MVarId GInfo := {}
  /-- goal rewrites moved into the final call, outermost first (`%E` is the term) -/
  wraps : Array String := #[]
  nMerge : Nat := 0
  nInline : Nat := 0
  hypOrder : Array MVarId := #[]
  nHyp : Nat := 0
  fail : Option String := none
  /-- goals proved first and used by a call: `%S{i}%` in a call's text is the term of goal `i` -/
  sideGoals : Array MVarId := #[]
  /-- hypotheses and variables with inaccessible names in a step's context, and whether each is a
  proof: a call passes `(by assumption)` for a proof and `_` for a variable -/
  hidden : Std.HashMap FVarId Bool := {}

structure Env where
  src : String
  ctx : ContextInfo
  first : Std.HashMap MVarId (Nat × Nat × TacticInfo)
  nodes : Array (Nat × Nat × TacticInfo)
  heartbeats : Nat
  /-- every name in a local context of this proof (new step names avoid them) -/
  taken : Std.HashSet String := {}
  /-- the names among them that only one hypothesis has: its step keeps the name when it is hoisted -/
  once : Std.HashSet String := {}
  /-- accessible names for hypotheses whose names a macro hid -/
  renames : Std.HashMap FVarId Name := {}
  /-- keep the user's `refine`/`apply` and prove each goal it leaves in a bullet (the owner's
  rule of 2026-12-19) -/
  applySplit : Bool := false
  /-- the places of the proofs among the terms of the file (`Census.proofsIn`) -/
  proofs : Proofs := {}
  /-- the terms of the file, by their places -/
  terms : Std.HashMap (Nat × Nat) (ContextInfo × TermInfo) := {}
  /-- write the proof as a person would: a step uses the earlier steps instead of taking them as hypotheses, and `by exact e` is `e` -/
  tidy : Bool := false

abbrev M := ReaderT Env (StateRefT St IO)

def inMeta {α : Type} (x : MetaM α) : M α := do
  let e ← read
  e.ctx.runMetaM {} x

def colOf (src : String) (pos : Nat) : Nat :=
  ((FileMap.ofString src).toPosition ⟨pos⟩).column

def info (g : MVarId) : M GInfo := do
  if let some i := (← get).infos.get? g then return i
  let i ← inMeta do
    let d ← g.getDecl
    let t ← instantiateMVars d.type
    let p ← withLCtx d.lctx #[] (try isProp t catch _ => pure false)
    return { lctx := d.lctx, type := t, isProp := p : GInfo }
  let ren := (← read).renames
  let i := { i with lctx := ren.fold (fun l f n => if l.contains f then l.setUserName f n else l) i.lctx }
  modify fun s => { s with infos := s.infos.insert g i }
  return i

def textOf (r : Nat × Nat) : M String := return slice (← read).src r.1 r.2

/-- Goals of the tactic proof inside `g`'s assignment (through delayed assignments and other
metavariables). -/
def goalChildren (g : MVarId) : M (Array MVarId) := do
  let env ← read
  let isGoal (m : MVarId) := env.first.contains m
  inMeta do
    let some v ← getExprMVarAssignment? g | return #[]
    let mut out : Array MVarId := #[]
    let mut seen : Std.HashSet MVarId := {}
    let mut todo : Array Expr := #[v]
    while !todo.isEmpty do
      let e := todo.back!
      todo := todo.pop
      let ms := (e.collectMVars {}).result
      for m in ms do
        if seen.contains m then continue
        seen := seen.insert m
        if isGoal m then out := out.push m; continue
        if let some a ← getExprMVarAssignment? m then todo := todo.push a
        else if let some d ← getDelayedMVarAssignment? m then
          if isGoal d.mvarIdPending then out := out.push d.mvarIdPending
          else if let some a ← getExprMVarAssignment? d.mvarIdPending then todo := todo.push a
    return out

def newGoals (ti : TacticInfo) : List MVarId :=
  let rest := ti.goalsBefore.tail
  ti.goalsAfter.filter (!rest.contains ·)

def freshName : M String := do
  let env ← read
  let mut k := (← get).steps.size + 1
  let used := (← get).steps.map (·.name)
  while env.taken.contains s!"c_{k}" || used.contains s!"c_{k}" do k := k + 1
  return s!"c_{k}"

def fail (msg : String) : M Unit := modify fun s => if s.fail.isNone then { s with fail := some msg } else s

/-- A variable a step cannot name at its call: an inaccessible name, or one shadowed by a later
hypothesis of the same name. -/
def isHiddenIn (lctx : LocalContext) (f : FVarId) : Bool :=
  let n := (lctx.get! f).userName
  n.hasMacroScopes || n.isInaccessibleUserName || (lctx.findFromUserName? n).any (·.fvarId != f)

/-- The variables and hypotheses of `g`'s context that its proof or statement needs and that are
not in `base`, in context order. -/
def deltaOf (g : MVarId) (base : Std.HashSet FVarId) (shadowOK : Bool := false) : M (Array FVarId) := do
  let gi ← info g
  let proved := (← get).proved
  let r ← inMeta do
    let v ← instantiateMVars (mkMVar g)
    let mut used : Std.HashSet FVarId := {}
    for f in (collectFVars {} v).fvarIds do used := used.insert f
    for f in (collectFVars {} gi.type).fvarIds do used := used.insert f
    -- close under the types and values of what is used
    let mut changed := true
    while changed do
      changed := false
      for d in gi.lctx do
        if used.contains d.fvarId then
          let mut fs := (collectFVars {} (← instantiateMVars d.type)).fvarIds
          if let some val := d.value? then fs := fs ++ (collectFVars {} (← instantiateMVars val)).fvarIds
          if let some gs := proved[d.fvarId]? then fs := gs.filter gi.lctx.contains
          for f in fs do
            if !used.contains f then used := used.insert f; changed := true
    let mut out : Array FVarId := #[]
    for d in gi.lctx do
      if d.isImplementationDetail || proved.contains d.fvarId then continue
      if base.contains d.fvarId then continue
      if used.contains d.fvarId then out := out.push d.fvarId
    return out
  -- names must be usable by `intro` and distinct
  let names : Array Name := r.map fun f => (gi.lctx.get! f).userName
  for f in r do
    if isHiddenIn gi.lctx f then
      let p ← inMeta (withLCtx gi.lctx {} (Meta.isProp (gi.lctx.get! f).type))
      modify fun st => { st with hidden := st.hidden.insert f p }
  -- a shadowed hypothesis is fine where the call is made before the shadowing (`shadowOK`): it is
  -- bound as `_` and passed by its name
  let names := (r.filter fun f => !isHiddenIn gi.lctx f).map fun f => (gi.lctx.get! f).userName
  if !shadowOK && names.toList.eraseDups.length != names.size then
    fail s!"repeated name in a hoisted context: {names.toList}"
  return r

/-- Fvars the original proof of `g` (and its statement) uses, closed under types and values. -/
def usedOf (g : MVarId) : M (Std.HashSet FVarId) := do
  let gi ← info g
  inMeta do
    let v ← instantiateMVars (mkMVar g)
    let mut used : Std.HashSet FVarId := {}
    for f in (collectFVars {} v).fvarIds do used := used.insert f
    for f in (collectFVars {} gi.type).fvarIds do used := used.insert f
    let mut changed := true
    while changed do
      changed := false
      for d in gi.lctx do
        if used.contains d.fvarId then
          let mut fs := (collectFVars {} (← instantiateMVars d.type)).fvarIds
          if let some val := d.value? then fs := fs ++ (collectFVars {} (← instantiateMVars val)).fvarIds
          for f in fs do
            if !used.contains f then used := used.insert f; changed := true
    return used

/-- The variables and hypotheses of `lctx` that `seed` needs (closed under types and values), not
in `base`, in context order. -/
def deltaSeed (lctx : LocalContext) (seed : Array FVarId) (base : Std.HashSet FVarId) : M (Array FVarId) := do
  let proved := (← get).proved
  let r ← inMeta do
    let mut used : Std.HashSet FVarId := seed.foldl (fun s f => s.insert f) {}
    let mut changed := true
    while changed do
      changed := false
      for d in lctx do
        if used.contains d.fvarId then
          let mut fs := (collectFVars {} (← instantiateMVars d.type)).fvarIds
          if let some val := d.value? then fs := fs ++ (collectFVars {} (← instantiateMVars val)).fvarIds
          if let some gs := proved[d.fvarId]? then fs := gs.filter lctx.contains
          for f in fs do
            if !used.contains f then used := used.insert f; changed := true
    let mut out : Array FVarId := #[]
    for d in lctx do
      if d.isImplementationDetail || base.contains d.fvarId || proved.contains d.fvarId then continue
      if used.contains d.fvarId then out := out.push d.fvarId
    return out
  let names : Array Name := r.map fun f => (lctx.get! f).userName
  for f in r do
    if isHiddenIn lctx f then
      let p ← inMeta (withLCtx lctx {} (Meta.isProp (lctx.get! f).type))
      modify fun st => { st with hidden := st.hidden.insert f p }
  let names := (r.filter fun f => !isHiddenIn lctx f).map fun f => (lctx.get! f).userName
  if names.toList.eraseDups.length != names.size then
    fail s!"repeated name in a hoisted context: {names.toList}"
  return r

/-- A leaf can stay in the term when every hypothesis its proof uses is in scope there or is bound
by the term itself (not put there by a `have`). -/
def inlineOK (g : MVarId) (S : Std.HashSet FVarId) : M Bool := do
  let hb := (← get).haveBound
  let used ← usedOf g
  return used.toList.all fun f => S.contains f || !hb.contains f

def oneLine (s : String) : String :=
  " ".intercalate ((s.splitOn "\n").map trimS |>.filter (· != ""))

/-- One line, for text whose later lines may be the tactics of a `by` block: lines at the
indentation of the first later line are separate tactics (`; `), deeper ones continue a line. -/
def oneLineTac (s : String) : String :=
  let ls := (s.splitOn "\n").filter (fun l => trimS l != "")
  let ind (l : String) := (l.toList.takeWhile (· == ' ')).length
  match ls with
  | [] => ""
  | l0 :: rest =>
    let base := (rest.head?.map ind).getD 0
    let (out, _) := rest.foldl (fun (acc, prev) l =>
      let sep := if ind l == base && !(trimS prev).endsWith "by" && prev != l0 then "; " else " "
      (acc ++ sep ++ trimS l, l)) (trimS l0, l0)
    out

def leafOneCall (src : String) (ti : TacticInfo) (txt : String) : Bool :=
  !((txt.splitOn "--").length > 1) && (oneCall #[txt] || oneCallStx src #[ti.stx])

/-- The rule list `[…]` of a tactic text, if any. -/
def rulesOf (t : String) : Option String :=
  match (t.splitOn "[") with
  | _ :: rest@(_ :: _) =>
    let s := "[".intercalate rest
    match (s.splitOn "]").reverse with
    | _ :: pre@(_ :: _) => some ("[" ++ "]".intercalate pre.reverse ++ "]")
    | _ => none
  | _ => none

/-- `rcases X with P <;> rcases Y with Q` as one split: `rcases And.intro X Y with ⟨P, Q⟩` (same
goals, in the same order). Other texts are returned as they are. -/
def pairSplit (t : String) : String :=
  match (oneLineS t).splitOn "<;>" with
  | [a, b] =>
    let part (x : String) : Option (String × String) :=
      let x := trimS x
      let w := (x.splitOn " ").head!
      if !(w == "rcases" || w == "obtain") then none else
      match (String.ofList (x.toList.drop w.length)).splitOn " with " with
      | [e, pat] => some (trimS e, trimS pat)
      | _ => none
    match part a, part b with
    | some (e1, p1), some (e2, p2) => s!"rcases And.intro ({e1}) ({e2}) with ⟨{p1}, {p2}⟩"
    | _, _ => t
  | _ => t
where oneLineS (s : String) : String := " ".intercalate ((s.splitOn "\n").map trimS |>.filter (· != ""))

/-- One-call closes of a goal from the term `%E` of the goal a rewriting tactic `t` left. -/
def mergeCands (t : String) : List String :=
  let t := oneLine t
  let w := firstWord t
  let r := (rulesOf t).getD ""
  let onlyR := if r == "" then [] else [s!"simpa only {r} using %E"]
  if (t.splitOn " at ").length > 1 then [] else
  if w == "rw" || w == "rwa" || w == "rewrite" || w == "simp_rw" || w == "nth_rw" || w == "nth_rewrite" then
    onlyR ++ (if r == "" then [] else [s!"simpa {r} using %E", s!"exact cast (by rw {r}) %E"])
  else if w == "simp" || w == "dsimp" || w == "norm_num" || w == "simp_all" then
    if (t.splitOn "only").length > 1 then onlyR ++ [s!"simpa {r} using %E"]
    else [s!"simpa {r} using %E", "simpa using %E"]
  else if w == "unfold" || w == "delta" || w == "show" || w == "change" then
    let names := ((oneLine t).splitOn " ").drop 1
    ["exact %E"] ++ (if names.isEmpty then [] else [s!"simpa only [{", ".intercalate names}] using %E"])
  else if w == "push_cast" || w == "norm_cast" then [s!"{oneLine t} at ⊢; exact %E", "exact_mod_cast %E"].drop 1
  else ["simpa using %E"]

/-- Try the candidates in Lean: the goal `g`, with a hypothesis of the rewritten goal's type. -/
def tryMerge (g g' : MVarId) (t : String) : M (Option String) := do
  let gi ← info g
  let gi' ← info g'
  let env ← read
  let hE : FVarId := { name := `_hf_hE }
  let lctx := gi.lctx.mkLocalDecl hE `hfE gi'.type
  for c in mergeCands t do
    let (ok, _) ← closes env.ctx lctx gi.type ("(" ++ c.replace "%E" "hfE" ++ ")") env.heartbeats
    if ok then return some c
  return none

def sameFVars (a b : LocalContext) : Bool :=
  a.foldl (fun acc d => acc && (d.isImplementationDetail || b.contains d.fvarId)) true &&
  b.foldl (fun acc d => acc && (d.isImplementationDetail || a.contains d.fvarId)) true

/-- The goal at the start of a syntax range (the first tactic inside it). -/
def goalIn (r : Nat × Nat) : M (Option MVarId) := do
  let env ← read
  let mut best : Option (Nat × Nat × TacticInfo) := none
  for (a, b, ti) in env.nodes do
    if a < r.1 || b > r.2 then continue
    if skipNode env.src ti then continue
    match best with
    | some (a', b', _) => if a < a' || (a == a' && b > b') then best := some (a, b, ti)
    | none => best := some (a, b, ti)
  return best >>= fun (_, _, ti) => ti.goalsBefore.head?

/-- Closure of `seed` under the types and values of `lctx`. -/
def closureOf (lctx : LocalContext) (seed : Array FVarId) : M (Std.HashSet FVarId) := inMeta do
  let mut used : Std.HashSet FVarId := seed.foldl (fun s f => s.insert f) {}
  let mut changed := true
  while changed do
    changed := false
    for d in lctx do
      if used.contains d.fvarId then
        let mut fs := (collectFVars {} (← instantiateMVars d.type)).fvarIds
        if let some val := d.value? then fs := fs ++ (collectFVars {} (← instantiateMVars val)).fvarIds
        for f in fs do
          if !used.contains f then used := used.insert f; changed := true
  return used

/-- A tactic (`t at h`, `injection h with h1 h2`, `specialize`, …) left one goal whose context has new
hypotheses (and maybe lost old ones). Each new hypothesis gets a one-call proof from the context
before the tactic, as a hoisted step: `have c : ∀ Δ, T := by intro Δ; call`. -/
def hypStep (g g' : MVarId) (t : String) (B : Std.HashSet FVarId) : M (Option (Array (FVarId × Nat))) := do
  let env ← read
  let gi ← info g
  let gi' ← info g'
  let gone := gi.lctx.foldl (fun acc d => if d.isImplementationDetail || gi'.lctx.contains d.fvarId then acc else acc.push d) #[]
  let new := gi'.lctx.foldl (fun acc d => if d.isImplementationDetail || gi.lctx.contains d.fvarId then acc else acc.push d) #[]
  if new.isEmpty || new.size > 4 then return none
  -- the goal must be left as it was (`simp … at h ⊢` also rewrites the goal)
  if gi.type != gi'.type then return none
  let newIds := new.map (·.fvarId)
  let tAt := (t.splitOn " at ").head!
  let mut found : Array (LocalDecl × Expr × String × Array FVarId) := #[]
  for d' in new do
    if d'.userName.hasMacroScopes || d'.userName.isInaccessibleUserName then return none
    let ty ← inMeta (instantiateMVars d'.type)
    let isP ← inMeta (withLCtx gi'.lctx #[] (try isProp ty catch _ => pure false))
    if !isP then return none
    if (collectFVars {} ty).fvarIds.any (newIds.contains ·) then return none
    let same := gone.find? (·.userName == d'.userName)
    let mut cands : List String :=
      (match same with
       | some d => (mergeCands tAt).map (·.replace "%E" d.userName.toString)
       | none => []) ++
      (gone.toList.map fun d => s!"simpa using {d.userName}") ++ ["grind", "simp_all", "omega"]
    -- try in the context the statement and the lost hypotheses need, so that the hoisted step
    -- abstracts over exactly that
    let seed := (collectFVars {} ty).fvarIds ++ gone.map (·.fvarId)
    let keep := (← closureOf gi.lctx seed)
    let lctx := gi.lctx.foldl (fun l d => if keep.contains d.fvarId || B.contains d.fvarId then l else l.erase d.fvarId) gi.lctx
    let mut hit : Option String := none
    -- a statement that does not print, or prints proofs: give it by a term instead
    let shown ← ppPaste env.ctx lctx ty (strict := true)
    let awkward := shown.isNone || shown.any (fun t => (t.splitOn "by ").length > 1)
    if awkward then
      if let (some old, some rs) := (same, rulesOf tAt) then
        let inner := String.ofList ((rs.toList.drop 1).take (rs.length - 2))
        let rules := (inner.splitOn ",").map trimS |>.filter (· != "")
        for r in rules.reverse do
          if r.startsWith "←" then continue
          for tm in [s!"({r}).mp {old.userName}", s!"({r}).1 {old.userName}"] do
            if hit.isNone then
              let (ok, _) ← closes env.ctx lctx ty ("(exact " ++ tm ++ ")") env.heartbeats
              if ok then hit := some ("term:" ++ tm)
    if hit.isNone then
      for c in cands do
        let (ok, _) ← closes env.ctx lctx ty ("(" ++ c ++ ")") env.heartbeats
        if ok then hit := some c; break
    let some c := hit | return none
    found := found.push (d', ty, c, seed)
  let mut out : Array (FVarId × Nat) := #[]
  for (d', ty, c, seed) in found do
    let delta ← deltaSeed gi.lctx seed B
    let k := (← get).steps.size
    let name ← freshName
    let term? := if c.startsWith "term:" then some (String.ofList (c.toList.drop 5)) else none
    if term?.isSome && delta.any (fun f => (gi.lctx.find? f).any (·.isLet)) then return none
    modify fun s => { s with steps := s.steps.push { g, name, delta, kind := .verb c 0, ty? := some ty, term? } }
    out := out.push (d'.fvarId, k)
  return some out

/-- Does `t` close goal `g`, with the goals `sides` given as hypotheses (`%S{i}%` in `t`, `i` counted
from `base`) and, if `main?`, the goal `main` as `hfE` (`%E` in `t`)? -/
def closesWith (g : MVarId) (sides : Array MVarId) (base : Nat) (main? : Option MVarId) (t : String) :
    M Bool := do
  let gi ← info g
  let env ← read
  let mut lctx := gi.lctx
  let mut t := t
  for j in [0:sides.size] do
    let sj ← info sides[j]!
    let f : FVarId := { name := Name.mkSimple s!"_hf_s{j}" }
    lctx := lctx.mkLocalDecl f (Name.mkSimple s!"hfS{j}") sj.type
    t := t.replace s!"%S{base + j}%" s!"hfS{j}"
  if let some m := main? then
    let mi ← info m
    lctx := lctx.mkLocalDecl { name := `_hf_hE } `hfE mi.type
    t := t.replace "%E" "hfE"
  let (ok, _) ← closes env.ctx lctx gi.type ("(" ++ t ++ ")") env.heartbeats
  return ok

/-- The rules of a rewrite, one by one (`[a, ← b]` gives `a`, `← b`). -/
def ruleList (t : String) : List String :=
  match rulesOf t with
  | none => []
  | some rs =>
    let inner := String.ofList ((rs.toList.drop 1).take (rs.length - 2))
    (inner.splitOn ",").map trimS |>.filter (· != "")

/-- The `_` holes of a term text, filled in order from `fill` (unchanged where `fill` runs out). -/
def fillHoles (t : String) (fill : List String) : String × Nat := Id.run do
  let cs := t.toList.toArray
  let mut out := ""
  let mut k := 0
  for i in [0:cs.size] do
    let c := cs[i]!
    let prev := if i == 0 then ' ' else cs[i-1]!
    let next := if i + 1 < cs.size then cs[i+1]! else ' '
    if c == '_' && [' ', '(', '⟨'].contains prev && [' ', ')', ',', '⟩'].contains next then
      match fill[k]? with
      | some f => out := out ++ f
      | none => out := out.push c
      k := k + 1
    else out := out.push c
  return (out, k)

/-- How many side goals each rule of a rewrite leaves: its explicit arguments that are proofs. -/
def sideCounts (g : MVarId) (rules : List String) : M (Option (List Nat)) := do
  let gi ← info g
  let env := (← read).ctx.env
  inMeta <| do
   let insts ← localInstancesOf gi.lctx
   withLCtx gi.lctx insts do
    let mut out : List Nat := []
    for r in rules do
      let r := trimS (if r.startsWith "←" then String.ofList (r.toList.drop 1) else r)
      let .ok stx := Parser.runParserCategory env `term r | return none
      let some ty ← (try
          some <$> (do
            let e ← Term.elabTerm stx none
            Term.synthesizeSyntheticMVars (postpone := .yes)
            inferType (← instantiateMVars e)).run'
        catch ex => do
          if (← IO.getEnv "PACLIB_HF_DEBUG").isSome then IO.eprintln s!"[sideCounts] {r}: {← ex.toMessageData.toString}"
          pure none) | return none
      let n ← forallTelescopeReducing ty fun xs _ => do
        let mut n := 0
        for x in xs do
          let d ← x.fvarId!.getDecl
          if d.binderInfo == .default && (← isProp d.type) then n := n + 1
        return n
      out := out ++ [n]
    if (← IO.getEnv "PACLIB_HF_DEBUG").isSome then IO.eprintln s!"[sideCounts] {out}"
    return some out

/-- Definitions of this file named in `e` (to unfold in a `simp` that replaces `convert`). -/
def localDefs (e : Expr) : M (List String) := do
  let env := (← read).ctx.env
  let mut out : List String := []
  for c in e.getUsedConstants do
    if (env.getModuleIdxFor? c).isSome then continue
    if let some (.defnInfo _) := env.find? c then
      if !c.isInternal && !(out.contains (toString c)) then out := out ++ [toString c]
  return out

mutual

partial def mkStep (g : MVarId) (kind : Kind) (B : Std.HashSet FVarId) : M Unit := do
  let delta ← deltaOf g B
  let S := delta.foldl (fun s f => s.insert f) B
  let gi ← info g
  match kind with
  | .verb .. => pure ()
  | .struct => for c in ← goalChildren g do walk c S B
  | .cases _ _ arms =>
    for (_, a) in arms do
      let ai ← info a
      let S' := ai.lctx.foldl (fun s d => if gi.lctx.contains d.fvarId then s else s.insert d.fvarId) S
      walk a S' B
  | .merged _ ch => walk ch S B
  | .other _ _ subs =>
    for a in subs do
      let ai ← info a
      let S' := ai.lctx.foldl (fun s d => if gi.lctx.contains d.fvarId then s else s.insert d.fvarId) S
      walk a S' B
  let k := (← get).steps.size
  let name ← freshName
  modify fun s => { s with steps := s.steps.push { g, name, delta, kind },
                           roles := s.roles.insert g (.step k) }

/-- Decide how goal `g` is proved in the new proof. `S`: what is in scope where its term is printed;
`B`: what is in scope at the top (where hoisted steps go). -/
partial def walk (g : MVarId) (S B : Std.HashSet FVarId) (root := false) : M Unit := do
  if (← get).roles.contains g then return
  modify fun s => { s with roles := s.roles.insert g .trans }
  let env ← read
  let gi ← info g
  let some (a, b, n) := env.first.get? g
    | for c in ← goalChildren g do walk c S B
      return
  if !gi.isProp then
    for c in ← goalChildren g do walk c S B
    return
  let txt := slice env.src a b
  let w := firstWord txt
  let col := colOf env.src a
  let ng := newGoals n
  if (← IO.getEnv "PACLIB_HF_DEBUG").isSome then IO.eprintln s!"[walk] {w} goals {ng.length} root {root}"
  let alts0 := findNodes (fun s => s.getKind == ``Lean.Parser.Tactic.inductionAlt) n.stx
  let altRs := alts0.filterMap rangeOf
  let alts := alts0.filter fun x => match rangeOf x with
    | some r => !(altRs.any fun r' => r' != r && r'.1 ≤ r.1 && r.2 ≤ r'.2)
    | none => false
  if caseWords.contains w && !alts.isEmpty then
    -- `| c x => …` arms: the header of each arm and the goal its body starts on
    let some a0 := rangeOf alts[0]! | fail "arm without position"; return
    let head := trimS (slice env.src a a0.1)
    let mut arms : Array (Option String × MVarId) := #[]
    for alt in alts do
      let some ar := rangeOf alt | continue
      let rhs := alt.getArgs.back!
      let some rr := rangeOf rhs | continue
      let some ag ← goalIn rr | fail "arm without a goal"; return
      -- the header names the arm's new variables by their (accessible) names
      let ai ← info ag
      let fresh := ai.lctx.foldl (fun acc d => if d.isImplementationDetail || gi.lctx.contains d.fvarId then acc
        else acc.push d.userName.toString) #[]
      let hdr0 := trimS (slice env.src ar.1 rr.1)
      let hdr0 := (hdr0.splitOn "=>").head!
      let ctor := ((trimS (String.ofList (hdr0.toList.drop 1))).splitOn " ").head!
      let given := ((trimS (String.ofList (hdr0.toList.drop 1))).splitOn " ").filter (· != "") |>.drop 1
      let hdr := "| " ++ " ".intercalate (ctor :: (fresh.toList.take given.length)) ++ " =>"
      arms := arms.push (some hdr, ag)
    mkStep g (.cases head col arms) B
  else if ng.isEmpty then
    if leafOneCall env.src n txt && (root || (← inlineOK g S)) then
      modify fun s => { s with roles := s.roles.insert g (.inline txt), nInline := s.nInline + 1 }
    else if termWords.contains w then
      for c in ← goalChildren g do walk c S B
    else mkStep g (.verb txt col) B
  else if caseWords.contains w && !(w == "rintro" && !(txt.contains '⟨' || txt.contains '|')) then
    mkStep g (.cases txt col (ng.toArray.map (none, ·))) B
  else if env.applySplit && goalWords.contains w && !((txt.splitOn "<;>").length > 1) then
    mkStep g (.cases txt col (ng.toArray.map (none, ·))) B
  else if termBoundWords.contains w || haveWords.contains w || w == "rintro" then
    if haveWords.contains w then
      for c in ng do
        let ci ← info c
        let fresh := ci.lctx.foldl (fun acc d => if gi.lctx.contains d.fvarId then acc else acc.push d.fvarId) #[]
        modify fun s => { s with haveBound := fresh.foldl (fun h f => h.insert f) s.haveBound }
    for c in ← goalChildren g do walk c S B
  else
    -- side goals of a rewrite are proved first and passed to the rule (the owner's rule 3): the
    -- rewrite is then folded into one call like any other
    if ["rw", "rewrite", "rwa", "nth_rw", "nth_rewrite"].contains w &&
        ((txt.splitOn " at ").length == 1 || w == "rwa") && !ng.isEmpty then
      if ← sideRewrite g ng txt w col S B root then return
    -- `convert e`: one `simp`/`simpa` with this file's definitions unfolded, else its goals first
    if w == "convert" || w == "convert!" then
      if ← convertCall g ng txt w col S B root then return
    -- a rewrite of the goal: one call from the rewritten goal's term, else a step
    if let [g'] := ng then
      let gi' ← info g'
      if sameFVars gi.lctx gi'.lctx && (root || (← inlineOK g S)) then
        if let some c ← tryMerge g g' txt then
          modify fun s => { s with roles := s.roles.insert g (.merge c g'), nMerge := s.nMerge + 1 }
          walk g' S B
          return
      -- not printable in place: still one call, as a step of its own
      if sameFVars gi.lctx gi'.lctx && !(root || (← inlineOK g S)) then
        if let some c ← tryMerge g g' txt then
          modify fun s => { s with nMerge := s.nMerge + 1 }
          mkStep g (.merged c g') B
          return
      -- a rewrite of one hypothesis: the new hypothesis is a hoisted step of its own
      if let some hs ← hypStep g g' txt B then
        modify fun s => { s with roles := s.roles.insert g (.hyp g' hs), hypOrder := s.hypOrder.push g,
                                 nHyp := s.nHyp + 1, haveBound := hs.foldl (fun h (f, _) => h.insert f) s.haveBound }
        walk g' S B
        return
    mkStep g (.other txt col ng.toArray) B

/-- `rw [R]` that left side goals: `rw [R %S0%]`, with the side goals walked as goals of their own. -/
partial def sideRewrite (g : MVarId) (ng : List MVarId) (txt w : String) (col : Nat)
    (S B : Std.HashSet FVarId) (root : Bool) : M Bool := do
  let gi ← info g
  let rules := ruleList txt
  if rules.isEmpty then return false
  let some rs := rulesOf txt | return false
  let base := (← get).sideGoals.size
  -- the main goal closed by `rfl` (all goals are side goals), or kept as the first goal
  for (main?, sides) in [(none, ng.toArray), (ng.head?, (ng.drop 1).toArray)] do
    if sides.isEmpty then continue
    -- `rwa … at h`: the goal is closed by the rewritten `h`, so every goal left is a side goal
    if main?.isSome && (txt.splitOn " at ").length > 1 then continue
    if let some m := main? then
      if !sameFVars gi.lctx (← info m).lctx then continue
    let args := " ".intercalate ((List.range sides.size).map fun j => s!"%S{base + j}%")
    -- the side goals given to the rules in order, by how many each rule needs; else all to one rule
    let mut variants : List (List String) := []
    if let some cs ← sideCounts g rules then
      -- `_` holes in a rule are side goals too, before its missing arguments
      let holes := rules.map fun r => (fillHoles r []).2
      for withHoles in [true, false] do
        let tot := (cs.zip holes).foldl (fun a (c, h) => a + c + (if withHoles then h else 0)) 0
        if tot != sides.size then continue
        -- `rw [a, b]` is `rw [a]; rw [b]` on the main goal: `b`'s side goals come before `a`'s
        for rev in [true, false] do
          let mut k := 0
          let mut rs' : List String := []
          let triples := ((rules.zip cs).zip holes)
          for ((r, c), h) in (if rev then triples.reverse else triples) do
            let h := if withHoles then h else 0
            let mk (j : Nat) := s!"%S{base + k + j}%"
            let r := if h == 0 then r else (fillHoles r ((List.range h).map mk)).1
            let a := " ".intercalate ((List.range c).map fun j => mk (h + j))
            rs' := rs' ++ [if c == 0 then r else r ++ " " ++ a]
            k := k + h + c
          variants := variants ++ [if rev then rs'.reverse else rs']
    for i in [0:rules.length] do
      variants := variants ++ [rules.set i (rules[i]! ++ " " ++ args)]
    for rules' in variants do
      let t' := w ++ " [" ++ ", ".intercalate rules' ++ "]" ++
        String.ofList ((txt.splitOn rs).getLast!.toList)
      let found ← match main? with
        | none => do
          if ← closesWith g sides base none t' then pure (some t') else pure none
        | some m => do
          let mut hit := none
          for c in mergeCands t' do
            if hit.isNone then
              if ← closesWith g sides base (some m) c then hit := some c
          pure hit
      let some c := found | continue
      modify fun s => { s with sideGoals := s.sideGoals ++ sides }
      for sg in sides do walk sg S B
      match main? with
      | none =>
        if root || (← inlineOK g S) then
          modify fun s => { s with roles := s.roles.insert g (.inline c), nInline := s.nInline + 1 }
        else mkStep g (.verb c col) B
      | some m =>
        modify fun s => { s with nMerge := s.nMerge + 1 }
        if root || (← inlineOK g S) then
          modify fun s => { s with roles := s.roles.insert g (.merge c m) }
          walk m S B
        else mkStep g (.merged c m) B
      return true
  return false

/-- `convert e` (then calls on its goals): one `simp`/`simpa`, else `simpa [%S0%, …] using e` with
the goals it left walked as goals of their own. -/
partial def convertCall (g : MVarId) (ng : List MVarId) (txt w : String) (col : Nat)
    (S B : Std.HashSet FVarId) (root : Bool) : M Bool := do
  let gi ← info g
  let body := trimS (String.ofList ((trimS (oneLine txt)).toList.drop w.length))
  let body := trimS (if body.startsWith "←" then String.ofList (body.toList.drop 1) else body)
  let e := trimS ((body.splitOn " using ").head!)
  let e := trimS ((e.splitOn " with ").head!)
  -- holes (`?_`, not a name such as `find?_isSome`)
  let holes := [" ?", "(?", "⟨?", ",?"].any fun h => (e.splitOn h).length > 1
  if holes || e.startsWith "?" || e.isEmpty then return false
  let defs ← localDefs gi.type
  let ds := ", ".intercalate defs
  let base := (← get).sideGoals.size
  -- fewest definitions first: none, one, all
  let mut cands : List String := [s!"simpa using {e}"]
  for d in defs do cands := cands ++ [s!"simpa [{d}] using {e}", s!"simp [{d}]"]
  if defs.length > 1 then cands := cands ++ [s!"simpa [{ds}] using {e}", s!"simp [{ds}]"]
  for c in cands do
    if ← closesWith g #[] base none c then
      if root || (← inlineOK g S) then
        modify fun s => { s with roles := s.roles.insert g (.inline c), nInline := s.nInline + 1 }
      else mkStep g (.verb c col) B
      return true
  -- the goals `convert` left, proved first
  let sides := ng.toArray
  if sides.isEmpty then return false
  let hs := ", ".intercalate ((List.range sides.size).map fun j => s!"%S{base + j}%")
  let pre := if defs.isEmpty then "" else ds ++ ", "
  for c in [s!"simpa [{pre}{hs}] using {e}", s!"simpa [{hs}] using {e}"] do
    if ← closesWith g sides base none c then
      modify fun s => { s with sideGoals := s.sideGoals ++ sides }
      for sg in sides do walk sg S B
      if root || (← inlineOK g S) then
        modify fun s => { s with roles := s.roles.insert g (.inline c), nInline := s.nInline + 1 }
      else mkStep g (.verb c col) B
      return true
  return false

end

/-! ## Printing -/

structure Out where
  lines : Array String
  ok : Bool

/-- Re-indent a verbatim text: its first line at `ind`, the others keep their offset from `col`. -/
def reindent (txt : String) (col ind : Nat) : Array String :=
  let ls := txt.splitOn "\n"
  let pad (n : Nat) := String.ofList (List.replicate n ' ')
  (ls.toArray.mapIdx fun i l =>
    if i == 0 then pad ind ++ trimS l
    else
      let lead := (l.toList.takeWhile (· == ' ')).length
      pad (ind + (lead - col)) ++ trimS l).filter (fun l => trimS l != "")

def zetaClean (e : Expr) : MetaM Expr :=
  Meta.transform e (post := fun e => do
    match e with
    | .letE _ _ v b _ => return .visit (b.instantiate1 v)
    | .mdata _ b => return .visit b
    | _ =>
      if e.isAppOfArity ``letFun 4 then return .visit (e.appArg!.beta #[e.appFn!.appArg!])
      if e.isAppOfArity ``id 2 then return .visit e.appArg!
      return .continue)


/-- Run tactic `t` on a new goal `P` in the current context; true iff it closes it. State is
restored either way. -/
def tryTacM (P : Expr) (t : String) : MetaM Bool := do
  let .ok stx := Parser.runParserCategory (← getEnv) `tactic t | return false
  let s ← saveState
  try
    let r ← withTheReader Core.Context (fun c => { c with maxHeartbeats := 50000 * 1000 }) do
      Core.withCurrHeartbeats do
        Core.resetMessageLog
        let g ← mkFreshExprMVar P
        let rest ← Term.TermElabM.run' (Term.withoutErrToSorry (Tactic.run g.mvarId! (Tactic.evalTactic stx)))
        let v ← instantiateMVars g
        return rest.isEmpty && !v.hasSorry && !v.hasExprMVar && !(← Core.getMessageLog).hasErrors
    s.restore
    return r
  catch _ =>
    s.restore
    return false

def isAuxName (n : Name) : Bool :=
  n.components.any fun c => let t := c.toString; t.startsWith "_proof_" || t.startsWith "_simp_" ||
    t.startsWith "_auxLemma" || t.startsWith "_private"

/-- Proofs that use the auxiliary lemmas Lean makes while elaborating (`thm._proof_4 …`, simp's
`_simp_1`) cannot be printed back; replace each by a placeholder for a one-call `(by t)` that Lean
accepts at that place. -/
def replaceAux (e : Expr) (mkPh : Expr → String → MetaM Expr) : MetaM (Option Expr) := do
  let failed ← IO.mkRef false
  let e' ← Meta.transform e (post := fun x => do
    let some n := x.getAppFn.constName? | return .continue
    if !isAuxName n then return .continue
    let P ← try inferType x catch _ => failed.set true; return .continue
    -- the bare constant (or a partial application) is visited before the whole application
    if (← whnfR P).isForall then return .continue
    if !(← (try isProp P catch _ => pure false)) then failed.set true; return .continue
    for t in ["omega", "simp", "grind", "simp_all", "decide", "positivity"] do
      if ← tryTacM P t then return .done (← mkPh P t)
    if (← IO.getEnv "PACLIB_HF_DEBUG").isSome then
      IO.eprintln s!"[aux] {n} : {← ppExpr P}\n  in {(← getLCtx).foldl (fun acc d => acc ++ " " ++ d.userName.toString) ""}"
    failed.set true
    return .continue)
  if ← failed.get then return none
  return some e'

/-- Pretty-print `e` on one line, proofs shown. -/
def ppLine (e : Expr) (binderTypes : Bool) : MetaM String := do
  withOptions (fun o => (o.setBool `pp.proofs true).setBool `pp.funBinderTypes binderTypes
      |>.setBool `pp.mvars true) do
    return (← ppExpr e).pretty 100000

/-- A `have`'s tactic proof that starts with haves or obtains, whose lines can join the outer proof. -/
def flattenable (g : MVarId) : M Bool := do
  let env ← read
  let some (a, b, _) := env.first.get? g | return false
  let w := firstWord (slice env.src a b)
  return ["have", "haveI", "obtain", "let", "set", "cases", "rcases"].contains w

/-- Peel the top of the proof: `intro`s, `have`s, `obtain`s, `let`s and `set`s stay; rewrites of
the goal move into the final call; hypothesis rewrites become `have`s. -/
partial def peel (g0 : MVarId) : M (Array Item) := do
  let env ← read
  let mut items : Array Item := #[]
  let mut g := g0
  let mut B : Std.HashSet FVarId := (← info g0).lctx.foldl (fun s d => s.insert d.fvarId) {}
  repeat
    let some (a, b, n) := env.first.get? g | break
    let gi ← info g
    let txt := slice env.src a b
    let w := firstWord txt
    let col := colOf env.src a
    let ng := newGoals n
    -- a one-arm `cases e with | c x y => …`: `obtain ⟨x, y⟩ := e`, then the arm's body
    if (w == "cases" || w == "rcases") && ng.isEmpty then
      let alts0 := findNodes (fun s => s.getKind == ``Lean.Parser.Tactic.inductionAlt) n.stx
      -- this tactic's own arms, not those of a split inside an arm
      let rs := alts0.filterMap rangeOf
      let alts := alts0.filter fun x => match rangeOf x with
        | some r => !(rs.any fun r' => r' != r && r'.1 ≤ r.1 && r.2 ≤ r'.2)
        | none => false
      if alts.size == 1 then
        let alt := alts[0]!
        let some a0 := rangeOf alt | break
        let some rr := rangeOf alt.getArgs.back! | break
        let some ag ← goalIn rr | break
        let head := trimS (slice env.src a a0.1)
        let e := trimS (String.ofList (head.toList.drop w.length))
        let e := if e.endsWith "with" then trimS (String.ofList (e.toList.take (e.length - 4))) else e
        -- `cases h : e` keeps an equation; not an `obtain`
        if (e.splitOn " : ").length > 1 || e.isEmpty then break
        let ai ← info ag
        let fresh := ai.lctx.foldl (fun acc d => if d.isImplementationDetail || gi.lctx.contains d.fvarId then acc
          else acc.push d) #[]
        if fresh.any (·.userName.hasMacroScopes) then break
        let names := fresh.toList.map (·.userName.toString)
        items := items.push (.line s!"obtain ⟨{", ".intercalate names}⟩ := {e}" 0)
        B := fresh.foldl (fun s d => s.insert d.fvarId) B
        g := ag
        continue
    let [g'] := ng | break
    let gi' ← info g'
    let fresh := gi'.lctx.foldl (fun acc d => if gi.lctx.contains d.fvarId then acc else acc.push d.fvarId) #[]
    let addB (B : Std.HashSet FVarId) := fresh.foldl (fun s f => s.insert f) B
    if w == "intro" || w == "intros" || w == "rintro" then
      items := items.push (.line txt col); B := addB B; g := g'; continue
    if (w == "show" || w == "change") && sameFVars gi.lctx gi'.lctx then
      g := g'; continue
    if ["have", "haveI", "have'", "obtain", "let", "set", "letI", "replace"].contains w then
      match afterAssign? n.stx with
      | some p =>
        if p.getKind == ``Lean.Parser.Term.byTactic then
          match rangeOf p with
          | some pr =>
            match ← goalIn pr with
            | some mP =>
              let hd := slice env.src a pr.1
              let hd := if hd.endsWith " " then hd else hd ++ " "
              -- the proof's own haves and obtains become lines of the outer proof (the hand
              -- conversions of 2026-12-19, §24 item 1), when the names they bind are new here
              if ← flattenable mP then
                let saved ← get
                let inner ← peel mP
                let ok ← match inner.back? with
                  | some (.final gF) => do
                    let gFi ← info gF
                    let mPi ← info mP
                    let newNames := gFi.lctx.foldl (fun acc d =>
                      if d.isImplementationDetail || mPi.lctx.contains d.fvarId then acc
                      else acc.push d.userName) #[]
                    let clash := newNames.any fun nm => nm.hasMacroScopes ||
                      (gi.lctx.findFromUserName? nm).isSome
                    let intros := inner.any fun it => match it with
                      | .line t _ => ["intro", "intros", "rintro", "show"].contains (firstWord t)
                      | _ => false
                    pure (!clash && !intros && (← get).wraps.size == saved.wraps.size)
                  | _ => pure false
                if (← IO.getEnv "PACLIB_HF_DEBUG").isSome then
                  IO.eprintln s!"[flatten] {hd.take 40} ok {ok} items {inner.size} last {match inner.back? with | some (.final _) => "final" | _ => "other"}"
                if ok then
                  if let some (.final gF) := inner.back? then
                    items := items ++ inner.pop
                    items := items.push (.have_ hd gF)
                    B := addB B; g := g'; continue
                set saved
              let k0 := (← get).steps.size
              walk mP B B (root := true)
              let own := match (← get).roles.get? mP with | some (.step k) => some k | _ => none
              for k in [k0:(← get).steps.size] do
                if some k != own then items := items.push (.step k)
              items := items.push (.have_ hd mP)
            | none => items := items.push (.line txt col)
          | none => items := items.push (.line txt col)
        else
          -- a term proof whose `by` blocks are not one call: each block is walked like a goal
          -- (`fun n => by match n with …` becomes `fun n => c n`, `c` a step with the split)
          let bys := (findNodes (fun x => x.getKind == ``Lean.Parser.Term.byTactic) p).filterMap rangeOf
          let outer := bys.filter fun r => !(bys.any fun r' => r' != r && r'.1 ≤ r.1 && r.2 ≤ r'.2)
          if termProofOk env.src p || outer.isEmpty || (txt.splitOn "--").length > 1 then
            items := items.push (.line txt col)
          else
            let mut acc : Array ((Nat × Nat) × MVarId) := #[]
            let mut okAll := true
            for r in outer do
              match ← goalIn r with
              | some bg => acc := acc.push (r, bg)
              | none => okAll := false
            if !okAll then items := items.push (.line txt col)
            else
              let k0 := (← get).steps.size
              for (_, bg) in acc do
                let bi ← info bg
                let S := bi.lctx.foldl (fun s d => s.insert d.fvarId) B
                walk bg S B
              for k in [k0:(← get).steps.size] do items := items.push (.step k)
              items := items.push (.haveTerm txt a col acc)
      | none => items := items.push (.line txt col)
      B := addB B; g := g'; continue
    if termBoundWords.contains w || haveWords.contains w || caseWords.contains w then break
    -- a rewrite of the goal: into the final call
    if sameFVars gi.lctx gi'.lctx then
      match ← tryMerge g g' txt with
      | some c => modify fun s => { s with wraps := s.wraps.push c }; g := g'; continue
      | none =>
        -- `unfold d` and the like: the new goal is the old one unfolded, so `show T'` (§24 item 3)
        let same ← inMeta (do
          withLCtx gi.lctx (← localInstancesOf gi.lctx) do
            try withTransparency .default (isDefEq gi.type gi'.type) catch _ => pure false)
        if !same then break
        let some ty ← ppPaste env.ctx gi'.lctx gi'.type (strict := true) | break
        modify fun s => { s with wraps := s.wraps.push ("exact (show " ++ oneLine ty ++ " from %E)") }
        g := g'; continue
    -- a rewrite of one hypothesis: `have h : T' := by simpa … using h`
    let gone := gi.lctx.foldl (fun acc d => if d.isImplementationDetail || gi'.lctx.contains d.fvarId then acc else acc.push d) #[]
    let new := fresh.filterMap fun f => (gi'.lctx.find? f).filter (!·.isImplementationDetail)
    match gone, new with
    | #[d], #[d'] =>
      if d.userName != d'.userName || d.userName.hasMacroScopes then break
      let some ty ← ppPaste env.ctx gi.lctx d'.type (strict := true) | break
      let nm := d.userName.toString
      let mut done := false
      for c in mergeCands ((txt.splitOn " at ").head!) do
        let c' := c.replace "%E" nm
        let (ok, _) ← closes env.ctx gi.lctx d'.type ("(" ++ c' ++ ")") env.heartbeats
        if ok then
          items := items.push (.line s!"have {nm} : {ty} := by {c'}" 0)
          done := true
          break
      if !done then break
      B := addB B; g := g'
    | _, _ => break
  let k0 := (← get).steps.size
  walk g B B (root := true)
  let own := match (← get).roles.get? g with | some (.step k) => some k | _ => none
  for k in [k0:(← get).steps.size] do
    if some k != own then items := items.push (.step k)
  items := items.push (.final g)
  return items

structure Rendered where
  lines : Array String
  fail : Option String

/-- Phase 2: put placeholders for the goals that are not printed as Lean built them, then print. -/
def render (items : Array Item) (binderTypes : Bool) (stepTys : Array String)
    (mergeTys : Std.HashMap MVarId String) (srcMode : Bool := false) : M Rendered := do
  let st ← get
  let env ← read
  let infos := st.infos
  -- the `by` blocks inside each `exact` term, with the goal each one proves
  let mut nestedBys : Std.HashMap MVarId (Array ((Nat × Nat) × MVarId)) := {}
  if srcMode then
    for (g, r) in st.roles do
      let .trans := r | continue
      let some (_, _, n) := env.first.get? g | continue
      if firstAtom n.stx != "exact" then continue
      let bys := findNodes (fun x => x.getKind == ``Lean.Parser.Term.byTactic) n.stx
      let mut acc : Array ((Nat × Nat) × MVarId) := #[]
      for by_ in bys do
        let some br := rangeOf by_ | continue
        if acc.any (fun (r', _) => r'.1 ≤ br.1 && br.2 ≤ r'.2) then continue
        if let some bg ← goalIn br then acc := acc.push (br, bg)
      nestedBys := nestedBys.insert g acc
  inMeta do
    -- original assignments
    let mut orig : Std.HashMap MVarId Expr := {}
    for (g, _) in st.roles do
      if let some v ← getExprMVarAssignment? g then orig := orig.insert g v
    -- declarations of the steps and placeholders
    let mut extra : Array (FVarId × Name × Expr) := #[]
    let mut stepF : Array FVarId := #[]
    for h : k in [0:st.steps.size] do
      let s := st.steps[k]
      let gi := infos.getD s.g default
      let ty ← withLCtx gi.lctx #[] do mkForallFVars (s.delta.map mkFVar) (s.ty?.getD gi.type) (usedLetOnly := false)
      let f : FVarId := { name := Name.mkSimple s!"_hf_s{k}" }
      extra := extra.push (f, Name.mkSimple s.name, ty)
      stepF := stepF.push f
    let mut ph : Std.HashMap String Role := {}
    let mut phOf : Std.HashMap MVarId String := {}
    let mut i := 0
    for (g, r) in st.roles do
      match r with
      | .inline _ | .merge _ _ =>
        let nm := s!"hfPH{i}x"
        i := i + 1
        let f : FVarId := { name := Name.mkSimple s!"_hf_p{nm}" }
        extra := extra.push (f, Name.mkSimple nm, (infos.getD g default).type)
        ph := ph.insert nm r
        phOf := phOf.insert g nm
        g.assign (mkFVar f)
      | .step k =>
        let s := st.steps[k]!
        let gi := infos.getD g default
        let args := s.delta.filter fun f => !((gi.lctx.find? f).any (·.isLet))
        g.assign (mkAppN (mkFVar stepF[k]!) (args.map mkFVar))
      | .trans | .hyp .. => pure ()
    for g in st.hypOrder.reverse do
      if let some (.hyp g' hs) := st.roles.get? g then
        let gi := infos.getD g default
        let mut e ← instantiateMVars (mkMVar g')
        for (h', k) in hs do
          let s := st.steps[k]!
          let args := s.delta.filter fun f => !((gi.lctx.find? f).any (·.isLet))
          e := e.replaceFVar (mkFVar h') (mkAppN (mkFVar stepF[k]!) (args.map mkFVar))
        g.assign e
    let withExtra (l : LocalContext) : LocalContext :=
      extra.foldl (fun l (f, n, t) => l.mkLocalDecl f n t) l
    let asc (t : String) (g : MVarId) : String := match mergeTys.get? g with
      | some ty => "(" ++ t ++ " : " ++ ty ++ ")"
      | none => t
    let failRef ← IO.mkRef (none : Option String)
    let auxRef ← IO.mkRef (#[] : Array (FVarId × Name × Expr × String))
    let mkAuxPh (P : Expr) (t : String) : MetaM Expr := do
      let k := (← auxRef.get).size
      let nm := s!"hfAUX{k}x"
      let f : FVarId := { name := Name.mkSimple s!"_hf_a{k}" }
      auxRef.modify (·.push (f, Name.mkSimple nm, P, s!"(by {t})"))
      return mkFVar f
    let withExtra2 (l : LocalContext) (aux : Array (FVarId × Name × Expr × String)) : LocalContext :=
      aux.foldl (fun l (f, n, t, _) => l.mkLocalDecl f n t) (withExtra l)
    let setFail (m : String) : MetaM Unit := do
      if (← failRef.get).isNone then failRef.set (some m)
    -- the text of a goal's proof term
    let rec termOf (fuel : Nat) (g : MVarId) : MetaM String := do
      match fuel with
      | 0 => setFail "too deep"; return "_"
      | fuel + 1 =>
      let gi := infos.getD g default
      -- the user's own term, with its open goals filled (the owner, 2026-12-19)
      let srcText : MetaM (Option String) := do
        let some (a, b, n) := env.first.get? g | return none
        let txt := slice env.src a b
        if (txt.splitOn "--").length > 1 then return none
        let w := firstWord txt
        let body := trimS (String.ofList ((trimS txt).toList.drop w.length))
        let ng := newGoals n
        if w == "refine" then
          let parts := body.splitOn "?_"
          if parts.length - 1 != ng.length || (body.replace "?_" "").contains '?' then return none
          let mut out := parts.head!
          for (gk, rest) in ng.zip parts.tail! do
            out := out ++ "(" ++ (← termOf fuel gk) ++ ")" ++ rest
          return some (oneLine out)
        if w == "apply" then
          let mut out := body
          for gk in ng do out := out ++ " (" ++ (← termOf fuel gk) ++ ")"
          return some (oneLine out)
        if w == "exact" then
          let some bys := nestedBys.get? g | return none
          if bys.isEmpty then return none
          let mut out := txt
          for ((x, y), bg) in bys.qsort (fun p q => p.1.1 > q.1.1) do
            let pre := String.Pos.Raw.extract out ⟨0⟩ ⟨x - a⟩
            let post := String.Pos.Raw.extract out ⟨y - a⟩ ⟨out.utf8ByteSize⟩
            out := pre ++ "(" ++ (← termOf fuel bg) ++ ")" ++ post
          return some (oneLine (trimS (String.ofList ((trimS out).toList.drop w.length))))
        return none
      if srcMode then
        if let .trans := st.roles.getD g .trans then
          if let some t ← srcText then return t
      let e ← match st.roles.getD g .trans with
        | .trans => match orig.get? g with
          | some v => instantiateMVars v
          | none => setFail "goal without a proof"; pure (mkConst ``True.intro)
        | _ => instantiateMVars (mkMVar g)
      let e ← zetaClean e
      let e ← if (e.find? fun x => x.isConst && isAuxName x.constName!).isSome then
          match ← withLCtx gi.lctx (← localInstancesOf gi.lctx) (replaceAux e mkAuxPh) with
          | some e' => pure e'
          | none => setFail "an auxiliary proof no one call replaces"; pure e
        else pure e
      let s ← withLCtx (withExtra2 gi.lctx (← auxRef.get)) #[] (ppLine e binderTypes)
      if (s.splitOn "✝").length > 1 then setFail s!"inaccessible name in {trunc s 200}"
      if (s.splitOn "._simp_").length > 1 || (s.splitOn "_proof_").length > 1 || (s.splitOn ".match_").length > 1 then
        setFail s!"a raw proof term: {trunc s 200}"
      if (s.splitOn "?").length > 1 && (s.splitOn "?_").length > 1 then setFail "metavariable left"
      -- expand placeholders
      let mut out := s
      for (nm, r) in ph.toList do
        if (out.splitOn nm).length > 1 then
          let t ← match r with
            | .inline txt => pure s!"(by {oneLine txt})"
            | .merge c ch => do
              let inner ← termOf fuel ch
              pure s!"(by {c.replace "%E" (asc inner ch)})"
            | _ => pure "_"
          out := out.replace nm t
      for (_, nm, _, t) in (← auxRef.get) do
        out := out.replace nm.toString t
      return out
    let closing (g : MVarId) : MetaM String := do
      match st.roles.getD g .trans with
      | .inline txt => return oneLine txt
      | .merge c ch => return c.replace "%E" (asc (← termOf 60 ch) ch)
      | _ => return "exact " ++ (← termOf 60 g)
    -- a closing call after `pre`; a printed term's further lines go under it, indented
    let glue (pre c : String) : Array String :=
      match c.splitOn "\n" with
      | [] => #[pre]
      | l :: rest => #[pre ++ l] ++ (rest.toArray.map ("    " ++ ·))
    let stepBody (k : Nat) (intro : Bool) : MetaM (Array String) := do
      let s := st.steps[k]!
      let gi := infos.getD s.g default
      let mut ls : Array String := #[]
      let mut hyps : Array String := #[]
      for f in s.delta do
        let d := gi.lctx.get! f
        if ← (try withLCtx gi.lctx #[] (isProp d.type) catch _ => pure false) then hyps := hyps.push d.userName.toString
      let atStar (t : String) : String :=
        if intro then t.replace " at *" (" at " ++ " ".intercalate (hyps.toList ++ ["⊢"])) else t
      if intro && !s.delta.isEmpty then
        ls := ls.push ("intro " ++ " ".intercalate (s.delta.toList.map fun f => (gi.lctx.get! f).userName.toString))
      match s.kind with
      | .verb txt col => ls := ls ++ reindent (atStar txt) col 0
      | .struct => ls := ls.push ("exact " ++ (← termOf 60 s.g))
      | .cases head col arms =>
        ls := ls ++ reindent (if arms.all (·.1.isNone) then pairSplit head else head) col 0
        for (hdr, a) in arms do
          let c ← closing a
          match hdr with
          | some h => ls := ls ++ glue (oneLine h ++ " ") c
          | none => ls := ls ++ glue "· " c
      | .merged c ch => ls := ls ++ glue "" (c.replace "%E" (asc (← termOf 60 ch) ch))
      | .other head col subs =>
        ls := ls ++ reindent (atStar head) col 0
        if subs.size == 1 then ls := ls ++ glue "" (← closing subs[0]!)
        else for a in subs do ls := ls ++ glue "· " (← closing a)
      return ls
    let ind (ls : Array String) : Array String := ls.map ("  " ++ ·)
    -- the hoisted steps
    let stepDecl (k : Nat) : MetaM (Array String) := do
      let s := st.steps[k]!
      let gi := infos.getD s.g default
      let _ := gi
      let tyS := stepTys[k]!
      if let some tm := s.term? then
        let names := s.delta.toList.map fun f => (gi.lctx.get! f).userName.toString
        if names.isEmpty then return #[s!"have {s.name} := {tm}"]
        return #[s!"have {s.name} : {tyS} := fun {" ".intercalate names} => {tm}"]
      return #[s!"have {s.name} : {tyS} := by"] ++ ind (← stepBody k true)
    let mut lines : Array String := #[]
    for it in items do
      match it with
      | .line txt col => lines := lines ++ reindent txt col 0
      | .step k => lines := lines ++ (← stepDecl k)
      | .have_ head mP =>
        -- the hoisted steps of this proof come first (in order of creation)
        match st.roles.getD mP .trans with
        | .inline txt => lines := lines ++ reindent (head ++ "by " ++ oneLine txt) 0 0
        | .merge c ch => lines := lines.push (oneLine head ++ "by " ++ c.replace "%E" (asc (← termOf 60 ch) ch))
        | .trans | .hyp .. => lines := lines.push (oneLine head ++ "by exact " ++ (← termOf 60 mP))
        | .step k =>
          if !(st.steps[k]!.delta.isEmpty) then setFail "a have's proof needs hoisted variables"
          lines := lines.push (oneLine head ++ "by")
          lines := lines ++ ind (← stepBody k false)
      | .haveTerm txt a col bys =>
        let mut out := txt
        for ((x, y), bg) in bys.qsort (fun p q => p.1.1 > q.1.1) do
          let pre := String.Pos.Raw.extract out ⟨0⟩ ⟨x - a⟩
          let post := String.Pos.Raw.extract out ⟨y - a⟩ ⟨out.utf8ByteSize⟩
          out := pre ++ "(" ++ (← termOf 60 bg) ++ ")" ++ post
        lines := lines ++ reindent out col 0
      | .final g =>
        if !st.wraps.isEmpty then
          let e0 ← match st.roles.getD g .trans with
            | .inline txt => pure s!"(by {oneLine txt})"
            | .merge c ch => do pure s!"(by {c.replace "%E" (asc (← termOf 60 ch) ch)})"
            | .trans | .hyp .. => do pure (asc (← termOf 60 g) g)
            | .step k => do
              -- the split becomes a step of the rewritten goal; the rewrite stays in the final call
              lines := lines ++ (← stepDecl k)
              pure st.steps[k]!.name
          let mut inner := e0
          for w in (st.wraps.toList.drop 1).reverse do
            inner := s!"(by {w.replace "%E" inner})"
          lines := lines.push (st.wraps[0]!.replace "%E" inner)
        else match st.roles.getD g .trans with
          | .step k => lines := lines ++ (← stepBody k false)
          | _ => lines := lines.push (← closing g)
    -- the side goals' terms in the calls that use them (`%S{i}%`), innermost last
    let mut out : Array String := #[]
    for l in lines do
      let mut l := l
      for _ in [0:6] do
        if !((l.splitOn "%S").length > 1) then break
        for si in [0:st.sideGoals.size] do
          let mk := s!"%S{si}%"
          if (l.splitOn mk).length > 1 then
            let sg := st.sideGoals[si]!
            let t ← termOf 60 sg
            l := l.replace mk ("(" ++ oneLine (asc t sg) ++ ")")
      out := out.push l
    return { lines := out, fail := (← failRef.get) }


/-- The new proof of one theorem: its lines (relative indentation), checked in Lean. -/
def oneTheorem (src : String) (thm : Name) (nodes : Array (ContextInfo × Info))
    (rctx : ContextInfo) (root : TacticInfo) (heartbeats : Nat) : IO Json := do
  let mut ns : Array (Nat × Nat × TacticInfo) := #[]
  let mut first : Std.HashMap MVarId (Nat × Nat × TacticInfo) := {}
  for (c, i) in nodes do
    let .ofTacticInfo ti := i | continue
    if c.parentDecl? != some thm then continue
    let some (a, b) := rangeOf ti.stx | continue
    ns := ns.push (a, b, ti)
    if skipNode src ti then continue
    let some g := ti.goalsBefore.head? | continue
    if ti.goalsAfter.contains g then continue
    match first.get? g with
    | some (a', b', _) => if a < a' || (a == a' && b > b') then first := first.insert g (a, b, ti)
    | none => first := first.insert g (a, b, ti)
  let some g0 := root.goalsBefore.head? | return Json.mkObj [("theorem", toString thm), ("ok", false), ("why", "no goal")]
  let ctx := { rctx with mctx := root.mctxAfter }
  if (← IO.getEnv "PACLIB_HF_DEBUG").isSome then
    for (a, b, ti) in ns do
      IO.eprintln s!"[node] {a}-{b} {ti.stx.getKind} skip={skipNode src ti} goals={ti.goalsBefore.map (·.name)} after={ti.goalsAfter.map (·.name)} :: {(slice src a b).take 50}"
  let mut taken : Std.HashSet String := {}
  for (g, _) in first do
    let lc ← try ctx.runMetaM {} (do return (← g.getDecl).lctx) catch _ => pure {}
    for d in lc do taken := taken.insert d.userName.toString
  let mut renames : Std.HashMap FVarId Name := {}
  for (g, _) in first do
    let lc ← try ctx.runMetaM {} (do return (← g.getDecl).lctx) catch _ => pure {}
    for d in lc do
      if d.isImplementationDetail || !d.userName.hasMacroScopes || renames.contains d.fvarId then continue
      let base := d.userName.eraseMacroScopes.toString
      let mut k := 1
      while taken.contains s!"{base}_{k}" do k := k + 1
      taken := taken.insert s!"{base}_{k}"
      renames := renames.insert d.fvarId (Name.mkSimple s!"{base}_{k}")
  let env : Env := { src, ctx, first, nodes := ns, heartbeats, taken, renames }
  -- `classical` anywhere in the proof covers the whole new proof (hoisted steps leave its scope)
  let classicalTop := ns.any fun (_, _, ti) => firstAtom ti.stx == "classical"
  let go : M (Json) := do
    let items ← peel g0
    let gi0 ← info g0
    let st ← get
    let mut res : Json := Json.null
    let mut lastErr := ""
    let mut allErrs : Array String := #[]
    if let some f := st.fail then
      return Json.mkObj [("ok", false), ("why", f)]
    -- statements of the steps and types of merged terms, printed so that they elaborate back
    let mut stepTys : Array String := #[]
    for s in st.steps do
      let gi ← info s.g
      -- a statement given by a term: only its binders are printed, the rest is `_`
      let body := if s.term?.isSome then mkConst ``True else s.ty?.getD gi.type
      let ty ← inMeta (withLCtx gi.lctx #[] (mkForallFVars (s.delta.map mkFVar) body (usedLetOnly := false)))
      let pp ← ppPaste ctx gi.lctx ty (strict := true)
      let pp := if s.term?.isSome then pp.map fun t =>
          if t.endsWith "True" then String.ofList (t.toList.take (t.length - 4)) ++ "_" else t
        else pp
      match pp with
      | some t => stepTys := stepTys.push (oneLine t)
      | none =>
        let raw ← inMeta (withLCtx gi.lctx #[] (do return toString (← ppExpr ty)))
        return Json.mkObj [("ok", false), ("why", s!"a step statement does not print: {trunc raw 300}")]
    let mut mergeTys : Std.HashMap MVarId String := {}
    let mut need : Array MVarId := #[]
    for (_, r) in st.roles do
      if let .merge _ ch := r then need := need.push ch
    for s in st.steps do
      if let .merged _ ch := s.kind then need := need.push ch
    if let some (.final g) := items.back? then need := need.push g
    for sg in st.sideGoals do need := need.push sg
    for ch in need do
      let gi ← info ch
      match ← ppPaste ctx gi.lctx gi.type (strict := true) with
      | some t => if (t.splitOn "✝").length == 1 then mergeTys := mergeTys.insert ch (oneLine t)
      | none => pure ()
    for (bt, src) in [(false, true), (false, false), (true, false)] do
      -- each rendering assigns placeholders, so each runs on a fresh metavariable context
      let r ← render items bt stepTys mergeTys (srcMode := src)
      if let some f := r.fail then lastErr := f; allErrs := allErrs.push s!"[{bt},{src}] {f}"; continue
      let lines := (if classicalTop then #["classical"] else #[]) ++ r.lines
      let body := "\n".intercalate (lines.toList.map ("  " ++ ·))
      let (ok, err) ← closes ctx gi0.lctx gi0.type ("(\n" ++ body ++ ")") heartbeats
      if ok then
        res := Json.mkObj [("ok", true), ("lines", toJson lines), ("binderTypes", bt)]
        break
      lastErr := err
      allErrs := allErrs.push s!"[{bt},{src}] {trunc err 300}"
      if (← IO.getEnv "PACLIB_HF_DEBUG").isSome then
        IO.eprintln s!"[attempt {bt},{src}] {trunc err 400}\n{body}"
      res := Json.mkObj [("ok", false), ("why", "check: " ++ err), ("lines", toJson lines)]
    if res.isNull then res := Json.mkObj [("ok", false), ("why", lastErr)]
    res := res.setObjVal! "attempts" (toJson allErrs)
    let st ← get
    return res.setObjVal! "steps" (toJson st.steps.size) |>.setObjVal! "inline" (toJson st.nInline)
      |>.setObjVal! "merges" (toJson st.nMerge) |>.setObjVal! "wraps" (toJson st.wraps.size)
  let (j, _) ← try (go.run env).run {} catch ex => pure (Json.mkObj [("ok", false), ("why", "exception: " ++ trunc (toString ex) 300)], {})
  -- else: keep the user's `refine`/`apply`, one bullet per goal it leaves
  let usesApply := ns.any fun (_, _, ti) => goalWords.contains (firstAtom ti.stx)
  if (← IO.getEnv "PACLIB_HF_DEBUG").isSome then IO.eprintln s!"[first run done] apply split: {usesApply}"
  let j ← if j.getObjValD "ok" == Json.bool true || !usesApply then pure j else do
    let (j2, _) ← try (go.run { env with applySplit := true }).run {}
      catch ex => pure (Json.mkObj [("ok", false), ("why", "exception: " ++ trunc (toString ex) 300)], {})
    if j2.getObjValD "ok" == Json.bool true then pure (j2.setObjVal! "applySplit" (toJson true))
    else pure (j.setObjVal! "applySplitWhy" (toJson (trunc (j2.getObjValD "why").compress 300)))
  let r := (rangeOf root.stx).getD (0, 0)
  let items := mainSeq root.stx
  let col := match items[0]? >>= rangeOf with | some (a, _) => colOf src a | none => 2
  return j.setObjVal! "theorem" (toString thm) |>.setObjVal! "start" (toJson r.1)
    |>.setObjVal! "end" (toJson r.2) |>.setObjVal! "col" (toJson col)

/-! ## Round 10: the owner's procedure of 2026-12-20 (SPEC.md §8, *H-form redefined*)

The proof becomes steps, then `show T` and a *leaf proof* of `T`. Working on the source text, with
the goals Lean recorded:

* a `have`/`obtain`/`let`/`set`/`choose`/`replace` inside a leaf proof is hoisted to the top, its
  statement closed over the variables and hypotheses it needs (`∀ Δ, T`), and later uses become
  `(h Δ)`;
* a fact that the `exact` of an arm builds inside becomes a step, if it holds for the whole proof;
* any other arm or bullet that is not one `exact` of something applied to names becomes a step for its goal (`∀ Δ, G`), and the arm becomes
  `exact s Δ`;
* a tactic that rewrites a hypothesis and leaves the goal open (`simp at h`, `rw [R] at h ⊢`)
  becomes a step `h'` per hypothesis (the goal part stays), and `h` is renamed `h'` in what
  follows;
* everything else stays as written. -/

/-- One tactic of a leaf proof: its text and the column its continuation lines are relative to. -/
abbrev Piece := String × Nat

/-- What stands above the `show`, in order: text, or a step that the tool made. -/
inductive Above where
  /-- the lines of a step that was at the top already, and the same step with `sorry` for its proof, to check later steps with -/
  | text (lines stub : Array String)
  | step (id : Nat)

structure V2 where
  above : Array Above := #[]
  steps : Array StepText.Step := #[]
  /-- values put in for local `let`s: dropped from `simp [...]` lists at the end -/
  letVals : Array String := #[]
  names : Std.HashSet String := {}
  /-- terms in the `exact` of an arm that became steps: their places, and the uses of the steps -/
  pulled : Array ((Nat × Nat) × String) := #[]
  nSteps : Nat := 0
  nArms : Nat := 0
  nHyps : Nat := 0
  nHoist : Nat := 0

def dropNames (sub : List (String × String)) (lctx : LocalContext) (delta : Array FVarId) :
    List (String × String) :=
  let ns := delta.toList.map fun f => (lctx.get! f).userName.toString
  sub.filter fun (x, _) => !ns.contains x

/-- Without the blanks at the end. -/
def trimS_ (s : String) : String := String.ofList (s.toList.reverse.dropWhile Char.isWhitespace).reverse

/-- The substitution in a later context: a variable that is no longer there (`rcases … with rfl`) is left for Lean to find. -/
partial def refresh (lctx : LocalContext) (sub : List (String × String)) : List (String × String) :=
  sub.map fun (x, t) => (x, marks t)
where
  marks (t : String) : String := Id.run do
    let cs := t.toList.toArray
    if cs[0]? != some StepText.markOpen then return t
    let (id, args, j) := StepText.readMark cs 0
    if j != cs.size then return t
    return mark id <| args.map fun a =>
      if !a.isEmpty && a.all isIdChar && a != "_" && (lctx.findFromUserName? a.toName).isNone then "_" else marks a

def renderPieces (ps : Array Piece) (ind : Nat) : Array String :=
  ps.foldl (fun acc (t, c) => acc ++ reindent t (StepText.tacticCol t c) ind) #[]

def freshV2 (ref : IO.Ref V2) (base : String) (own : Bool := false) : M String := do
  let env ← read
  let st ← ref.get
  let ok (n : String) := (!env.taken.contains n || (own && n == base && env.once.contains n)) && !st.names.contains n
  -- steps without a name are `h1`, `h2`, … until the naming tool has named them
  let mut n := if base == "h" then "h1" else base
  let mut k := if base == "h" then 2 else 1
  while !ok n do n := if base == "h" then s!"h{k}" else s!"{base}_{k}"; k := k + 1
  ref.modify fun s => { s with names := s.names.insert n }
  return n

/-- The new hypotheses of `g'` that replace ones of `g` with the same name. -/
def replacedHyps (g g' : MVarId) : M (Array (LocalDecl × LocalDecl)) := do
  let gi ← info g
  let gi' ← info g'
  let mut out := #[]
  -- `rw … at h` introduces what stands below `h` again: these are the variables of `g` still
  let same? := gi'.lctx.foldl (init := (#[], #[])) fun (acc : Array Expr × Array Expr) d' =>
    if d'.isImplementationDetail || gi.lctx.contains d'.fvarId then acc else match gi.lctx.findFromUserName? d'.userName with
      | some d => (acc.1.push d'.toExpr, acc.2.push d.toExpr)
      | none => acc
  for d' in gi'.lctx do
    if d'.isImplementationDetail then continue
    let t ← inMeta (instantiateMVars d'.type)
    let d' := d'.setType (t.replaceFVars same?.1 same?.2)
    -- a definitional change (`dsimp`, `unfold`, `simp only` with `rfl` lemmas) keeps the fvar
    if let some d := gi.lctx.find? d'.fvarId then
      let same ← inMeta (withLCtx gi'.lctx #[] (do
        return (← instantiateMVars d.type) == (← instantiateMVars d'.type)))
      if !same then out := out.push (d, d')
      continue
    match gi.lctx.findFromUserName? d'.userName with
    | some d =>
      -- a hypothesis only moved (reverted and reintroduced) is not rewritten
      let same ← inMeta (withLCtx gi'.lctx #[] (do
        return (← instantiateMVars d.type) == (← instantiateMVars d'.type)))
      if !same then out := out.push (d, d')
    | none => pure ()
  return out

/-- The hypotheses and variables of `lctx` named in `t`. -/
def namedIn (lctx : LocalContext) (t : String) : Array FVarId :=
  lctx.foldl (fun acc d => if !d.isImplementationDetail && !d.userName.hasMacroScopes &&
    substId t d.userName.toString "\u0000" != t then acc.push d.fvarId else acc) #[]

/-- The use of step `id` in the context `lctx`: every variable and hypothesis that it may take is an argument. -/
def useOf (id : Nat) (lctx : LocalContext) (delta : Array FVarId) (sub : List (String × String) := []) (hidden : Std.HashMap FVarId Bool := {}) :
    String :=
  mark id <| delta.map fun f =>
    if isHiddenIn lctx f then if hidden.getD f true then "(by assumption)" else "_"
    else substAll (lctx.get! f).userName.toString sub

/-- Does `t` use the hypothesis `x` where a tactic needs a local name (`at x`, `subst x`,
`fin_cases x`, …), so that `x` cannot be replaced by a term? -/
def needsName (t x : String) : Bool :=
  let ws := ["at", "subst", "fin_cases", "interval_cases", "induction", "cases", "rcases", "clear",
    "revert", "specialize", "generalize", "set", "contrapose", "contrapose!", "induction'", "cases'",
    "rcases'", "rename_i", "replace", "subst_vars", "lift"]
  let toks := ((t.replace "\n" " ").replace "," " ").splitOn " " |>.filter (· != "")
  (List.range toks.length).any fun k => toks[k]! == x && k > 0 && (ws.contains toks[k-1]! ||
    -- `at h₁ h₂`: later targets of the same `at`
    ((List.range k).reverse.find? (fun j => !(toks[j]!.all fun c => c.isAlphanum || c == '_' || c == '\'' ||
        c.toNat > 127))).any (fun j => toks[j]! == "at") ||
    (k > 1 && toks[k-2]! == "at"))

/-- Add a step, and return its number. -/
def pushStep (ref : IO.Ref V2) (s : StepText.Step) : M Nat := do
  let id := (← ref.get).steps.size
  ref.modify fun st => { st with above := st.above.push (.step id), steps := st.steps.push s, nSteps := st.nSteps + 1 }
  return id

/-- The names bound before the `:` in `have h (i : ι) (hi : P i) : T := …`. -/
def haveBinders (it : Syntax) : List String :=
  match (findNodes (fun s => s.getKind == ``Lean.Parser.Term.letIdDecl) it)[0]? with
  | none => []
  | some d => d[1].getArgs.toList.flatMap fun b =>
    let name (s : Syntax) := if s.isIdent then s.getId.toString else "_"
    if b.getKind == ``Lean.Parser.Term.instBinder then [if b[1].getNumArgs > 0 then name b[1][0] else "_"]
    else if b.isIdent || b[1].getNumArgs == 0 then [name b]
    else b[1].getArgs.toList.map name

/-- The binders and the statement of a `have`, as the file writes them. -/
def haveStatement? (src : String) (it : Syntax) : Option (String × String) := do
  let d ← (findNodes (fun s => s.getKind == ``Lean.Parser.Term.letIdDecl) it)[0]?
  let text (s : Syntax) := (rangeOf s).map fun (a, b) => oneLine (slice src a b)
  let t ← (← typeSpec? d[2]) |> text
  return ((text d[1]).getD "", t)

/-- The type `T` written in a tactic, elaborated in the context `g` starts with. -/
def elabTypeIn (g : MVarId) (T : Syntax) : M (Option Expr) := do
  let gi ← info g
  try
    inMeta do
      withLCtx gi.lctx (← localInstancesOf gi.lctx) do
        let e ← Lean.Elab.Term.TermElabM.run' (Lean.Elab.Term.withSynthesize (Lean.Elab.Term.elabType T))
        return some (← instantiateMVars e)
  catch _ => return none

/-- `exact (by t₁; t₂)` as `t₁; t₂`. -/
def insideExactBy (items : Array Syntax) : Array Syntax :=
  match items with
  | #[it] => match exactBy? it with
    | some sq => seqOf sq
    | none => items
  | _ => items

/-- The proof of an arm, if it is one `exact`. -/
def oneExact? (ps : Array Piece) : Option String :=
  match ps with
  | #[(t, _)] => if t.startsWith "exact " && !(t.startsWith "exact by") then some t else none
  | _ => none

/-- Does the `exact` with the text `t` apply a step to arguments inside (`foo x (h1 x)`)? Then it builds a fact there. -/
def usesInside (t : String) : Bool := Id.run do
  let cs := (trimS (String.ofList (t.toList.drop 6))).toList.toArray
  let mut i := 0
  while i < cs.size do
    if cs[i]! == StepText.markOpen then
      let (_, args, j) := StepText.readMark cs i
      if !args.isEmpty && !(i == 0 && j == cs.size) then return true
      i := j
    else i := i + 1
  return false

/-- The `exact` that an arm is, after what opens it, or that its steps will leave. -/
def armExact? (src : String) (items : Array Syntax) : Option Syntax := do
  let it ← items.back?
  guard (it.getKind == ``Lean.Parser.Tactic.exact && (exactBy? it).isNone)
  guard <| items.pop.all fun s =>
    let w := firstWord (ownText src s)
    onlyIntros (ownText src s) || unpacks src s || contextWords.contains w || atHyp (ownText src s) || w == "specialize" || w == "show"
  return it

/-- `h.elim fun x hx => e` with `h : ∃ x, P x`: the term `h`, the names, and `e`. -/
def elimWitness? (terms : Std.HashMap (Nat × Nat) (ContextInfo × TermInfo)) (e : Syntax) : IO (Option (String → String × String) × Syntax) := do
  let e := noParens e
  let no := (none, e)
  if e.getKind != ``Lean.Parser.Term.app || e[1].getNumArgs != 1 then return no
  let f := noParens e[1][0]
  if f.getKind != ``Lean.Parser.Term.fun || f[1].getKind != ``Lean.Parser.Term.basicFun || f[1][1].getNumArgs != 0 then return no
  let some (ctx, ti) := (rangeOf e).bind terms.get? | return no
  let t ← try ctx.runMetaM ti.lctx (instantiateMVars ti.expr) catch _ => return no
  if !t.isAppOf ``Exists.elim then return no
  let some (a, b) := rangeOf e[0] | return no
  let xs := f[1][0].getArgs
  if xs.size < 2 || xs.any (fun x => ![``Lean.Parser.Term.anonymousCtor, ``Lean.Parser.Term.hole].contains x.getKind && !x.isIdent) then return no
  return (some fun src =>
    let h := slice src a b
    (String.ofList (h.toList.take (h.length - ".elim".length)),
      "⟨" ++ ", ".intercalate (xs.toList.map fun x => ((rangeOf x).map fun (a, b) => slice src a b).getD "_") ++ "⟩"), f[1][3])

/-- The first applications of the term `e`, larger ones first: `(foo x).mp h` and `foo x` of `(foo x).mp h i hi`, each with the application in the
file that it is a part of and the number of arguments left out. The first component keeps the brackets around it. -/
partial def startsOf (outer : Syntax) (whole : Bool := true) : Array (Syntax × Syntax × Nat) :=
  let e := noParens outer
  if e.getKind == ``Lean.Parser.Term.app then
    let n := e[1].getNumArgs
    let own := (List.range n).toArray.filterMap fun k =>
      if k == 0 && whole then none else
        some (if k == 0 then outer else e.setArg 1 (e[1].setArgs (e[1].getArgs.extract 0 (n - k))), e, k)
    own ++ startsOf e[0] false
  else if e.getKind == ``Lean.Parser.Term.proj then startsOf e[0] false
  else #[]

/-- `e` without its last `k` explicit arguments, if what is left has all arguments that its lemma takes. -/
def dropArgs? (e : Expr) (k : Nat) : MetaM (Option Expr) := do
  let mut e := e.consumeMData
  let mut k := k
  while k > 0 do
    let .app f _ := e | return none
    let .forallE _ _ _ bi ← whnf (← inferType f) | return none
    if bi.isExplicit then k := k - 1
    e := f.consumeMData
  let rec count : Expr → Nat
    | .forallE _ _ b _ => count b + 1
    | _ => 0
  let hd ← inferType e.getAppFn
  return if e.getAppNumArgs < count (← instantiateMVars hd) then none else some e

mutual

/-- The fact that the `exact` of an arm builds inside becomes a step (SPEC §6.3), if it holds for all of the proof: it takes nothing from the arm.
It is the largest first part of the term that does, such as `(foo fun j _ => hf j).mp h` in `(foo fun j _ => hf j).mp h i hi`, or the one argument
that is built there. `false` if there is no such fact: then the arm itself becomes a step. -/
partial def pullBuilt (ref : IO.Ref V2) (e : Syntax) (B : Std.HashSet FVarId) (sub : List (String × String)) (col : Nat) : M Bool := do
  let env ← read
  let some fs := builtFacts? env.proofs e | return false
  if fs.isEmpty then return true
  let rs := fs.filterMap rangeOf
  let mut body := noParens e
  while body.getKind == ``Lean.Parser.Term.fun do body := noParens body[1][3]
  -- a step for the term `p`, in the place `r`
  let step (p : Syntax) (r : Nat × Nat) (lctx : LocalContext) (ty : Expr) : M Bool := do
    let (old, old') := (← ref.get, ← get)
    let (pf, delta) ← stepProofV2 ref p lctx ty col B sub
    let insts ← inMeta (withLCtx lctx {} (delta.allM fun f => return (← Meta.isClass? (lctx.get! f).type).isSome))
    if !insts || (← get).fail.isSome then
      ref.set old
      set old'
      return false
    let id ← pushStep ref { name := ← freshV2 ref "h", lctx, delta, type := ty, body := pf }
    let use := useOf id lctx #[] sub
    ref.modify fun s => { s with nHoist := s.nHoist + 1, pulled := s.pulled.push (r, use) }
    return true
  for (p, w, k) in startsOf body do
    let some (a, b) := rangeOf p | continue
    if !rs.all fun (x, y) => a ≤ x && y ≤ b then continue
    let some (_, ti) := (rangeOf w).bind env.terms.get? | continue
    let some (t, ty) ← inMeta (try withLCtx ti.lctx (← localInstancesOf ti.lctx) do
        let some t ← dropArgs? (← instantiateMVars ti.expr) k | return none
        let ty ← instantiateMVars (← inferType t)
        return if ty.hasExprMVar || !(← Meta.isProp ty) then none else some (t, ty.headBeta)
      catch _ => return none) | continue
    if (collectFVars {} t).fvarIds.any (!B.contains ·) then continue
    if ← step (if k == 0 then noParens p else p) (a, b) ti.lctx ty then return true
  let #[f] := fs | return false
  let some r := rangeOf f | return false
  let p := noParens f
  let some rp := rangeOf p | return false
  let mut at? : Option (LocalContext × Expr) := none
  if p.getKind == ``Lean.Parser.Term.byTactic then
    if let some g ← goalIn rp then
      let gi ← info g
      at? := some (gi.lctx, gi.type)
  else if let some (_, ti) := env.terms.get? rp then
    at? ← inMeta (try withLCtx ti.lctx (← localInstancesOf ti.lctx) do
        if let some t := ti.expectedType? then
          let t ← instantiateMVars t
          if !t.hasExprMVar then return some (ti.lctx, t.headBeta)
        return some (ti.lctx, (← instantiateMVars (← inferType (← instantiateMVars ti.expr))).headBeta)
      catch _ => return none)
  let some (lctx, ty) := at? | return false
  step p r lctx ty

/-- The proof `p` of a step of type `ty` put in shape, and the variables and hypotheses outside `B` that it needs. -/
partial def stepProofV2 (ref : IO.Ref V2) (p : Syntax) (lctx : LocalContext) (ty : Expr) (col : Nat)
    (B : Std.HashSet FVarId) (sub : List (String × String)) : M (Array Piece × Array FVarId) := do
  let env ← read
  if p.getKind == ``Lean.Parser.Term.byTactic then do
    match ← goalIn ((rangeOf p).getD (0, 0)) with
    | none =>
      fail "a have's proof without a goal"
      pure ((#[] : Array Piece), (#[] : Array FVarId))
    | some mP =>
      -- the binders of the step itself (`have h (i : ι) : …`) are in its type already
      let delta := (← deltaOf mP B).filter lctx.contains
      let body ← leafV2 ref (seqOf ((findNodes (fun s => s.getKind == ``Lean.Parser.Tactic.tacticSeq1Indented ||
        s.getKind == ``Lean.Parser.Tactic.tacticSeqBracketed) p)[0]!)) B (dropNames sub lctx delta)
      pure (body, delta)
  else do
    -- a term: what it names, closed under types
    let tt := ((rangeOf p).map fun (a, b) => slice env.src a b).getD ""
    let seed := lctx.foldl (fun acc d => if !d.isImplementationDetail &&
      (substId tt d.userName.toString "\u0000" != tt) then acc.push d.fvarId else acc) #[]
    let seed := seed ++ ((collectFVars {} ty).fvarIds.filter (lctx.contains ·))
    -- what the term's `by` blocks use without naming it (`dvd_pow_self p (by lia)`)
    let (pa, pb) := (rangeOf p).getD (0, 0)
    let inner := env.nodes.filter fun (x, y, _) => pa ≤ x && y ≤ pb
    let seed ← inner.foldlM (init := seed) fun acc (_, _, ti) => do
      match ti.goalsBefore.head? with
      | none => pure acc
      | some m => inMeta do
        let v ← instantiateMVars (mkMVar m)
        pure (acc ++ (collectFVars {} v).fvarIds.filter (lctx.contains ·))
    -- and the instances, which it uses without naming them (those that it does not need are left out later)
    let insts ← inMeta (withLCtx lctx {} (lctx.foldlM (init := #[]) fun acc d => do
      if d.isImplementationDetail || B.contains d.fvarId then return acc
      return if (← Meta.isClass? d.type).isSome then acc.push d.fvarId else acc))
    let delta ← deltaSeed lctx (seed ++ insts) B
    let pt ← spliceV2 ref p B (dropNames sub lctx delta)
    -- a term on its own lines keeps its shape, and one that starts after the `:=` has its other lines two further right
    let before := (((slice env.src 0 pa).splitOn "\n").getLast!)
    let col := if trimS before == "" then colOf env.src pa else (StepText.minLead tt).elim col (· - 2)
    pure (#[(s!"exact {pt}", col)], delta)

/-- The leaf proof of a tactic sequence (its items), hoisting what the procedure hoists. `B`: what is
in scope at the top, where hoisted steps go. -/
partial def leafV2 (ref : IO.Ref V2) (items : Array Syntax) (B0 : Std.HashSet FVarId)
    (sub0 : List (String × String)) (arm : Bool := false) : M (Array Piece) := do
  let env ← read
  let mut B := B0
  let text (it : Syntax) := ((rangeOf it).map fun (a, b) => slice env.src a b).getD ""
  let mut sub := sub0
  let mut out : Array Piece := #[]
  let mut i := 0
  while h : i < items.size do
    let it := items[i]
    let some (a, b) := rangeOf it | fail "an item without a position"; return out
    let col := colOf env.src a
    let t := slice env.src a b
    let w := firstWord t
    let last := i + 1 == items.size
    let g? ← goalIn (a, b)
    -- a `show` that says the goal again (`by_contra h; show False`)
    if env.tidy && w == "show" && !last then
      if let some g := g? then
        if let some (_, _, n) := env.first.get? g then
          if let [g'] := newGoals n then
            let (t, t') := ((← info g).type, (← info g').type)
            if ← inMeta (return (← instantiateMVars t).consumeMData == (← instantiateMVars t').consumeMData) then
              i := i + 1; continue
    -- `obtain PAT := E` (and `choose`) stays in the proof of the goal, below the `show` (the owner, 2026-12-27). The steps after it are closed
    -- over what it binds (that is not in `B`), and so is the rest of the proof when it is more than one tactic
    if g?.isSome && (unpacks env.src it || (w == "obtain" && unpackOnly (ownText env.src it))) then
      let g := g?.get!
      let gi ← info g
      let some (_, _, n) := env.first.get? g | fail s!"no goal after `{w}`"; return out
      let [g'] := newGoals n | fail s!"`{w}` without one goal after it"; return out
      let gi' ← info g'
      let fresh := gi'.lctx.foldl (fun acc d => if d.isImplementationDetail || gi.lctx.contains d.fvarId then acc else acc.push d) #[]
      let tt := oneLineTac t
      let body := trimS (String.ofList (tt.toList.drop (firstWord tt).length))
      let whole := w == "rintro" || w == "choose" || w == "choose!"
      let (lhs, e) := if whole then (body, body) else if w == "rcases" then
          match body.splitOn " with " with
          | [e, p] => (trimS p, trimS e)
          | _ => ("", "")
        else match body.splitOn " := " with
          | p :: e :: es => (trimS p, trimS (" := ".intercalate (e :: es)))
          | _ => ("", "")
      if lhs.isEmpty || e.isEmpty then fail s!"`{w}` that does not read as `PAT := E` (`{trunc tt 60}`)"; return out
      -- `obtain PAT : T := E` states a new existence: a step of its own
      let mut pat := lhs
      let mut eT := ""
      let T? := if obtainStates it then some it[2][1] else if w == "have" then typeSpec? it else none
      if let some T := T? then
        let some p := afterAssign? it | fail s!"`{w}` without `:=`"; return out
        let p := if p.isOfKind `null && p.getNumArgs == 1 then p[0] else p
        let some ty ← elabTypeIn g T | fail s!"the type of an `obtain` does not elaborate (`{trunc tt 60}`)"; return out
        pat := trimS ((lhs.splitOn " : ").head!)
        let (pf, delta) ← stepProofV2 ref p gi.lctx ty col B sub
        let id ← pushStep ref { name := ← freshV2 ref "ex", lctx := gi.lctx, delta, type := ty, own? := some ("", oneLine (text T)), body := pf }
        ref.modify fun s => { s with nHoist := s.nHoist + 1 }
        eT := useOf id gi.lctx delta sub (← get).hidden
      else if whole then eT ← spliceV2 ref it B sub
      else
        let some p := if w == "rcases" then some it[1] else afterAssign? it | fail s!"`{w}` without `:=`"; return out
        eT ← spliceV2 ref p B sub
      let subNew := sub.filter fun (x, _) => !(fresh.any (·.userName.toString == x))
      let restItems := items.extract (i + 1) items.size
      let isOpen (s : Syntax) := let v := firstWord (text s); v == "intro" || v == "intros" || v == "rintro" || unpacks env.src s
      let isStep (s : Syntax) := contextWords.contains (firstWord (text s)) ||
        atHyp (ownText env.src s) || firstWord (text s) == "specialize"
      let nTac := (restItems.filter fun s => !isOpen s && !isStep s).size
      out := out.push (if whole then eT else s!"obtain {pat} := {oneLine eT}", col)
      -- one tactic after it, or `obtain rfl`, which is a `subst`: the rest stays here
      if nTac ≤ 1 || pat == "rfl" then
        sub := subNew
        i := i + 1; continue
      -- the rest of the proof becomes a step over what the `obtain` binds
      let delta' ← deltaOf g' B
      let rest ← leafV2 ref restItems B (dropNames sub gi'.lctx delta')
      if let some e := oneExact? rest then
        return out.push (substAll e (subNew.filter fun x => !(dropNames sub gi'.lctx delta').contains x), rest.back!.2)
      let id ← pushStep ref { name := ← freshV2 ref "h", lctx := gi'.lctx, delta := delta', type := gi'.type, body := rest }
      ref.modify fun s => { s with nArms := s.nArms + 1 }
      out := out.push (s!"exact {useOf id gi'.lctx delta' subNew (← get).hidden}", col)
      return out
    -- a step inside a leaf proof: hoisted
    if contextWords.contains w && g?.isSome then
      let g := g?.get!
      let gi ← info g
      let some (_, _, n) := env.first.get? g | fail s!"no goal after `{w}`"; return out
      let [g'] := newGoals n | fail s!"`{w}` without one goal after it"; return out
      let gi' ← info g'
      let fresh := gi'.lctx.foldl (fun acc d => if d.isImplementationDetail || gi.lctx.contains d.fvarId then acc else acc.push d) #[]
      if w == "let" || w == "set" || w == "letI" then
        -- what the defined term uses
        let seed := fresh.foldl (fun acc d => acc ++ (collectFVars {} d.type).fvarIds ++
          ((d.value?.map fun v => (collectFVars {} v).fvarIds).getD #[])) #[]
        let seed := seed.filter (gi.lctx.contains ·) ++ namedIn gi.lctx (oneLine t)
        -- local instances the term may use without naming them (`Finite ↑s` from a rewrite)
        let insts ← inMeta (withLCtx gi.lctx {} do
          gi.lctx.foldlM (init := #[]) fun acc d => do
            if d.isImplementationDetail || B.contains d.fvarId then return acc
            return if (← Meta.isClass? d.type).isSome then acc.push d.fvarId else acc)
        let seed := seed ++ insts
        let delta ← deltaSeed gi.lctx seed B
        if !delta.isEmpty then
          let tt := oneLineTac t
          let body := trimS (String.ofList (tt.toList.drop (firstWord tt).length))
          -- `let x : T := v` of something local: `v` is put in for `x` (rule 6)
          if (w == "let" || w == "letI" || w == "set") && !((tt.splitOn " with ").length > 1) then
            match body.splitOn " := " with
            | lhs :: rhs :: rest =>
              let rhs := " := ".intercalate (rhs :: rest)
              let x := trimS ((lhs.splitOn " : ").head!)
              let ty := (lhs.splitOn " : ").drop 1
              if x.isEmpty || (x.splitOn " ").length > 1 then
                fail s!"`{w}` with binders (`{trunc tt 60}`)"; return out
              let v := substAll (trimS rhs) sub
              let r := if ty.isEmpty then s!"({v})" else s!"({v} : {substAll (trimS (" : ".intercalate ty)) sub})"
              sub := (x, r) :: sub
              ref.modify fun s => { s with letVals := s.letVals.push r }
              i := i + 1; continue
            | _ => pure ()
          fail s!"`{w}` of something built inside a proof (`{trunc tt 60}`)"; return out
        -- the names it binds must be new at the top
        if fresh.any (fun d => d.userName.hasMacroScopes) then fail s!"`{w}` binds an inaccessible name"; return out
        let txt ← spliceV2 ref it B sub
        let ls := reindent txt col 0
        ref.modify fun s => { s with above := s.above.push (.text ls ls), nHoist := s.nHoist + 1 }
        -- what is defined at the top is in scope for the steps that follow
        B := fresh.foldl (fun B d => B.insert d.fvarId) B
        i := i + 1; continue
      -- have/replace: one new hypothesis
      let some d' := fresh.find? (fun d => !d.isImplementationDetail) | fail s!"`{w}` added nothing"; return out
      let (body, delta) ← match afterAssign? it with
        | some p => stepProofV2 ref p gi.lctx d'.type col B sub
        | none => do
          fail s!"`{w}` without `:=`"
          pure ((#[] : Array Piece), (#[] : Array FVarId))
      let nm ← freshV2 ref (if d'.userName.hasMacroScopes then "this" else d'.userName.toString) (own := true)
      let id ← pushStep ref
        { name := nm, lctx := gi.lctx, delta, type := d'.type, own? := haveStatement? env.src it, ownNames := haveBinders it, body }
      ref.modify fun s => { s with nHoist := s.nHoist + 1 }
      sub := (d'.userName.eraseMacroScopes.toString, useOf id gi.lctx delta sub (← get).hidden) :: sub
      -- a step that needs nothing from here is in scope for everything that follows
      if delta.isEmpty then
        B := B.insert d'.fvarId
        i := i + 1; continue
      -- the rest uses the step without naming it (`lia`, `grind`), or where a tactic needs a name:
      -- the rest becomes a step taking the step's instance as a hypothesis (SPEC §8, implicit uses)
      let restItems := items.extract (i + 1) items.size
      let restText := " ".intercalate (restItems.toList.map text)
      let hn := d'.userName.eraseMacroScopes.toString
      let unnamedUse ← if restItems.isEmpty || substId restText hn "\u0000" != restText then pure false
        else inMeta do
          let v ← instantiateMVars (mkMVar g')
          pure ((collectFVars {} v).fvarIds.contains d'.fvarId)
      let asRest := !restItems.isEmpty && !d'.userName.hasMacroScopes && (unnamedUse || needsName restText hn)
      if env.tidy && !asRest then modify fun s => { s with proved := s.proved.insert d'.fvarId delta }
      if asRest then
        let delta' ← deltaOf g' B (shadowOK := true)
        let subRest := sub.filter fun (x, _) => x != hn
        let rest ← leafV2 ref restItems B (dropNames subRest gi'.lctx delta')
        let id ← pushStep ref { name := ← freshV2 ref "h", lctx := gi'.lctx, delta := delta', type := gi'.type, body := rest }
        ref.modify fun s => { s with nArms := s.nArms + 1 }
        out := out.push (s!"exact {useOf id gi'.lctx delta' sub (← get).hidden}", col)
        return out
      i := i + 1; continue
    -- `t <;> rest` with a hypothesis rewrite in it: `t`, then `rest` on each goal, as bullets
    -- (a later pass puts those in shape)
    if it.getKind.toString.endsWith "tactic_<;>_»" && g?.isSome &&
        (atHyp (ownText env.src it) || ((oneLine (text it)).splitOn "<;> ·").length > 1) then
      let mut t1 := it
      while t1.getKind.toString.endsWith "tactic_<;>_»" do t1 := t1[0]
      let some (a1, b1) := rangeOf t1 | fail "`<;>` without a range"; return out
      let g := g?.get!
      let node := env.nodes.find? fun (x, y, ti) => x == a1 && y == b1 && ti.goalsBefore.head? == some g
      let some (_, _, n1) := node | fail "no node for the first tactic of `<;>`"; return out
      let k := (newGoals n1).length
      -- where the part after the first `<;>` starts (a bullet keeps its lines)
      let s0 := slice env.src b1 b
      let skipWs (k : Nat) : Nat := Id.run do
        let mut k := k
        while k < b && (String.Pos.Raw.get env.src ⟨k⟩).isWhitespace do k := k + 1
        return k
      let restStart := skipWs (b1 + ((s0.splitOn "<;>").head!).utf8ByteSize + 3)
      let restRaw := slice env.src restStart b
      let bullet := restRaw.startsWith "·"
      let restT := oneLine restRaw
      let tgts := (((restT.splitOn " at ").drop 1).map fun x => ((trimS x).splitOn " ").head!)
      if tgts.any (fun x => sub.any (·.1 == x)) then
        fail "`<;>` rewrites a hypothesis already renamed"; return out
      let t1T ← spliceV2 ref t1 B sub
      out := out.push (t1T, col)
      if bullet then
        for _ in [0:k] do out := out.push (substAll restRaw sub, colOf env.src restStart)
      else if k == 1 then out := out.push (substAll restT sub, col)
      else for _ in [0:k] do out := out.push ("· " ++ substAll restT sub, col)
      ref.modify fun s => { s with nArms := s.nArms + 1 }
      i := i + 1; continue
    -- a tactic that rewrites hypotheses and leaves the goal open: a step per hypothesis
    if !last && (atHyp (ownText env.src it) || w == "specialize") && g?.isSome then
      let g := g?.get!
      let gi ← info g
      let some (_, _, n) := env.first.get? g | fail "no node for a hypothesis rewrite"; return out
      let [g'] := newGoals n | fail s!"`{w} … at` without one goal after it"; return out
      let gi' ← info g'
      let pairs ← replacedHyps g g'
      if pairs.isEmpty then fail s!"`{trunc (oneLine t) 50}` changed no hypothesis"; return out
      let subBefore := sub
      let mut fromStep : Array (LocalDecl × LocalDecl × Array FVarId) := #[]
      let atPart := ((oneLine t).splitOn " at ").getLast!
      let tacHead := String.intercalate " at " (((oneLine t).splitOn " at ").dropLast)
      for (d, d') in pairs do
        let hn := d.userName.toString
        let seed := #[d.fvarId] ++ ((collectFVars {} d'.type).fvarIds.filter (gi.lctx.contains ·)) ++
          namedIn gi.lctx (if w == "specialize" then oneLine t else tacHead)
        let delta ← deltaSeed gi.lctx seed B
        let tacH := if w == "specialize" then oneLine t else tacHead ++ " at " ++ hn
        -- one tactic where one closes it, else the rewrite and `exact`
        let hdr := firstWord tacH
        let rest := String.ofList (tacH.toList.drop hdr.length)
        let rules := (rest.splitOn " at ").head!
        let cands := (if hdr == "specialize" then ["exact" ++ rest] else []) ++
          (if hdr == "push" || hdr == "push_neg" then [s!"exact not_le.1 {hn}", s!"exact not_lt.1 {hn}", s!"simpa using {hn}"] else []) ++
          (if hdr == "rw" || hdr == "rewrite" then [s!"rwa{rules} at {hn}"] else []) ++
          (if hdr == "simp" || hdr == "norm_num" || hdr == "field_simp" || hdr == "push_cast" then
            [s!"simpa{(rules.replace " only" " only")} using {hn}"] else []) ++
          (if hdr == "simp_rw" then [s!"simpa only{rules} using {hn}"] else []) ++
          -- one tactic, so the step's proof rewrites nothing while its goal is open
          [s!"{tacH} <;> exact {hn}"]
        let mut chosen := ""
        let mut lastErr := ""
        for c in cands do
          if chosen.isEmpty then
            let (ok, e) ← closes env.ctx gi.lctx d'.type ("(" ++ c ++ ")") env.heartbeats
            if ok then chosen := c else lastErr := e
        if chosen.isEmpty && (← IO.getEnv "PACLIB_HF_DEBUG").isSome then
          let fs := (collectFVars {} (← inMeta (instantiateMVars d'.type))).fvarIds
          IO.eprintln s!"[rewritten] {fs.map (·.name)} missing {(fs.filter (!gi.lctx.contains ·)).map (·.name)}; {d'.type}"
        if chosen.isEmpty then fail s!"no proof of the rewritten `{hn}` ({trunc lastErr 150})"; return out
        let body : Array Piece := #[(substAll chosen (dropNames sub gi.lctx delta), 0)]
        let id ← pushStep ref { name := ← freshV2 ref (hn ++ "'"), lctx := gi.lctx, delta, type := d'.type, body }
        ref.modify fun s => { s with nHyps := s.nHyps + 1 }
        sub := (hn, useOf id gi.lctx delta sub (← get).hidden) :: sub
        if delta.isEmpty && d.fvarId != d'.fvarId then B := B.insert d'.fvarId
        fromStep := fromStep.push (d, d', delta)
      -- the goal part stays
      let tgts := (trimS atPart).splitOn " "
      if tgts.contains "⊢" || (tgts.contains "*" && !(← inMeta (withLCtx gi.lctx #[] (do
          return (← instantiateMVars gi.type) == (← instantiateMVars gi'.type))))) then
        out := out.push (substAll tacHead subBefore, col)
      -- the rest uses a rewritten hypothesis without naming it (`lia`, `simp_all`, `assumption`):
      -- the rest becomes a step over the new context, applied to the renamed hypotheses
      let restItems := items.extract (i + 1) items.size
      let restText := " ".intercalate (restItems.toList.map fun s =>
        ((rangeOf s).map fun (x, y) => slice env.src x y).getD "")
      let unnamed := pairs.filter fun (d, _) => substId restText d.userName.toString "\u0000" == restText
      let used ← if unnamed.isEmpty || restItems.isEmpty then pure #[] else inMeta do
        let v ← instantiateMVars (mkMVar g')
        pure (collectFVars {} v).fvarIds
      let implicit := unnamed.any (fun (_, d') => used.contains d'.fvarId && !B.contains d'.fvarId) ||
        pairs.any (fun (d, d') => !B.contains d'.fvarId && needsName restText d.userName.toString)
      if env.tidy && !implicit then
        for (d, d', delta) in fromStep do
          if d.fvarId != d'.fvarId && !delta.isEmpty then modify fun s => { s with proved := s.proved.insert d'.fvarId delta }
      if implicit && !restItems.isEmpty then
        let delta' ← deltaOf g' B (shadowOK := true)
        let subRest := sub.filter fun (x, _) => !(pairs.any (·.1.userName.toString == x))
        let rest ← leafV2 ref restItems B (dropNames subRest gi'.lctx delta')
        let id ← pushStep ref { name := ← freshV2 ref "h", lctx := gi'.lctx, delta := delta', type := gi'.type, body := rest }
        ref.modify fun s => { s with nArms := s.nArms + 1 }
        out := out.push (s!"exact {useOf id gi'.lctx delta' sub (← get).hidden}", col)
        return out
      i := i + 1; continue
    -- `subst h` of a rewritten `h`: `obtain rfl` from the step instead (the same variable goes)
    if w == "subst" then
      let args := ((trimS (String.ofList (oneLine t |>.toList.drop 5))).splitOn " ").filter (· != "")
      if args.length == 1 && sub.any (·.1 == args.head!) then
        out := out.push (s!"obtain rfl := {substAll args.head! sub}", col)
        i := i + 1; continue
    -- the `exact` of an arm: what it builds inside becomes a step
    if arm && last && (armExact? env.src items).isSome then
      let mut e := it[1]
      if ((builtFacts? env.proofs e).getD #[]).size > 0 then
        -- `h.elim fun x hx => e` is `obtain ⟨x, hx⟩ := h; exact e`
        repeat
          let (some f, e') ← elimWitness? env.terms e | break
          if (builtFacts? env.proofs e').isNone then break
          let (h, pat) := f env.src
          out := out.push (s!"obtain {pat} := {oneLine (substAll h sub)}", col)
          e := e'
        if !(← pullBuilt ref e B sub col) then return #[]
        out := out.push ("exact " ++ (← spliceV2 ref e B sub), col)
        i := i + 1; continue
    -- anything else, with its arms, bullets and `by` blocks done
    let txt ← spliceV2 ref it B sub
    out := out.push (txt, col)
    i := i + 1
  return out

/-- The text of `it` with each arm, bullet and `by` block inside it put in shape, and the
substitution applied to the rest. -/
partial def spliceV2 (ref : IO.Ref V2) (it : Syntax) (B : Std.HashSet FVarId)
    (sub : List (String × String)) : M String := do
  let env ← read
  let some (a, b) := rangeOf it | return ""
  let isArm0 := ["·", ".", "case", "case'", "next"].contains (firstAtom it)
  let inner := it.getArgs.foldl (fun acc c => innerSeqs c isArm0 acc) #[]
  let mut reps : Array ((Nat × Nat) × String) := (← ref.get).pulled.filter fun ((x, y), _) => a ≤ x && y ≤ b
  for (sq, arm) in inner do
    let some (x, y) := rangeOf sq | continue
    if reps.any fun ((x', y'), _) => x' ≤ x && y ≤ y' then continue
    let items := if arm then insideExactBy (seqOf sq) else seqOf sq
    let ga? ← goalIn (x, y)
    -- what the arm's `rcases … with rfl` removed is not named any more
    let sub ← match ga? with
      | some ga => (do return refresh (← info ga).lctx sub) <|> pure sub
      | none => pure sub
    let c := colOf env.src x
    let text (s : Syntax) := ((rangeOf s).map fun (a, b) => slice env.src a b).getD ""
    -- an arm that is one `exact`, and so is what it becomes
    let good (ps : Array Piece) := match ps.back? with
      | some (t, _) => t == "rfl" || (t.startsWith "exact " && !usesInside t)
      | none => false
    let mut kept? : Option (Array Piece) := none
    if arm && ((armShape? env.src items).any (fun it => (builtFacts? env.proofs it[1]).isSome) || armDone env.src env.proofs items) then
      let (old, old') := (← ref.get, ← get)
      let ps ← leafV2 ref items B sub (arm := true)
      if good ps && (← get).fail.isNone then kept? := some ps
      else
        ref.set old
        set old'
    let body ← if let some ps := kept? then pure ps else if arm then do
        -- an arm or bullet that is more than an `exact`: a step for its goal
        match ga? with
        | none => fail "an arm without a goal"; pure #[]
        | some ga =>
          let gai ← info ga
          let delta ← deltaOf ga B
          let inside := dropNames sub gai.lctx delta
          let leaf ← leafV2 ref items B inside
          -- its own steps may leave one `exact`: then the arm is done
          let e? := do
            guard ((armExact? env.src items).any fun it => builtFacts? env.proofs it[1] == some #[])
            let e := substAll (← oneExact? leaf) (sub.filter (!inside.contains ·))
            guard (!usesInside e)
            return e
          if let some e := e? then
            pure #[(e, leaf.back!.2)]
          else
            let id ← pushStep ref { name := ← freshV2 ref "h", lctx := gai.lctx, delta, type := gai.type, body := leaf }
            ref.modify fun s => { s with nArms := s.nArms + 1 }
            pure #[("exact " ++ useOf id gai.lctx delta sub (← get).hidden, c)]
      else leafV2 ref items B sub
    -- a `by` block on one line stays on one line
    let short := !(slice env.src x y).contains '\n' && (body.all fun (t, _) => !t.contains '\n') && body.size ≤ (seqOf sq).size
    -- a longer one after `| c =>` starts on a new line
    let line := ((slice env.src 0 x).splitOn "\n").getLast!
    let lead := (line.toList.takeWhile (· == ' ')).length
    let onNew := !short && body.size > (seqOf sq).size && (trimS_ line).endsWith "=>"
    let c := if onNew then lead + 2 else c
    let ls := renderPieces body c
    let txt := match ls.toList with
      | [] => "skip"
      | l :: rest => if short then "; ".intercalate (body.toList.map (trimS ·.1)) else
        (if onNew then "\n" ++ String.ofList (List.replicate c ' ') else "") ++ "\n".intercalate (trimS l :: rest)
    reps := reps.push ((x, y), txt)
  -- splice, with the substitution applied between the replaced ranges
  let sorted := reps.qsort (fun p q => p.1.1 < q.1.1)
  let mut out := ""
  let mut pos := a
  for ((x, y), r) in sorted do
    if x < pos then continue
    let before := substAll (slice env.src pos x) sub
    -- `… := fun x hx => by exact e` is `… := fun x hx => e`
    let head := out ++ before
    let short := trimS_ head
    if env.tidy && r.startsWith "exact " && !r.startsWith "exact by" && (short == "by" || short.endsWith " by" || short.endsWith "(by" || short.endsWith "⟨by") &&
        StepText.opensTerm (String.ofList (short.toList.take (short.length - 2))) then
      out := String.ofList (short.toList.take (short.length - 2)) ++ String.ofList (r.toList.drop 6)
    else out := (if r.startsWith "\n" then trimS_ head else head) ++ r
    pos := y
  out := out ++ substAll (slice env.src pos b) sub
  return out

end

/-- `classical` for everything that is printed and read back: its instance is in no environment that Lean recorded. -/
def withClassical (ctx : ContextInfo) : IO ContextInfo := do
  let env ← ctx.runMetaM {} do
    modifyEnv Meta.instanceExtension.pushScope
    Meta.addInstance ``Classical.propDecidable .local 10
    getEnv
  return { ctx with env }

/-- A `let` name in a `simp [...]` list unfolded it, and its value needs no unfolding. -/
def dropLets (vals : Array String) (t : String) : String :=
  vals.foldl (fun l r => (((l.replace (", " ++ r ++ "]") "]").replace ("[" ++ r ++ ", ") "[").replace (", " ++ r ++ ",") ",").replace
    ("[" ++ r ++ "]") "") t

/-- The number of variables that `∀ x y (z : α), …` binds; `∀ x ∈ s, …` is not of this kind. -/
def forallBinders? (stx : Syntax) : Option Nat :=
  if stx.getKind != ``Lean.Parser.Term.forall then none else
    some <| stx[1].getArgs.foldl (fun n b => n + (if b.isIdent || b[1].getNumArgs == 0 then 1 else b[1].getNumArgs)) 0

/-- What a statement `∀ x, A → B` spells out: `A → B`, `A` and `B`. -/
partial def statementParts (text : Syntax → String) (lctx : LocalContext) (stx : Syntax) (type : Expr) : MetaM (Array Source) :=
  withLCtx lctx #[] do
    let type ← instantiateMVars type
    if let some n := forallBinders? stx then
      return ← forallBoundedTelescope type n fun xs T => do
        if xs.size != n then return #[]
        let l ← getLCtx
        return #[{ text := text stx[4], lctx := l, type := T }] ++ (← statementParts text l stx[4] T)
    if stx.getKind == ``Lean.Parser.Term.arrow then
      if let .forallE _ a b _ := type then
        if !b.hasLooseBVars then
          return #[{ text := text stx[0], lctx, type := a }, { text := text stx[2], lctx, type := b }] ++
            (← statementParts text lctx stx[0] a) ++ (← statementParts text lctx stx[2] b)
    return #[]

/-- What the file spells out: the theorem's statement and hypotheses, and those of the proof's `have`s. Longer ones first. -/
def sourcesOf (src : String) (nodes : Array (ContextInfo × Info)) (root : TacticInfo) (g0 : MVarId) : M (Array Source) := do
  let env ← read
  let some (ra, _) := rangeOf root.stx | return #[]
  let text (s : Syntax) := ((rangeOf s).map fun (a, b) => oneLine (slice src a b)).getD ""
  let mut out : Array Source := #[]
  let mut whole : Array (Source × Syntax) := #[]
  -- the hypotheses `(h : T)` that `lctx` has
  let binders (bs : Syntax) (lctx : LocalContext) : Array Source := Id.run do
    let mut out := #[]
    for b in bs.getArgs do
      if ![``Lean.Parser.Term.explicitBinder, ``Lean.Parser.Term.implicitBinder].contains b.getKind || b[2].getNumArgs < 2 then continue
      for x in b[1].getArgs do
        if let some d := lctx.findFromUserName? x.getId then out := out.push { text := text b[2][1], lctx, type := d.type }
    return out
  let gi ← info g0
  for (_, i) in nodes do
    let .ofCommandInfo ci := i | continue
    let some (a, b) := rangeOf ci.stx | continue
    if !(a ≤ ra && ra < b) then continue
    if let some d := (findNodes (fun s => s.getKind == ``Lean.Parser.Command.declSig) ci.stx)[0]? then
      out := out ++ binders d[0] gi.lctx
      if let some t := typeSpec? d[1] then
        out := out.push { text := text t, lctx := gi.lctx, type := gi.type }
        whole := whole.push (out.back!, t)
      break
  for (a, b, ti) in env.nodes do
    if firstAtom ti.stx != "have" then continue
    let some d := (findNodes (fun s => s.getKind == ``Lean.Parser.Term.letIdDecl) ti.stx)[0]? | continue
    let some t := typeSpec? d[2] | continue
    let some g ← goalIn (a, b) | continue
    let some (_, _, n) := env.first.get? g | continue
    let [g'] := newGoals n | continue
    -- a `have` of another `by` block of the same proof is not known here
    let some (gi, gi') ← (do return some (← info g, ← info g')) <|> pure none | continue
    let some x := gi'.lctx.foldl (fun acc x => if gi.lctx.contains x.fvarId then acc else some x) none | continue
    let some (lctx, type) ← inMeta (do
        try withLCtx gi.lctx #[] <| forallBoundedTelescope (← instantiateMVars x.type) (haveBinders ti.stx).length fun _ T => return some (← getLCtx, T)
        catch _ => return none) | continue
    out := out ++ binders d[1] lctx
    out := out.push { text := text t, lctx, type }
    whole := whole.push (out.back!, t)
  for (s, stx) in whole do
    out := out ++ (← inMeta (try statementParts text s.lctx stx s.type catch _ => pure #[]))
  let good ← out.filterM fun s => return !s.type.getAppFn.isFVar && (← readsAs env.ctx s.lctx s.text s.type)
  return good.qsort fun a b => a.text.length > b.text.length

/-- How a use of a step is written. -/
def callOf (built : Array StepText.Built) (id : Nat) (args : Array String) : String × Array String :=
  let b := built[id]!
  (b.name, (args.zipIdx.filter fun (_, k) => b.passes[k]?.getD true).map (·.1))

/-- Write the steps down, each in the first way that Lean accepts, and leave out the hypotheses that its proof does not need. The lines above the
`show`, the steps, and an error. -/
def writeSteps (src : String) (ctx : ContextInfo) (gi0 : GInfo) (srcs : Array Source) (st : V2) (top : Array String) (leaf : Array Piece) (giveAll plain : Bool)
    (heartbeats : Nat) : IO (Array String × Array StepText.Built × Option String) := do
  -- every use of a step
  let texts := st.steps.flatMap (·.body.map (·.1)) ++ (st.above.flatMap fun | .text ls _ => ls | _ => #[]) ++ leaf.map (·.1)
  let uses := usesIn ("\n".intercalate texts.toList)
  let mut lines : Array String := #[]
  let mut stubs := top
  let mut built : Array StepText.Built := #[]
  for x in st.above do
    match x with
    | .text ls ss =>
      lines := lines ++ StepText.foldLines (ls.map (resolve (callOf built))) src 2
      stubs := stubs ++ ss.map (resolve (callOf built))
    | .step id =>
      let s := st.steps[id]!
      let calls := (uses.filter (·.1 == id)).map (·.2)
      let body := s.body.map fun (t, c) => (resolve (callOf built) t, c)
      -- the proof's own `show`, when the step says the same
      let body ← match body[0]? with
        | some (t, _) => if body.size > 1 && firstWord t == "show" &&
            (← readsAs ctx s.lctx (trimS (String.ofList (t.toList.drop 4))) s.type) then pure (body.extract 1 body.size) else pure body
        | none => pure body
      let before := stubs
      -- the ways that may fail get less time than the last one
      let accepts (b : StepText.Built) (heartbeats : Nat := heartbeats / 4) : IO (Bool × String) :=
        closes ctx gi0.lctx gi0.type ("(\n" ++ "\n".intercalate ((before ++ b.lines).toList.map ("  " ++ ·)) ++ "\n  sorry)") heartbeats (stubs := true)
      let lets := s.delta.filter fun f => (s.lctx.get! f).isLet
      let ways : List StepText.Choice := if plain then [{ plain }] else
        (if lets.isEmpty then [] else [{ opened := .ofArray lets, giveAll }, { inlined := .ofArray lets, giveAll }]) ++ [{ giveAll }, { plain := true }]
      let mut best : Option (StepText.Choice × StepText.Built) := none
      let mut err := s!"the statement of the step `{s.name}` does not print"
      for c in ways do
        if best.isSome then break
        let some b ← StepText.build ctx srcs s c body calls | continue
        let (ok, e) ← if c.plain then accepts b heartbeats else accepts b
        if !ok && (← IO.getEnv "PACLIB_HF_DEBUG").isSome then
          IO.eprintln s!"[way] {"\n".intercalate b.lines.toList}\n[way] {trunc e 1500}"
        if ok then best := some (c, b) else err := s!"in the step `{s.name}`: {e}"
      let some (c0, b0) := best | return (lines, built, some err)
      let mut (c, b) := (c0, b0)
      -- hypotheses that its proof does not name: without all of them, or without one after the other
      if !c.plain then
        let text := "\n".intercalate (body.toList.map (·.1))
        let extra := (b.binders.filter fun x => (x.isProp || x.info == .instImplicit) && (x.name.isEmpty || !StepText.names text x.name)).map (·.fvar)
        let mut todo := (if extra.size > 1 then #[extra] else #[]) ++ extra.reverse.map (#[·])
        while !todo.isEmpty do
          let fs := todo[0]!
          todo := todo.extract 1 todo.size
          let c' := { c with drop := fs.foldl (·.insert ·) c.drop }
          let some b' ← StepText.build ctx srcs s c' body calls | continue
          if b'.binders.size ≥ b.binders.size then continue
          if (← accepts b').1 then
            c := c'; b := b'
            if fs.size > 1 then break
      built := built.push b
      lines := lines ++ StepText.foldLines b.lines src 2
      stubs := stubs ++ b.lines (stub := true)
  return (lines, built, none)

/-- The new proof of one theorem under the owner's procedure. -/
def oneTheoremV2 (src : String) (thm : Name) (nodes : Array (ContextInfo × Info))
    (rctx : ContextInfo) (root : TacticInfo) (heartbeats : Nat) : IO Json := do
  let mut ns : Array (Nat × Nat × TacticInfo) := #[]
  let mut first : Std.HashMap MVarId (Nat × Nat × TacticInfo) := {}
  for (c, i) in nodes do
    let .ofTacticInfo ti := i | continue
    if c.parentDecl? != some thm then continue
    let some (a, b) := rangeOf ti.stx | continue
    ns := ns.push (a, b, ti)
    if skipNode src ti then continue
    let some g := ti.goalsBefore.head? | continue
    if ti.goalsAfter.contains g then continue
    match first.get? g with
    | some (a', b', _) => if a < a' || (a == a' && b > b') then first := first.insert g (a, b, ti)
    | none => first := first.insert g (a, b, ti)
  let some g0 := root.goalsBefore.head? | return Json.mkObj [("theorem", toString thm), ("ok", false), ("why", "no goal")]
  let ctx := { rctx with mctx := root.mctxAfter }
  let mut taken : Std.HashSet String := {}
  let mut owners : Std.HashMap String (Std.HashSet FVarId) := {}
  for (g, _) in first do
    let lc ← try ctx.runMetaM {} (do return (← g.getDecl).lctx) catch _ => pure {}
    for d in lc do
      taken := taken.insert d.userName.toString
      owners := owners.insert d.userName.toString ((owners.getD d.userName.toString {}).insert d.fvarId)
  let once := owners.fold (fun s n fs => if fs.size == 1 then s.insert n else s) {}
  let classicalTop := ns.any fun (_, _, ti) => firstAtom ti.stx == "classical"
  let ctx ← if classicalTop then withClassical ctx else pure ctx
  let mut terms : Std.HashMap (Nat × Nat) (ContextInfo × TermInfo) := {}
  for (c, i) in nodes do
    let .ofTermInfo ti := i | continue
    let some r := rangeOf ti.stx | continue
    if !terms.contains r then terms := terms.insert r (c, ti)
  let proofs ← proofsIn nodes ((rangeOf root.stx).getD (0, 0))
  let env : Env := { src, ctx, first, nodes := ns, heartbeats, taken, once, terms, proofs }
  let ref ← IO.mkRef ({} : V2)
  let go : M Json := do
    let items := mainSeq root.stx
    let text (it : Syntax) := ((rangeOf it).map fun (a, b) => slice src a b).getD ""
    let mut B : Std.HashSet FVarId := (← info g0).lctx.foldl (fun s d => s.insert d.fvarId) {}
    let mut i := 0
    let mut gShow := g0
    -- the steps at the top stay where they are, their proofs put in shape
    while h : i < items.size do
      let it := items[i]
      let t := text it
      let w := firstWord t
      -- an `obtain` starts the proof of the goal, and the steps after it are hoisted above it
      if !isTopStep src it then break
      let some (a, b) := rangeOf it | break
      let some g ← goalIn (a, b) | break
      let some (_, _, n) := env.first.get? g | break
      let [g'] := newGoals n | break
      let col := colOf src a
      match afterAssign? it with
      | some p =>
        if p.getKind == ``Lean.Parser.Term.byTactic then
          let some (pa, _) := rangeOf p | break
          let sq := (findNodes (fun s => s.getKind == ``Lean.Parser.Tactic.tacticSeq1Indented ||
            s.getKind == ``Lean.Parser.Tactic.tacticSeqBracketed) p)[0]!
          let body ← leafV2 ref (seqOf sq) B []
          let hd := reindent (slice src a pa) col 0
          let hd := hd.modify (hd.size - 1) (trimS_ · ++ " ")
          let withEnd (e : String) := hd.modify (hd.size - 1) (· ++ e)
          -- one short tactic after the `by` stays there
          let ls := match body with
            | #[(t, _)] => if !(slice src pa b).contains '\n' && !t.contains '\n' then withEnd ("by " ++ t) else withEnd "by" ++ renderPieces body 2
            | _ => withEnd "by" ++ renderPieces body 2
          ref.modify fun s => { s with above := s.above.push (.text ls (withEnd "sorry")) }
        else
          let ls := reindent (← spliceV2 ref it B []) col 0
          ref.modify fun s => { s with above := s.above.push (.text ls ls) }
      | none =>
        let ls := reindent (← spliceV2 ref it B []) col 0
        ref.modify fun s => { s with above := s.above.push (.text ls ls) }
      B := (← info g').lctx.foldl (fun s d => s.insert d.fvarId) B
      gShow := g'
      i := i + 1
    if i == items.size then return Json.mkObj [("ok", false), ("why", "no proof of the goal")]
    -- the proof's own `show`, below an `obtain` or in its place, is kept as the `show` after the steps
    let mut leafItems := items.extract i items.size
    let mut ownShow : Option String := none
    if let some k := leafItems.findIdx? fun it => firstWord (text it) == "show" then
      let sh := leafItems[k]!
      let before := (leafItems.extract 0 k).all fun it => isTopStep src it || (unpacks src it && !((text it).splitOn "rfl").length > 1)
      if before && k + 1 < leafItems.size then
        ownShow := some (oneLine (text sh))
        leafItems := (leafItems.extract 0 k) ++ (leafItems.extract (k + 1) leafItems.size)
    if let some (a, b) := rangeOf items[i]! then
      if let some g ← goalIn (a, b) then gShow := g
    let leaf ← leafV2 ref leafItems B []
    if let some f := (← get).fail then return Json.mkObj [("ok", false), ("why", f)]
    let gsi ← info gShow
    let gi0 ← info g0
    let srcs ← sourcesOf src nodes root g0
    let goal? ← match ownShow with
      | some s => pure (some (trimS (String.ofList (s.toList.drop 4))))
      | none => stateText? ctx gsi.lctx srcs gsi.type
    let showL := (goal?.map fun t => StepText.header "show" #[] t "" 2).getD #[]
    let st ← ref.get
    let st := { st with
      steps := st.steps.map fun s => { s with body := s.body.map fun (t, c) => (dropLets st.letVals t, c) }
      above := st.above.map fun | .text ls ss => .text (ls.map (dropLets st.letVals)) (ss.map (dropLets st.letVals)) | x => x }
    let leaf := leaf.map fun (t, c) => (dropLets st.letVals t, c)
    let top := if classicalTop then #["classical"] else #[]
    let mut lines := #[]
    let mut ok := false
    let mut err := ""
    let mut body := ""
    for (giveAll, plain) in [(false, false), (true, false), (true, true)] do
      let (above, built, e) ← writeSteps src ctx gi0 srcs st top leaf giveAll plain heartbeats
      if let some e := e then err := e; lines := above; continue
      let mut leafLs := StepText.foldLines ((leaf.map fun (t, c) => (resolve (callOf built) t, c)) |> (renderPieces · 0)) src 2
      -- a tactic of the leaf may now close the goal early (a hoisted step found by `use`, `simp`,
      -- `assumption`): drop the leaf's last tactics while Lean says "No goals"
      repeat
        lines := top ++ above ++ showL ++ leafLs
        body := "\n".intercalate (lines.toList.map ("  " ++ ·))
        (ok, err) ← closes ctx gi0.lctx gi0.type ("(\n" ++ body ++ ")") heartbeats
        if ok || !((err.splitOn "No goals").length > 1) then break
        -- the start of the last top-level tactic of the leaf
        let starts := (List.range leafLs.size).filter fun k =>
          let l := leafLs[k]!
          !l.isEmpty && !l.startsWith " " && !l.startsWith "·" && !l.startsWith "|" && !l.startsWith "<;>"
        match starts.getLast? with
        | some k => if k == 0 then break else leafLs := leafLs.extract 0 k
        | none => break
      if ok then break
    if (← IO.getEnv "PACLIB_HF_DEBUG").isSome then IO.eprintln s!"[v2] {ok} {trunc err 300}\n{body}"
    let res := Json.mkObj [("ok", ok), ("lines", toJson lines), ("steps", toJson st.nSteps),
      ("arms", toJson st.nArms), ("hyps", toJson st.nHyps), ("hoisted", toJson st.nHoist)]
    return if ok then res else res.setObjVal! "why" (toJson ("check: " ++ err))
  let attempt (tidy : Bool) : IO Json := do
    ref.set {}
    let (j, _) ← try (go.run { env with tidy }).run {} catch ex => pure (Json.mkObj [("ok", false), ("why", "exception: " ++ trunc (toString ex) 300)], {})
    return j
  let j ← attempt true
  let j ← if j.getObjValD "ok" == Json.bool true then pure j else do
    if (← IO.getEnv "PACLIB_HF_DEBUG").isSome then IO.eprintln s!"[tidy] {(j.getObjValD "why").compress.take 300}"
    attempt false
  let r := (rangeOf root.stx).getD (0, 0)
  let items := mainSeq root.stx
  let col := match items[0]? >>= rangeOf with | some (a, _) => colOf src a | none => 2
  return j.setObjVal! "theorem" (toString thm) |>.setObjVal! "start" (toJson r.1)
    |>.setObjVal! "end" (toJson r.2) |>.setObjVal! "col" (toJson col)

/-- Elaborate a file, and call `k` on the tactic proof of each of its theorems (of those in `only`, if that is not empty). -/
def eachTheorem {α : Type} (path : System.FilePath) (module : Name) (opts : Options) (only : Std.HashSet String)
    (k : Name → Array (ContextInfo × Info) → ContextInfo → TacticInfo → IO α) : IO (Array α) := do
  let src ← IO.FS.readFile path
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
  let mut out : Array α := #[]
  repeat
    let envBefore := st.commandState.env
    let (done, st') ← (Frontend.processCommand { inputCtx }).run st
    st := st'
    let envAfter := st.commandState.env
    let newThms := envAfter.constants.map₂.foldl (init := #[]) fun acc n ci =>
      if ci matches .thmInfo _ && !n.isInternal && !envBefore.constants.map₂.contains n then
        acc.push n else acc
    let wanted := newThms.filter fun t => only.isEmpty || only.contains (toString t)
    if !wanted.isEmpty then
      let nodes ← collectNodes st.commandState.infoState.trees
      let n := indexNodes nodes
      for thm in wanted do
        let some (rctx, root) := n.roots.get? thm | continue
        out := out.push (← k thm nodes rctx root)
    st := { st with commandState := { st.commandState with infoState := { enabled := true }, messages := {} } }
    if done then break
  return out

def run (path : System.FilePath) (module : Name) (opts : Options) (only : Std.HashSet String)
    (heartbeats : Nat) : IO Json := do
  let t0 ← IO.monoMsNow
  let src ← IO.FS.readFile path
  let v2 := (← IO.getEnv "PACLIB_HF_V2").isSome
  let out ← eachTheorem path module opts only fun thm nodes rctx root => do
    let t1 ← IO.monoMsNow
    let j ← if v2 then oneTheoremV2 src thm nodes rctx root heartbeats else oneTheorem src thm nodes rctx root heartbeats
    IO.eprintln s!"{thm}: {j.getObjValD "ok"} {(j.getObjValD "why").compress.take 160} ({(← IO.monoMsNow) - t1} ms)"
    return j
  return Json.mkObj [("module", toString module), ("seconds", toJson (Float.ofNat ((← IO.monoMsNow) - t0) / 1000)),
    ("theorems", Json.arr out)]

end Paclib.HForm
