import Paclib.Tactic.Naming.Forms
import Paclib.Tactic.Naming.Table

/-!
# Naming, step 3: which name first

Each name gets a few *marks*: what form it has for this shape of statement, how long it is, how it ends, whether it says its
namespace twice. `Table.lean` gives a weight to each mark, and the name with the largest sum comes first. The weights are those with
which Mathlib's own names come out first most often; `scripts/naming/rank.py learn` finds them. A second set of weights, for marks that
begin with `$`, is what paclib's names add to that (SPEC §9.1): they say more of the statement than Mathlib's do.
-/

namespace Paclib.Naming

open Lean Meta

/-- The weight of each mark. -/
def weights : Std.HashMap String Float := Id.run do
  let mut m := {}
  for line in tableText.splitOn "\n" do
    let [w, ks] := line.splitOn "\t" | continue
    let v := (w.toInt?.getD 0)
    for k in ks.splitOn "|" do m := m.insert k (Float.ofInt v / 10)
  return m

/-- A form in four parts: its marker (`~`, `n:`, `c:`, `s:`, `r:`), what it hangs from (`.`, `P.`, `L.` or `-`), its core and its hypotheses. -/
def splitForm (form : String) : String × String × String × String :=
  let rec marker (fuel : Nat) (m f : String) : String × String :=
    match fuel, ["s:", "c:", "n:", "r:", "~"].find? (f.startsWith ·) with
    | k + 1, some p => marker k (m ++ p) (f.drop p.length).toString
    | _, _ => (m, f)
  let (m, f) := marker 5 "" form
  let (ns, f) := match ["P.", "L.", "."].find? (f.startsWith ·) with
    | some p => (p, (f.drop p.length).toString)
    | none => ("-", f)
  match f.splitOn "_of" with
  | [] | [_] => (m, ns, f, "")
  | core :: rest => (m, ns, core, "_of" ++ "_of".intercalate rest)

/-- The marks that the form of a name gets, for this shape of statement. The same as `form_marks` in `scripts/naming/rank.py`. -/
def formMarks (s : Shape) (form : String) : Array String :=
  let (m, ns, core, hyps) := splitForm form
  let law := if s.law == "-" then "-" else "law"
  let h := min s.hyps 1
  #[s!"B {form} {s.rel} {h} {s.law}", s!"C {form} {s.rel} {h} {s.dot} {law}",
    s!"c {ns}{core} {s.rel} {s.l} {s.r}", s!"cl {core} {s.rel} {s.law}",
    s!"o {ns} {hyps} {s.hyps} {s.dot} {s.rel}", s!"o2 {hyps} {s.hyps}",
    s!"m {m} {s.rel}", s!"m2 {m} {core}", s!"n {ns} {s.dot} {s.rel}"]

/-- Words that say how a name ends or begins. The same as `CLOSED` in `scripts/naming/rank.py`. -/
def closedWords : Std.HashSet String := .insertMany notationWords [
  "of", "const", "apply", "def", "congr", "self", "left", "right", "pos", "nonneg", "card", "sum", "prod", "univ", "fun", "id", "pi", "setOf"]

/-- The marks that the name itself gets. `space` is the namespace that the lemma is meant for, if that is known. The same as `name_marks` in
`scripts/naming/rank.py`. -/
def nameMarks (s : Shape) (space : Option Name) (ns : Option Name) (base : String) : Array String := Id.run do
  let ws := (base.splitOn "_").toArray
  let n := min ws.size 10
  let mut out := #[s!"w {n}", s!"w {n} {s.rel}", s!"L {min (base.length / 10) 6}"]
  let last := ws.back!
  if closedWords.contains last then out := out ++ #[s!"l {last}", s!"l {last} {s.rel}"]
  if closedWords.contains ws[0]! then out := out.push s!"i {ws[0]!}"
  out := out.push s!"k {min (ws.filter (· == "of")).size 3} {s.hyps}"
  if (ws.toList.zip ws.toList.tail).any fun (a, b) => a == b then out := out.push "dup"
  if let some j := ws.idxOf? "of" then
    if j > 0 && closedWords.contains ws[j - 1]! then out := out.push s!"bo {ws[j - 1]!}"
  -- what the name leaves out: words of the two sides, and hypotheses
  let own := match ns with
    | some (.str _ s) => #[decap s]
    | _ => #[]
  let j := (ws.idxOf? "of").getD ws.size
  let said := ws.extract 0 j ++ own
  let given := ws.extract (j + 1) ws.size ++ own
  let left (side : Array String) : Nat := Id.run do
    let mut seen : Array String := #[]
    for w in side do if !said.contains w && !seen.contains w then seen := seen.push w
    return min seen.size 3
  out := out ++ #[s!"xl {left s.lw} {s.rel}", s!"xr {left s.rw} {s.rel} {s.l}", s!"x {left s.lw} {left s.rw}"]
  let mut missing := 0
  for (kind, hw) in s.hw do
    if hw.any given.contains then out := out.push s!"hi {kind}"
    else
      out := out.push s!"ho {kind}"
      missing := missing + 1
  out := out.push s!"hn {min missing 3} {s.rel}"
  if s.cls != "" && given.contains s.cls then out := out.push s!"hc {s.cls}"
  let some space := space | return out
  let same := ns.any space.isSuffixOf && space != .anonymous
  out := out.push <| if ns.isSome then (if same then "h same" else "h diff") else if space == .anonymous then "h root" else "h none"
  if let .str _ l := space then
    let w := decap l
    if ws.contains w then out := out.push (if same then "h rep." else if ws[0]! == w then "h rep first" else "h rep")
  return out

/-- The marks that paclib weighs in its own way. -/
def houseMarks : List String := ["c", "cl", "o2", "w", "L", "l", "k", "m", "n", "bo", "i", "xl", "xr", "x", "hi", "ho", "hn", "hc"]

/-- The names a statement could have, best first, each once. A name that has several forms counts with all of them. With `house`, paclib's
own weights are added. -/
def rank (shape : Shape) (cands : Array Cand) (space : Option Name := none) (house : Bool := false) : Array (Cand × Float) := Id.run do
  let weigh (ks : Array String) : Float := ks.foldl (init := 0) fun t k =>
    let t := t + weights.getD k 0
    if house && houseMarks.contains (k.takeWhile (· != ' ')).toString then t + weights.getD ("$" ++ k) 0 else t
  let mut forms : Std.HashMap String Float := {}
  let mut at_ : Std.HashMap (Option Name × String) Nat := {}
  let mut out : Array (Cand × Float × Float) := #[]  -- the weight of the name, and the sum over its forms
  for c in cands do
    let f ← match forms[c.form]? with
      | some f => pure f
      | none => pure (weigh (formMarks shape c.form))
    forms := forms.insert c.form f
    match at_[(c.ns, c.base)]? with
    | some i => out := out.modify i fun (d, w, t) => (d, w, t + Float.exp f)
    | none =>
      at_ := at_.insert (c.ns, c.base) out.size
      out := out.push (c, weigh (nameMarks shape space c.ns c.base), Float.exp f)
  let scored := out.map fun (c, w, t) => (c, w + Float.log t)
  return (scored.zipIdx.qsort fun ((_, a), i) ((_, b), j) => a > b || (a == b && i < j)).map (·.1)

/-- Suggest names for a closed statement, best first. `space` is the namespace that the lemma is meant for, if that is known. -/
def suggest (type : Expr) (space : Option Name := none) (house : Bool := false) : MetaM (Array (Cand × Float)) := do
  let (shape, cands) ← formsOf (mkCtx (← getEnv)) type space
  return rank shape cands space house

/-! ## The name that paclib uses (SPEC §9.1) -/

/-- The most characters in the last part of a lemma's name. 96% of the names in Mathlib are within it. -/
def maxLemmaName : Nat := 40

/-- The most characters after `h_` in the name of a step. A step's name is repeated within a few lines. -/
def maxStepName : Nat := 30

/-- What the naming tool calls the lemma `n`, best first: the suggestions that are not too long and not taken, read in the namespace of `n`
if they say none. Taken means that another constant has the name, in paclib or, without the `Paclib` in front, in Mathlib or Lean: inside
`namespace Paclib` the new lemma would hide that one. At most `k` names. -/
def lemmaNames (n : Name) (type : Expr) (k : Nat) : MetaM (Array Name) := do
  let env ← getEnv
  let top := n.getRoot
  let mut out := #[]
  for (c, _) in ← suggest type (n.getPrefix.replacePrefix top .anonymous) (house := true) do
    if out.size ≥ k then break
    if c.base.length > maxLemmaName then continue
    let base := Name.str .anonymous c.base
    let m := match c.ns with
      | some p => if top.isPrefixOf p then p ++ base else top ++ p ++ base
      | none => n.getPrefix ++ base
    if !out.contains m && (m == n || !(env.contains m || env.contains (m.replacePrefix top .anonymous))) then out := out.push m
  return out

/-- The first of `lemmaNames`: the name that the lemma `n` gets. -/
def lemmaName? (n : Name) (type : Expr) : MetaM (Option Name) := return (← lemmaNames n type 1)[0]?

/-- What the naming tool calls a step that states `type`: `h_` and the first suggestion. Names that hang from a predicate
(`Continuous.mul`) are left out, because a step has no namespace. If `taken` has the name, the next suggestion is used. `none` if the first
suggestion is too long, or if the step is about a predicate that is itself a variable, for which the tool only knows `induction_on`: the step
then keeps the name it has. So does a step that states `x = y` for two variables, which the tool calls `ext`, and `…_def` is passed over: in Mathlib
those names say what kind of lemma it is, and a step is neither kind. -/
def stepName? (type : Expr) (taken : String → Bool) : MetaM (Option String) := do
  if ← forallTelescope type fun _ concl => return concl.consumeMData.getAppFn.isFVar then return none
  let cs := (← suggest type).filterMap fun (c, _) => if c.ns.isSome || c.base == "def" || c.base.endsWith "_def" then none else some c.base
  if cs[0]? == some "ext" then return none
  if (cs[0]?.map (·.length)).getD 0 > maxStepName then return none
  return cs.findSome? fun b => if b.length > maxStepName || taken ("h_" ++ b) then none else some ("h_" ++ b)

/-- The name of a step that proves the `goal` of the theorem under one or two hypotheses, as the cases of a proof do: only the hypotheses say
which case it is, so `(hu : ¬G.Reachable w u) : …` is `h_of_not_reachable`. -/
def caseName? (type goal : Expr) (taken : String → Bool) : MetaM (Option String) := do
  let ctx := mkCtx (← getEnv)
  forallTelescope type fun xs concl => do
    if (← instantiateMVars concl).consumeMData != (← instantiateMVars goal).consumeMData then return none
    let mut ws : Array String := #[]
    for x in xs do
      let t ← instantiateMVars (← inferType x)
      if (← isProp t) || (← isClass? t).isSome then ws := ws.push (join (hypWords ctx t))
    if ws.isEmpty || ws.size > 2 || ws.contains "" then return none
    let n := "of_" ++ "_of_".intercalate ws.toList
    return if n.length > maxStepName || taken ("h_" ++ n) then none else some ("h_" ++ n)

end Paclib.Naming
