import Paclib.Tactic.Naming.Words

/-!
# Naming, step 2: the names a statement could have

Mathlib does not always read the whole statement. `a + b = b + a` is `add_comm`, an equation is often
named after its left side only, and a hypothesis is added with `_of_` when the conclusion alone would
not tell two lemmas apart. This file lists the names that follow one of these habits. Each comes with
the habit's name (its *form*), so that the forms can be ranked by how often Mathlib uses them
(`Paclib.Tactic.Naming.Rank`).
-/

namespace Paclib.Naming

open Lean Meta

/-- A possible name, and the habit it follows. `ns` is the predicate it hangs from, as in
`Continuous.add`. -/
structure Cand where
  form : String
  ns : Option Name := none
  base : String
  deriving Inhabited, Repr, BEq

/-- What a statement looks like, for ranking the forms. From most to least important. -/
structure Shape where
  /-- the relation or kind of predicate in the conclusion; for an equation also whether its left side is
  a bundled function applied to something (`eq_apply`) or its right side a variable (`eq_atom`) -/
  rel : String
  /-- number of words on the left and on the right, at most 3 -/
  l : Nat
  r : Nat
  /-- number of hypotheses, at most 3 -/
  hyps : Nat
  /-- a hypothesis about a named predicate, and whether the conclusion is about the same one -/
  dot : Nat
  /-- the first law with its own name that applies (`comm`, `cancel_right`, …), or `-` -/
  law : String
  /-- the words of the left side, or of the whole conclusion if it is no relation, and the words of the right side -/
  lw : Array String := #[]
  rw : Array String := #[]
  /-- for each hypothesis what kind it is (`isUnit`, `ne_zero`, `∀ le`), and its words -/
  hw : Array (String × Array String) := #[]
  /-- the last type class that is a statement, such as `finite` for `[Finite α]`, or nothing -/
  cls : String := ""
  deriving Inhabited, Repr

def join (ws : Array String) : String :=
  "_".intercalate (ws.toList.filter (· != ""))

/-- What a hypothesis or conclusion says of each `x`, without `∀ x`. -/
def underForall : Expr → Expr
  | .forallE _ _ b _ => underForall b
  | .mdata _ e => underForall e
  | e => e

/-- The words of a hypothesis: `∀ x ∈ s, f x ≤ 1` is read `le_one`. -/
partial def hypWords (ctx : Ctx) (h : Expr) : Array String :=
  match h with
  | .forallE _ _ b _ => hypWords ctx b
  | .mdata _ e => hypWords ctx e
  | _ => if (h.isAppOfArity ``autoParam 2 || h.isAppOfArity ``optParam 2) then hypWords ctx (h.getArg! 0)
    else words ctx h

/-- The first words of a hypothesis, enough to tell which one it is: `IsUnit A.det` is read `isUnit`, and `f x = g x + 1` is read `eq`
after the words of `f x`. With `∀` in front, that is read too. -/
partial def hypHead (ctx : Ctx) (h : Expr) : Array String :=
  match h with
  | .forallE _ _ b _ => let w := hypHead ctx b; if w[0]? == some "forall" then w else #["forall"] ++ w
  | .mdata _ e => hypHead ctx e
  | _ =>
    if let some (c, w, x, y) := binop? ctx h then
      let xw := words ctx x
      let yw := words ctx y
      if c == ``Membership.mem then #[w] ++ yw.take 1
      else if yw.size > 1 || (xw == yw && !xw.isEmpty) then xw.push w else words ctx h
    else match h.getAppFn with
      | .const c _ => if c == ``Not || c == ``Exists then words ctx h else #[constWord ctx c h.getAppArgs]
      | _ => words ctx h

/-- What kind of hypothesis this is: its predicate (`isUnit`), or its relation with a right side of one word (`ne_zero`, `pos`, `mem`). `∀` in
front says that it holds for all of something. -/
partial def hypKind (ctx : Ctx) (h : Expr) : String :=
  match h with
  | .forallE _ _ b _ => let w := hypKind ctx b; if w.startsWith "∀" then w else "∀ " ++ w
  | .mdata _ e => hypKind ctx e
  | _ =>
    if let some (c, w, x, _) := binop? ctx h then
      let r := (words ctx h).drop (words ctx x).size
      if c != ``Membership.mem && r.size ≤ 2 && !r.isEmpty then join r else w
    else match h.getAppFn with
      | .const c _ => constWord ctx c h.getAppArgs
      | _ => "other"

/-- Is this `∃` or `∃!`? Its word and the statement under it. -/
def exists? (e : Expr) : Option (String × Expr) :=
  match e.consumeMData with
  | .app (.app (.const c _) _) (.lam _ _ b _) =>
    if c == ``Exists then some ("exists", b) else if c == `ExistsUnique then some ("existsUnique", b) else none
  | _ => none

/-- What stands under all the `∃` in front. -/
partial def underExists (e : Expr) : Expr :=
  match exists? e with
  | some (_, b) => underExists b
  | none => e.consumeMData

/-- The parts of `p ∧ q ∧ r`. -/
partial def conjuncts (e : Expr) : Array Expr :=
  let e := e.consumeMData
  if e.isAppOfArity ``And 2 then conjuncts (e.getArg! 0) ++ conjuncts (e.getArg! 1) else #[e]

/-- Is this the `x ∈ s` of `∃ x ∈ s, …`? -/
def isBound (e : Expr) : Bool := e.isAppOfArity ``Membership.mem 5 && (e.getArg! 4).isBVar

/-- Shorter ways to read a statement with a quantifier in front. `∃ x ∈ s, p x ∧ ∀ y, q x y` can be read without `mem`, with only its first or its
last part, and without the `forall`. `∀ x, p x → q x` can be read with only `p` or only `q`. -/
partial def quantified (ctx : Ctx) (e : Expr) : Array (String × Array String) := Id.run do
  let e := e.consumeMData
  if let some (w, _) := exists? e then
    let parts := conjuncts (underExists e)
    let mem := if parts.any isBound then #["mem"] else #[]
    let ps := parts.filter (!isBound ·)
    if ps.isEmpty then return #[]
    -- two parts that read the same are read once
    let once (ws : Array (Array String)) := ws.foldl (init := #[]) fun a w => if w.isEmpty || a.contains w then a else a.push w
    let full := once (ps.map (words ctx))
    let bare := once (ps.map (bareWords ctx))
    let both (ws : Array (Array String)) := ws.foldl (init := #[]) fun a b => if a.isEmpty then b else a.push "and" ++ b
    let mut out := #[]
    for (t, ws) in [("", full), ("bare_", bare)] do
      if ws.isEmpty then continue
      for (t', m) in [("", #[]), ("mem_", mem)] do
        if t' != "" && mem.isEmpty then continue
        out := out ++ #[(s!"ex_{t'}{t}all", #[w] ++ m ++ ws.flatten)]
        if ws.size > 1 then
          out := out ++ #[(s!"ex_{t'}{t}and", #[w] ++ m ++ both ws), (s!"ex_{t'}{t}first", #[w] ++ m ++ ws[0]!),
            (s!"ex_{t'}{t}last", #[w] ++ m ++ ws.back!)]
        if t' != "" then out := out.push (s!"ex_{t'}{t}mem_and", #[w] ++ (m.push "and") ++ both ws)
    return out
  if e.isForall then
    let (ps, c) := parts e
    let mut out := #[("fa_bare", bareWords ctx e), ("fa_last", #["forall"] ++ words ctx c)]
    if let some p := ps[0]? then out := out.push ("fa_first", #["forall"] ++ words ctx p)
    return out
  return #[]
where
  /-- The words without `∀`, `∃` and what bounds them. -/
  bareWords (ctx : Ctx) (e : Expr) : Array String := Id.run do
    let (_, c) := parts e
    let ps := (conjuncts (underExists c)).filter (!isBound ·)
    return ps.flatMap (words ctx)
  /-- The hypotheses and the conclusion of `∀ x, p x → q x`. -/
  parts : Expr → Array Expr × Expr
    | .forallE _ t b bi =>
      let (ps, c) := parts b
      (if b.hasLooseBVar 0 || bi.isInstImplicit || isBound t then ps else #[t] ++ ps, c)
    | .mdata _ e => parts e
    | e => (#[], e)

/-- Split a list of words at `w`. -/
def splitAt (w : String) (ws : Array String) : Array (Array String) :=
  ws.foldl (init := #[#[]]) fun acc x => if x == w then acc.push #[] else acc.modify (acc.size - 1) (·.push x)

/-- `f ≫ g ≫ h = f' ≫ h` with a variable `h` that was only added to make rewriting easier (Mathlib's
`reassoc`): the words of `f ≫ g`. -/
def reassoc? (ctx : Ctx) (x y : Expr) : Option (Array String) := do
  let rec last (e : Expr) (fuel : Nat) : Option Expr := do
    let (c, _, _, b) ← binop? ctx e
    guard (c == `CategoryTheory.CategoryStruct.comp)
    match fuel with
    | 0 => none
    | n + 1 => (last b n).orElse fun _ => some b
  let a ← last x 20
  guard (a.isFVar && (y == a || last y 20 == some a))
  let w := words ctx x
  guard (w.back? == some "comp")
  return w.pop

/-- For a function of two arguments, of which one says something and the other nothing: which one it is that does. -/
def side? (ctx : Ctx) (e : Expr) : Option String := do
  let #[a, b] := valueArgs ctx e | none
  match (words ctx a).isEmpty, (words ctx b).isEmpty with
  | false, true => return "left"
  | true, false => return "right"
  | _, _ => none

/-- Does `y` come from `x` by swapping two variables? -/
def isSwap (x y : Expr) : Bool := Id.run do
  if x == y then return false
  let xs := (collectFVars {} x).fvarIds
  for a in xs do
    for b in xs do
      if a != b && x.replaceFVars #[.fvar a, .fvar b] #[.fvar b, .fvar a] == y then return true
  return false

/-- Does one of the hypotheses say that things are equal, or hold together? Only then is the lemma an `ext` or a `congr`. -/
def saysEqual (hyps : Array Expr) : Bool :=
  hyps.any fun h => (h.find? fun e => e.isAppOfArity ``Eq 3 || e.isAppOfArity ``Iff 2 || e.isAppOf `Filter.EventuallyEq || e.isAppOf ``HEq).isSome

/-- Relations of order, for monotonicity. -/
def orderWords : List String := ["le", "subset", "lt", "ssubset"]

/-- Do two of these, such as `r a b` and `r b c`, meet in the middle? -/
def isChain (ctx : Ctx) (hs : Array Expr) : Bool :=
  let ends := hs.filterMap fun h => let a := valueArgs ctx h; if a.size ≥ 2 then some (a[a.size - 2]!, a.back!) else none
  ends.any fun (_, b) => ends.any fun (a, _) => a == b

/-- Is this `∀ x, p x → q x`? -/
partial def isStatementImp : Expr → Bool
  | .forallE _ _ b _ => if b.hasLooseBVar 0 then isStatementImp b else true
  | _ => false

/-- The laws with names of their own. `x` and `y` are the two sides of the conclusion, and `side` is their type. -/
def laws (ctx : Ctx) (c : Name) (rw : String) (side : Option Expr) (x y : Expr) (hyps : Array Expr) :
    Array (String × String) := Id.run do
  let mut out : Array (String × String) := #[]
  let bx := binop? ctx x
  let by' := binop? ctx y
  let xw := words ctx x
  let yw := words ctx y
  let sameOp (a b : Name × String × Expr × Expr) := a.1 == b.1 && a.2.1 == b.2.1
  if x == y && isAtom x then
    out := out ++ #[("refl", s!"{rw}_refl"), ("rfl", s!"{rw}_rfl")]
  if c == ``Eq then
    if let some w := reassoc? ctx x y then out := out.push ("reassoc", join (w.push "assoc"))
  if c == ``Eq || c == ``Iff then
    if let (some p@(_, w, a, b), some q@(_, _, a', b')) := (bx, by') then
      if sameOp p q then
        if a == b' && b == a' then out := out.push ("comm", s!"{w}_comm")
        if let some r@(_, _, a1, a2) := binop? ctx a then
          if sameOp p r then
            if let some s@(_, _, b1, b2) := binop? ctx b' then
              if sameOp p s && a1 == a' && a2 == b1 && b == b2 then out := out.push ("assoc", s!"{w}_assoc")
            if let some s@(_, _, b1, b2) := binop? ctx a' then
              if sameOp p s && a1 == b1 && a2 == b' && b == b2 then
                out := out.push ("right_comm", s!"{w}_right_comm")
        if let some r@(_, _, a1, a2) := binop? ctx b then
          if sameOp p r then
            if let some s@(_, _, b1, b2) := binop? ctx b' then
              if sameOp p s && a == b1 && a1 == a' && a2 == b2 then
                out := out.push ("left_comm", s!"{w}_left_comm")
    if out.isEmpty && !xw.isEmpty && xw.size ≤ 4 && xw == yw && isSwap x y then out := out.push ("swap_comm", join (xw.push "comm"))
    -- cancellation: `a + b - b = a`, `a * a⁻¹ = 1`
    if let some (_, w, a, b) := bx then
      if isAtom y || (numeral? y).any (· ≤ 1) then
        if let some (_, w1, a1, a2) := binop? ctx a then
          if y == a1 && b == a2 then out := out.push ("cancel_right", s!"{w1}_{w}_cancel_right")
          if y == a2 && b == a1 then out := out.push ("cancel_left", s!"{w1}_{w}_cancel_left")
        if let some (_, w1, b1, b2) := binop? ctx b then
          if y == b1 && a == b2 then out := out.push ("cancel_right", s!"{w}_{w1}_cancel_right")
          if y == b2 && a == b1 then out := out.push ("cancel_left", s!"{w}_{w1}_cancel_left")
        if ["add", "sub", "mul", "div", "smul"].contains w && (collectFVars {} a).fvarIds.any b.containsFVar then
          out := out.push ("cancel", join (xw.push "cancel"))
  -- the same operation or function on both sides: `a + b ≤ a + c`, `f a = f b`
  let sides (x y : Expr) : Option (String × String × String) := do
    let p@(_, w, a, b) ← binop? ctx x
    let q@(_, _, a', b') ← binop? ctx y
    guard (sameOp p q)
    if a == a' && b != b' then return (w, "left", "right")
    if b == b' && a != a' then return (w, "right", "left")
    none
  if let some (_, fixed, moved) := sides x y then
    let full := join (xw.push rw ++ yw)
    out := out ++ #[("full_moved", s!"{full}_{moved}"), ("full_fixed", s!"{full}_{fixed}")]
  if c == ``Iff then
    if let some (_, "eq", a, b) := bx then
      if isAtom a && isAtom b then out := out.push ("ext_iff", "ext_iff")
    if let some (_, rw', a, b) := binop? ctx x then
      if let some (w, fixed, moved) := sides a b then
        out := out ++ #[("iff_fixed", s!"{join xw}_iff_{fixed}"), ("iff_moved", s!"{join xw}_iff_{moved}"),
          ("cancel_iff_fixed", s!"{w}_{rw'}_{w}_{fixed}")]
        if rw' == "eq" then out := out ++ #[("side_inj", s!"{w}_{moved}_inj"), ("inj_side", s!"{w}_inj_{moved}")]
      if rw' == "eq" then
        let aw := words ctx a
        if aw == words ctx b then
          out := out ++ #[("inj", join (aw.push "inj")), ("inj_iff", join (aw.push "inj" |>.push "iff"))]
        else if let some w := aw[0]? then out := out.push ("inj", s!"{w}_inj")
      if (words ctx a)[0]? == (words ctx b)[0]? then
        if let some w := (words ctx a)[0]? then
          out := out.push ("rel_iff_rel", join (xw ++ #["iff"] ++ words ctx y))
          out := out.push ("head_rel_iff", s!"{w}_{rw'}_{w}_iff")
  -- a side of the relation is an operand of the other side: `a ≤ a ⊔ b`
  let operand (x y : Expr) : Option (String × String) := do
    let (_, _, a, b) ← binop? ctx y
    if a == x then return ("left", "right")
    if b == x then return ("right", "left")
    none
  if c != ``Iff then
    if let some (s, o) := (operand x y).orElse fun _ => operand y x then
      let full := join (xw.push rw ++ yw)
      out := out ++ #[("full_operand", s!"{full}_{s}"), ("full_other", s!"{full}_{o}"),
        ("self", join (#[rw, "self"] ++ yw)), ("lhs_self", join (xw ++ #[rw, "self"]))]
  -- monotonicity: `s ⊆ t → f s ⊆ f t`
  if orderWords.contains rw then
    if xw == yw && !xw.isEmpty && hyps.any fun h => (binop? ctx (underForall h)).any fun b => orderWords.contains b.2.1 then
      out := out ++ #[("mono", join (xw.push "mono")), ("head_mono", s!"{xw[0]!}_mono")]
  -- transitivity
  if isAtom x && isAtom y then
    let rels := hyps.filterMap fun h => (binop? ctx h).map (·.2.1)
    if rels.size ≥ 2 then
      out := out ++ #[("trans", join (#[rels[0]!, "trans"])),
        ("rel_of_rels", s!"{rw}_of_{"_of_".intercalate rels.toList}")]
    if c == ``Eq && x.isFVar && y.isFVar && saysEqual hyps then
      -- `algHom_ext`, by the type of the two sides
      if let some t := side then
        if let .const n _ := t.getAppFn then out := out.push ("type_ext", decap n.getString! ++ "_ext")
      out := out.push ("ext", "ext")
    if c == ``Eq && rels.size ≥ 2 then out := out.push ("antisymm", s!"{rels[0]!}_antisymm")
    for h in hyps do
      if let some (c', _, a, b) := binop? ctx h then
        if c' == c && a == y && b == x then out := out.push ("symm", s!"{rw}_symm")
  return out

/-- Words of notation, which are no name by themselves. -/
def notationWords : Std.HashSet String := .ofList [
  "add", "sub", "mul", "div", "mod", "pow", "sq", "smul", "nsmul", "zsmul", "zpow", "rpow", "neg",
  "inv", "eq", "ne", "iff", "le", "lt", "ge", "gt", "dvd", "mem", "notMem", "subset", "ssubset",
  "union", "inter", "sup", "inf", "max", "min", "and", "or", "not", "exists", "forall", "zero", "one",
  "two", "coe", "map", "comp", "true", "false"]

/-- The head predicate of a hypothesis, if it is a named one (`Continuous f`, not `a ≤ b`). -/
def predicate? (h : Expr) : Option Name :=
  match h.consumeMData.getAppFn with
  | .const c _ =>
    if infixConsts.contains c || relationConsts.contains c || [``Not, ``Exists, ``True, ``False].contains c
    then none else some c
  | _ => none

/-- The names in one reading (`ctx.short`). `cls` is the last type class that is a statement, if there is one. -/
def formsIn (ctx : Ctx) (hyps : Array Expr) (concl : Expr) (cls : Option Expr := none) : Shape × Array Cand := Id.run do
  let concl := concl.consumeMData
  let mut bases : Array (String × Array String) := #[]
  let mut shape : Shape := { rel := "other", l := 0, r := 0, hyps := min 3 hyps.size, dot := 0, law := "-" }
  let full := words ctx concl
  let mut named : Array (String × String) := #[]
  let cPred := predicate? concl
  if let some (c, w, x, y) := binop? ctx concl then
    let xw := words ctx x
    let yw := words ctx y
    shape := { shape with rel := w, l := min 3 xw.size, r := min 3 yw.size, lw := xw, rw := yw }
    if c == ``Eq || c == ``Iff || c == ``HEq then
      let app := (funLike? x).any fun (_, f, xs) => !xs.isEmpty && !(words ctx f).isEmpty
      if app then shape := { shape with rel := w ++ "_apply" }
      else if isAtom y then shape := { shape with rel := w ++ "_atom" }
      bases := bases ++ #[("full", full), ("lhs", xw), ("lhs_rel", xw.push w)]
      if xw.size > 1 then
        bases := bases ++ #[("head", xw.take 1), ("head_rel", #[xw[0]!, w]), ("head2", xw.take 2),
          ("head2_rel", (xw.take 2).push w)]
      if xw.size > 2 then
        bases := bases ++ #[("lhs_init", xw.pop), ("lhs_tail", xw.drop 1)]
      if isAtom y && (x.find? (· == y)).isSome then
        bases := bases ++ #[("lhs_rel_self", xw.push w |>.push "self"), ("lhs_self'", xw.push "self")]
      if let some (_, _, xs) := funLike? x then
        if xs.isEmpty then bases := bases.push ("coe_lhs", #["coe"] ++ xw)
      bases := bases.push ("lhs_def", xw.push "def")
      if !xw.isEmpty && xw[0]? == yw[0]? && (hyps.isEmpty || saysEqual hyps) then
        bases := bases ++ #[("head_congr", #[xw[0]!, "congr"]), ("lhs_congr", xw.push "congr")]
      bases := bases.push ("lhs_apply", xw.push "apply")
      if app then
        if let some (_, f, xs) := funLike? x then
          let fw := words ctx f
          if !fw.isEmpty then
            bases := bases ++ #[("fn_apply", fw.push "apply"), ("fn_apply_args", fw.push "apply" ++ xs.flatMap (words ctx))]
      if yw.size > 1 then bases := bases.push ("lhs_rel_head", xw.push w |>.push yw[0]!)
      if yw.size > 2 then bases := bases.push ("lhs_rel_head2", xw.push w ++ yw.take 2)
      if let #[a, b] := valueArgs ctx x then
        if a == b then bases := bases.push ("lhs_same", xw.push "self")
      if c == ``Iff then
        if let some (_, w', a, _) := binop? ctx x then
          bases := bases.push ("lhs_lhs_rel", words ctx a |>.push w')
          bases := bases.push ("lhs_lhs_rel_iff", words ctx a |>.push w' |>.push w)
          -- `mkQ_mem_span_iff`, the element first
          if let some (``Membership.mem, m, a, b) := binop? ctx x then
            let (a, b) := (words ctx a, words ctx b)
            if !a.isEmpty && !b.isEmpty then
              bases := bases ++ #[("lhs_elem", a.push m ++ b), ("lhs_elem_rel", a.push m ++ b.push w), ("elem_rel", a.push m |>.push w)]
        for (f, ws) in quantified ctx y do bases := bases.push ("lhs_rel_" ++ f, xw.push w ++ ws)
    else
      bases := bases ++ #[("full", full), ("lhs_rel", xw.push w), ("rel_rhs", #[w] ++ yw)]
      if xw.size > 1 then bases := bases.push ("head_rel", #[xw[0]!, w])
      if xw.size > 1 then bases := bases.push ("head_full", #[xw[0]!, w] ++ yw)
      if yw.size > 1 then bases := bases.push ("lhs_rel_head", xw.push w |>.push yw[0]!)
      if yw.size > 2 then bases := bases.push ("lhs_rel_head2", xw.push w ++ yw.take 2)
    -- `gcd_zero_left`: which of two arguments is not a variable
    if c == ``Membership.mem then bases := bases.push ("elem_mem", xw.push w ++ yw)
    if let .const n _ := x.getAppFn then
      -- an entry of a matrix, or a value of a function that is not bundled
      if !xw.isEmpty && x.getAppNumArgs > (explicitMask ctx n).size then
        bases := bases ++ #[("value_full", xw.push "apply" |>.push w |>.append yw), ("value_rel", xw.push "apply" |>.push w)]
    if let some s := side? ctx x then bases := bases.push ("lhs_side", xw.push s)
    named := laws ctx c w (if c == ``Eq then some (concl.getArg! 0) else none) x y hyps
  else if concl.isAppOf ``Exists then
    shape := { shape with rel := "exists", l := min 3 (full.size - 1) }
    bases := bases ++ #[("full", full), ("head", #["exists"]), ("head2", full.take 2), ("head3", full.take 3)]
    -- `∃ x, p x ∧ q x`: only `p` or `q`, or both without `and`
    let parts := splitAt "and" (full.drop 1)
    if parts.size > 1 then
      bases := bases ++ #[("ex_first", #["exists"] ++ parts[0]!), ("ex_last", #["exists"] ++ parts.back!),
        ("ex_no_and", #["exists"] ++ parts.flatten), ("ex_two", #["exists"] ++ (parts.take 2).flatten)]
    bases := bases ++ quantified ctx concl
  else if let some p := cPred then
    if concl.getAppArgs.any fun e => e matches .lam .. then
      if full.size > 1 then named := named.push ("fun", "fun_" ++ join (full.erase (constWord ctx p concl.getAppArgs)))
    let suff := suffixPredicates.contains p
    let w := constWord ctx p concl.getAppArgs
    let args := if suff then full.pop else full.eraseIdxIfInBounds 0
    shape := { shape with rel := if suff then "suffix" else "pred", l := min 3 args.size }
    bases := bases ++ #[("full", full), ("args", args), ("pred", #[w]), ("args_pred", args.push w),
      ("pred_arg", #[w] ++ args.take 1)]
    -- `IsLowerSet.mul_right`: which side of an operation the hypothesis is about
    if let #[h] := hyps.filter fun h => predicate? (underForall h) == some p then
      let vars := (collectFVars {} h).fvarIds
      for a in valueArgs ctx concl do
        if let some (_, _, x, y) := binop? ctx a then
          for (v, w) in [(x, "left"), (y, "right")] do
            if v.isFVar then bases := bases.push (if vars.contains v.fvarId! then "args_side" else "args_other", args.push w)
    if concl.getAppArgs.size ≥ 2 then
      let a := concl.getAppArgs
      if hyps.isEmpty && a[a.size - 1]! == a[a.size - 2]! then named := named ++ #[("refl", "refl"), ("rfl", "rfl")]
  else
    shape := { shape with rel := if concl.getAppFn.isFVar then "motive" else full.getD 0 "other", l := min 3 full.size }
    bases := bases.push ("full", full)
    if concl.getAppFn.isFVar then
      named := #[("induction_on", "induction_on"), ("induction", "induction"), ("rec", "rec"), ("cases", "cases")]
  if (binop? ctx concl).isNone then shape := { shape with lw := full }
  shape := { shape with law := (named[0]?.map (·.1)).getD "-", hw := hyps.map fun h => (hypKind ctx h, hypWords ctx h) }
  if let some c := cls then shape := { shape with cls := hypKind ctx c }
  let plain := bases.map fun (f, ws) => (f, join ws)
  let all := named ++ plain
  let hw := hyps.map (hypWords ctx)
  let hh := hyps.map (hypHead ctx)
  let mut out : Array Cand := #[]
  let ofs : Array (String × Array (Array String)) :=
    if hyps.isEmpty then #[]
    else if hyps.size == 1 then #[("_of", hw)]
    else #[("_of", hw), ("_of_first", hw.take 1), ("_of_last", hw.drop (hw.size - 1))]
  -- the same with the short reading of the hypotheses
  let ofs := if hh == hw then ofs else ofs ++
    if hyps.size == 1 then #[("_ofh", hh)]
    else #[("_ofh", hh), ("_ofh_first", hh.take 1), ("_ofh_last", hh.drop (hh.size - 1))]
  let ofs := if hyps.size < 3 then ofs else ofs ++ #[("_of_mid", hw.extract 1 2), ("_of_init", hw.take 2), ("_of_tail", hw.drop (hw.size - 2))]
  let ofs := if shape.cls == "" || !hyps.isEmpty then ofs else ofs.push ("_of_cls", #[#[shape.cls]])
  let withHyps (ofs : Array (String × Array (Array String))) (f b : String) : Array (String × String) :=
    ofs.filterMap fun (o, hs) =>
      let hs := (hs.map join).filter (· != "")
      if hs.isEmpty then none else some (f ++ o, "_of_".intercalate ((if b == "" then [] else [b]) ++ hs.toList))
  for (f, b) in all do
    if b != "" then out := out.push { form := f, base := b }
    if !(f == "comm" || f == "assoc") then
      for (f', b') in withHyps ofs f b do out := out.push { form := f', base := b' }
  -- names that hang from the first hypothesis with a named predicate
  let direct := hyps.findIdx? (predicate? · |>.isSome)
  if let some i := direct <|> hyps.findIdx? fun h => (predicate? (underForall h)).isSome then
    let hyp := underForall hyps[i]!
    let p := (predicate? hyp).get!
    let pw := constWord ctx p hyp.getAppArgs
    let same := cPred == some p
    shape := { shape with dot := (if same then 2 else 1) + (if direct.isSome then 0 else 2) }
    let rest := hw.eraseIdxIfInBounds i
    let restH := hh.eraseIdxIfInBounds i
    let dotOfs := if rest.isEmpty then #[] else if rest == restH then #[("_of", rest)] else #[("_of", rest), ("_ofh", restH)]
    let dotOfs := if rest.size < 2 then dotOfs else dotOfs ++ #[("_of_first", rest.take 1), ("_of_last", rest.drop (rest.size - 1))]
    -- drop the predicate's own word: `Continuous.add`, not `Continuous.continuous_add`
    let mut dotted : Array (String × String) := #[]
    for (f, ws) in bases do
      dotted := dotted.push (f, join ws)
      if ws.contains pw then dotted := dotted.push (f ++ "_drop", join (ws.erase pw))
    dotted := dotted ++ named
    if same then
      -- each only if the hypotheses fit it
      if isSwap hyp (underForall concl) then dotted := dotted.push ("symm", "symm")
      if isChain ctx <| (hyps.map underForall).filter (predicate? · == some p) then dotted := dotted.push ("trans", "trans")
      if saysEqual hyps then dotted := dotted.push ("congr", "congr")
      let orders (h : Expr) : Bool := (binop? ctx (underForall h)).any (fun b => orderWords.contains b.2.1) ||
        (underForall h).isAppOf `Filter.EventuallyLE || h.isForall && isStatementImp h
      if hyps.any orders then dotted := dotted.push ("mono", "mono")
    for (f, b) in dotted do
      if b == "" then continue
      out := out.push { form := "." ++ f, ns := p, base := b }
      if rest.size > 0 then
        for (f', b') in withHyps dotOfs f b do
          out := out.push { form := "." ++ f', ns := p, base := b' }
  -- names that hang from the conclusion's predicate: `Continuous.of_discrete`
  if let some p := cPred then
    let hs := (hw.map join).filter (· != "")
    let hs' := hs.filter (· != constWord ctx p concl.getAppArgs)
    if !hs.isEmpty then out := out.push { form := "P.of", ns := p, base := "of_" ++ "_of_".intercalate hs.toList }
    if !hs'.isEmpty && hs' != hs then
      out := out.push { form := "P.of_other", ns := p, base := "of_" ++ "_of_".intercalate hs'.toList }
    if hs.size > 1 then out := out.push { form := "P.of_first", ns := p, base := "of_" ++ hs[0]! }
    out := out ++ named.map fun (f, b) => { form := "P." ++ f, ns := p, base := b }
    -- `Primrec.neg` for `Primrec fun a => -a`
    let args := join (if suffixPredicates.contains p then full.pop else full.eraseIdxIfInBounds 0)
    if args != "" then
      out := out.push { form := "P.args", ns := p, base := args }
      for (f, b) in withHyps ofs "args" args do out := out.push { form := "P." ++ f, ns := p, base := b }
  -- `MeromorphicAt.inv_iff`, `SimpleGraph.sup_adj`: an equivalence about one predicate
  if concl.isAppOfArity ``Iff 2 then
    let x := (concl.getArg! 0).consumeMData
    if let some p := predicate? x then
      let w := constWord ctx p x.getAppArgs
      let args := (words ctx x).erase w
      if !args.isEmpty then
        out := out ++ #[{ form := "L.args_iff", ns := p, base := join (args.push "iff") },
          { form := "args_pred", base := join (args.push w) },
          { form := "args_pred_iff", base := join (args.push w |>.push "iff") }]
  -- `add` or `lt` alone says too little
  out := out.filter fun c => c.ns.isSome || c.base.contains '_' || !notationWords.contains c.base
  -- the same name can come from several forms: keep them all, the ranking decides
  return (shape, out)

/-- All the names, in no particular order, and the statement's shape. The statement is given by its
hypotheses and its conclusion. The names that only the short reading gives have `~` before their form. In the namespace of a kind of
number, that kind's cast is read `cast`: `Nat.cast_add`; the names with `natCast` then have `n:` before their form. `c:` marks `card` for `Nat.card`,
which also is `natCard`, and `s:` marks `succ` for `+ 1`. `r:` marks a name without the word that its namespace already says:
`PrimeSpectrum.connectedSpace_iff`, not `PrimeSpectrum.connectedSpace_primeSpectrum_iff`. -/
def forms (ctx : Ctx) (hyps : Array Expr) (concl : Expr) (space : Option Name := none) (cls : Option Expr := none) :
    Shape × Array Cand := Id.run do
  let (shape, long) := formsIn { ctx with short := false } hyps concl cls
  let (_, short) := formsIn { ctx with short := true } hyps concl cls
  let seen : Std.HashSet (Option Name × String) := .ofArray (long.map fun c => (c.ns, c.base))
  let out := long ++ (short.filter fun c => !seen.contains (c.ns, c.base)).map fun c => { c with form := "~" ++ c.form }
  let plain (w : String) : String := match w, space with
    | "natCast", some ``Nat | "intCast", some ``Int | "ratCast", some `Rat => "cast"
    | "natCard", some ``Nat => "card"
    | _, _ => w
  let own := match space with
    | some (.str _ s) => decap s
    | _ => ""
  let out := out ++ out.filterMap fun c =>
    let ws := c.base.splitOn "_"
    if c.ns.isSome || own == "" || !ws.contains own then none
    else
      let ws := ws.erase own
      if ws.length < 2 then none else some { c with form := "r:" ++ c.form, base := "_".intercalate ws }
  return (shape, out.flatMap fun c =>
    let ws := c.base.splitOn "_"
    let out := if ws.any fun w => plain w != w then
        #[{ c with base := "_".intercalate (ws.map plain) }, { c with form := "n:" ++ c.form }]
      else if ws.contains "natCard" then #[c, { c with form := "c:" ++ c.form, base := c.base.replace "natCard" "card" }]
      else #[c]
    -- `sum_univ_succ`, about `n + 1`
    out ++ (out.map fun c => { c with form := "s:" ++ c.form, base := "_".intercalate (succ (c.base.splitOn "_")) }).filter fun c' =>
      out.all (·.base != c'.base))
where
  /-- Read `add_one` as `succ` everywhere. -/
  succ : List String → List String
    | "add" :: "one" :: r => "succ" :: succ r
    | w :: r => w :: succ r
    | [] => []

/-- Does the equation or equivalence `concl` hold by definition? Only then may it be called `…_def`. If Lean cannot tell quickly, or
does not show the definition, the answer is yes. -/
def isDefinition (concl : Expr) : MetaM Bool := do
  let c := concl.consumeMData
  unless c.isAppOfArity ``Eq 3 || c.isAppOfArity ``Iff 2 do return false
  let x := c.appFn!.appArg!
  if let .const n _ := x.getAppFn then
    if (← getConstInfo n).value?.isNone && !(← getEnv).isProjectionFn n then return true
  tryCatchRuntimeEx
    (withCurrHeartbeats <| withTheReader Core.Context (fun c => { c with maxHeartbeats := 2000 * 1000 }) <|
      withoutModifyingState <| isDefEq x c.appArg!)
    fun _ => return true

/-- Split a closed statement into its hypotheses (the arguments that are proofs, without instances) and
its conclusion, and list its names. `space` is the namespace that the lemma is meant for, if that is known. -/
def formsOf (ctx : Ctx) (type : Expr) (space : Option Name := none) : MetaM (Shape × Array Cand) :=
  forallTelescope type fun xs concl => do
    let mut hyps := #[]
    let mut types := ctx.types
    let mut cls := none
    for x in xs do
      let d ← x.fvarId!.getDecl
      if ← forallTelescope d.type fun _ t => return t.isSort && !t.isProp then types := types.insert x.fvarId!
      let t ← instantiateMVars d.type
      if d.binderInfo.isInstImplicit then
        if ← isProp t then cls := some t
        continue
      if ← isProp t then hyps := hyps.push t
    let (shape, out) := forms { ctx with types } hyps concl space cls
    let isDef (c : Cand) := (c.form.splitOn "lhs_def").length > 1
    if shape.l > 2 || !out.any isDef then return (shape, out.filter (!isDef ·))
    return (shape, if ← isDefinition concl then out else out.filter (!isDef ·))

end Paclib.Naming
