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
  deriving Inhabited, Repr

def join (ws : Array String) : String :=
  "_".intercalate (ws.toList.filter (· != ""))

/-- The words of a hypothesis: `∀ x ∈ s, f x ≤ 1` is read `le_one`. -/
partial def hypWords (ctx : Ctx) (h : Expr) : Array String :=
  match h with
  | .forallE _ _ b _ => hypWords ctx b
  | .mdata _ e => hypWords ctx e
  | _ => if (h.isAppOfArity ``autoParam 2 || h.isAppOfArity ``optParam 2) then hypWords ctx (h.getArg! 0)
    else words ctx h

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

/-- The laws with names of their own. `lhs` and `rhs` are the two sides of the conclusion. -/
def laws (ctx : Ctx) (c : Name) (rw : String) (x y : Expr) (hyps : Array Expr) :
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
    -- cancellation: `a + b - b = a`, `a * a⁻¹ = 1`
    if let some (_, w, a, b) := bx then
      if isAtom y || (numeral? y).any (· ≤ 1) then
        if let some (_, w1, a1, a2) := binop? ctx a then
          if y == a1 && b == a2 then out := out.push ("cancel_right", s!"{w1}_{w}_cancel_right")
          if y == a2 && b == a1 then out := out.push ("cancel_left", s!"{w1}_{w}_cancel_left")
        if let some (_, w1, b1, b2) := binop? ctx b then
          if y == b1 && a == b2 then out := out.push ("cancel_right", s!"{w}_{w1}_cancel_right")
          if y == b2 && a == b1 then out := out.push ("cancel_left", s!"{w}_{w1}_cancel_left")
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
  if rw == "le" || rw == "subset" || rw == "lt" then
    if xw == yw && !xw.isEmpty && hyps.any fun h => (binop? ctx h).any (·.2.1 == rw) then
      out := out ++ #[("mono", join (xw.push "mono")), ("head_mono", s!"{xw[0]!}_mono")]
  -- transitivity
  if isAtom x && isAtom y then
    let rels := hyps.filterMap fun h => (binop? ctx h).map (·.2.1)
    if rels.size ≥ 2 then
      out := out ++ #[("trans", join (#[rels[0]!, "trans"])),
        ("rel_of_rels", s!"{rw}_of_{"_of_".intercalate rels.toList}")]
    if c == ``Eq then out := out ++ #[("ext", "ext"), ("antisymm", s!"{rels.getD 0 "eq"}_antisymm")]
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

/-- All the names, in no particular order, and the statement's shape. The statement is given by its
hypotheses and its conclusion. -/
def forms (ctx : Ctx) (hyps : Array Expr) (concl : Expr) : Shape × Array Cand := Id.run do
  let concl := concl.consumeMData
  let mut bases : Array (String × Array String) := #[]
  let mut shape : Shape := { rel := "other", l := 0, r := 0, hyps := min 3 hyps.size, dot := 0, law := "-" }
  let full := words ctx concl
  let mut named : Array (String × String) := #[]
  let cPred := predicate? concl
  if let some (c, w, x, y) := binop? ctx concl then
    let xw := words ctx x
    let yw := words ctx y
    shape := { shape with rel := w, l := min 3 xw.size, r := min 3 yw.size }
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
      if !xw.isEmpty && xw[0]? == yw[0]? then
        bases := bases ++ #[("head_congr", #[xw[0]!, "congr"]), ("lhs_congr", xw.push "congr")]
      bases := bases.push ("lhs_apply", xw.push "apply")
      if app then
        if let some (_, f, xs) := funLike? x then
          let fw := words ctx f
          if !fw.isEmpty then
            bases := bases ++ #[("fn_apply", fw.push "apply"), ("fn_apply_args", fw.push "apply" ++ xs.flatMap (words ctx))]
      if yw.size > 1 then bases := bases.push ("lhs_rel_head", xw.push w |>.push yw[0]!)
      if c == ``Iff then
        if let some (_, w', a, _) := binop? ctx x then
          bases := bases.push ("lhs_lhs_rel", words ctx a |>.push w')
          bases := bases.push ("lhs_lhs_rel_iff", words ctx a |>.push w' |>.push w)
    else
      bases := bases ++ #[("full", full), ("lhs_rel", xw.push w), ("rel_rhs", #[w] ++ yw)]
      if xw.size > 1 then bases := bases.push ("head_rel", #[xw[0]!, w])
      if xw.size > 1 then bases := bases.push ("head_full", #[xw[0]!, w] ++ yw)
    named := laws ctx c w x y hyps
  else if concl.isAppOf ``Exists then
    shape := { shape with rel := "exists", l := min 3 (full.size - 1) }
    bases := bases ++ #[("full", full), ("head", #["exists"]), ("head2", full.take 2), ("head3", full.take 3)]
  else if let some p := cPred then
    if let some (.lam _ _ b _) := concl.getAppArgs.back? then
      if (binop? ctx b).isSome then named := named.push ("fun", "fun_" ++ join (full.erase (constWord ctx p concl.getAppArgs)))
    let suff := suffixPredicates.contains p
    let w := constWord ctx p concl.getAppArgs
    let args := if suff then full.pop else full.eraseIdxIfInBounds 0
    shape := { shape with rel := if suff then "suffix" else "pred", l := min 3 args.size }
    bases := bases ++ #[("full", full), ("args", args), ("pred", #[w]), ("args_pred", args.push w),
      ("pred_arg", #[w] ++ args.take 1)]
    if concl.getAppArgs.size ≥ 2 then
      let a := concl.getAppArgs
      if a[a.size - 1]! == a[a.size - 2]! then named := named ++ #[("refl", "refl"), ("rfl", "rfl")]
  else
    shape := { shape with rel := if concl.getAppFn.isFVar then "motive" else full.getD 0 "other", l := min 3 full.size }
    bases := bases.push ("full", full)
    if concl.getAppFn.isFVar then
      named := #[("induction_on", "induction_on"), ("induction", "induction"), ("rec", "rec"), ("cases", "cases")]
  shape := { shape with law := (named[0]?.map (·.1)).getD "-" }
  let plain := bases.map fun (f, ws) => (f, join ws)
  let all := named ++ plain
  let hw := hyps.map (hypWords ctx)
  let mut out : Array Cand := #[]
  let ofs : Array (String × Array (Array String)) :=
    if hyps.isEmpty then #[]
    else if hyps.size == 1 then #[("_of", hw)]
    else #[("_of", hw), ("_of_first", hw.take 1), ("_of_last", hw.drop (hw.size - 1))]
  let withHyps (ofs : Array (String × Array (Array String))) (f b : String) : Array (String × String) :=
    ofs.filterMap fun (o, hs) =>
      let hs := (hs.map join).filter (· != "")
      if hs.isEmpty then none else some (f ++ o, "_of_".intercalate ((if b == "" then [] else [b]) ++ hs.toList))
  for (f, b) in all do
    if b != "" then out := out.push { form := f, base := b }
    if !(f == "comm" || f == "assoc") then
      for (f', b') in withHyps ofs f b do out := out.push { form := f', base := b' }
  -- names that hang from the first hypothesis with a named predicate
  if let some i := hyps.findIdx? (predicate? · |>.isSome) then
    let p := (predicate? hyps[i]!).get!
    let pw := constWord ctx p hyps[i]!.getAppArgs
    let same := cPred == some p
    shape := { shape with dot := if same then 2 else 1 }
    let rest := hw.eraseIdxIfInBounds i
    let dotOfs := if rest.isEmpty then #[] else #[("_of", rest)]
    -- drop the predicate's own word: `Continuous.add`, not `Continuous.continuous_add`
    let mut dotted : Array (String × String) := #[]
    for (f, ws) in bases do
      dotted := dotted.push (f, join ws)
      if ws.contains pw then dotted := dotted.push (f ++ "_drop", join (ws.erase pw))
    dotted := dotted ++ named
    if same then
      dotted := dotted ++ #[("symm", "symm"), ("mono", "mono"), ("trans", "trans"), ("congr", "congr")]
    for (f, b) in dotted do
      if b != "" then out := out.push { form := "." ++ f, ns := p, base := b }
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

/-- Split a closed statement into its hypotheses (the arguments that are proofs, without instances) and
its conclusion, and list its names. -/
def formsOf (ctx : Ctx) (type : Expr) : MetaM (Shape × Array Cand) :=
  forallTelescope type fun xs concl => do
    let mut hyps := #[]
    for x in xs do
      let d ← x.fvarId!.getDecl
      if d.binderInfo.isInstImplicit then continue
      let t ← instantiateMVars d.type
      if ← isProp t then hyps := hyps.push t
    return forms ctx hyps concl

end Paclib.Naming
