import Paclib.Tactic.Census

/-!
# The text of a step

The H-formalizer (`Paclib/Tactic/HForm.lean`) finds which steps a proof has. This file writes them down the way a person would:

* `have h (a : α) (ha : P a) : Q a := …`, not `have h : ∀ a, P a → Q a := by intro a ha; …`. A class is an instance argument (`[Infinite V]`), and a
  variable that the call cannot name is implicit;
* a statement in the notation of the file. The file spells out the theorem's statement, its hypotheses and its `have`s. When the statement of a step is one of
  them with other values, as in the case `a :: l` of an induction on `l`, the step gets that text with the values put in (`fromSource?`). Otherwise Lean
  prints it;
* a proof that is one `exact e` is the term `e`;
* lines of at most `width` characters.

While the steps are being made, a use of a step is a *mark*: the number of the step and the text of every argument it could take. Which of the arguments the
step really has is decided later (a hypothesis that its proof does not need is left out), and `resolve` then turns the marks into applications.
-/

namespace Paclib.StepText

open Lean Meta Elab Paclib.Census

/-- The most characters in a line. -/
def width : Nat := 130

/-! ## Identifiers in text -/

def isIdChar (c : Char) : Bool :=
  c.isAlphanum || c == '_' || c == '\'' || c == '!' || c == '?' || (c.val ≥ 0x2080 && c.val ≤ 0x209C) ||
    (c.val ≥ 0x1D62 && c.val ≤ 0x1D6A) || (c.val > 0x7F && c.isAlpha) ||
    (c.val ≥ 0x370 && c.val ≤ 0x3FF && c != 'λ' && c != 'Π' && c != 'Σ')

/-- Replace the identifier `x` (whole word, not after a `.`) by `r` in `t`. -/
def substId (t x r : String) : String := Id.run do
  let cs := t.toList.toArray
  let xs := x.toList.toArray
  let mut out := ""
  let mut i := 0
  while i < cs.size do
    let isHit := i + xs.size ≤ cs.size && (List.range xs.size).all (fun j => cs[i + j]! == xs[j]!) &&
      (i == 0 || (!isIdChar cs[i - 1]! && cs[i - 1]! != '.')) &&
      (i + xs.size == cs.size || !isIdChar cs[i + xs.size]!)
    if isHit then out := out ++ r; i := i + xs.size
    else out := out.push cs[i]!; i := i + 1
  return out

/-- Does `t` name `x`? -/
def names (t x : String) : Bool := substId t x "\u0000" != t

/-- Replace each identifier that `sub` maps (newest entry first), all at once. -/
def substAll (t : String) (sub : List (String × String)) : String := Id.run do
  if sub.isEmpty then return t
  let cs := t.toList.toArray
  let mut out := ""
  let mut i := 0
  while i < cs.size do
    if isIdChar cs[i]! && (i == 0 || (!isIdChar cs[i - 1]! && cs[i - 1]! != '.')) then
      -- the identifier token starting here (up to a `.` or a non-identifier character)
      let mut j := i
      while j < cs.size && isIdChar cs[j]! do j := j + 1
      let tok := String.ofList (cs.extract i j).toList
      match sub.find? (·.1 == tok) with
      | some (_, r) => out := out ++ r
      | none => out := out ++ tok
      i := j
    else
      out := out.push cs[i]!; i := i + 1
  return out

/-! ## Marks -/

def markOpen : Char := '\uE000'
def markSep : Char := '\uE001'
def markClose : Char := '\uE002'

/-- The use of step `id` with the given arguments. -/
def mark (id : Nat) (args : Array String) : String :=
  (args.foldl (fun t a => t.push markSep ++ a) (String.singleton markOpen ++ toString id)).push markClose

/-- The mark that starts at `i`: the step, its arguments, and where the text goes on. -/
def readMark (cs : Array Char) (i : Nat) : Nat × Array String × Nat := Id.run do
  let mut parts : Array String := #[""]
  let mut depth := 0
  let mut j := i
  while j < cs.size do
    let c := cs[j]!
    j := j + 1
    if c == markOpen then
      depth := depth + 1
      if depth == 1 then continue
    else if c == markClose then
      depth := depth - 1
      if depth == 0 then break
    else if c == markSep && depth == 1 then
      parts := parts.push ""; continue
    parts := parts.modify (parts.size - 1) (·.push c)
  return (parts[0]!.toNat!, parts.extract 1 parts.size, j)

/-- Every use of a step in `t`, also inside the arguments of another. -/
partial def usesIn (t : String) : Array (Nat × Array String) := Id.run do
  let cs := t.toList.toArray
  let mut out := #[]
  let mut i := 0
  while i < cs.size do
    if cs[i]! == markOpen then
      let (id, args, j) := readMark cs i
      out := out.push (id, args)
      for a in args do out := out ++ usesIn a
      i := j
    else i := i + 1
  return out

/-- May an application stand after `before` without brackets? -/
def opensTerm (before : String) : Bool :=
  let t := String.ofList (before.toList.reverse.dropWhile Char.isWhitespace).reverse
  t.isEmpty || ["(", "[", "⟨", ",", ":=", "=>", "↦", "←", "<|", " ▸"].any (fun w => t.endsWith w) ||
    ["exact", "refine", "using", "from"].any fun w => t == w || t.endsWith (" " ++ w) || t.endsWith ("\n" ++ w) || t.endsWith ("(" ++ w)

/-- The text with every mark written as an application. `call` gives the name of a step and the arguments that it takes. -/
partial def resolve (call : Nat → Array String → String × Array String) (t : String) : String := Id.run do
  let cs := t.toList.toArray
  let mut out := ""
  let mut i := 0
  while i < cs.size do
    if cs[i]! == markOpen then
      let (id, args, j) := readMark cs i
      let (name, args) := call id args
      -- an argument that is itself an application comes after a name, so it gets its brackets
      let text := args.foldl (fun s a => String.ofList ((resolve call ("x " ++ a)).toList.drop 2) |> (s ++ " " ++ ·)) name
      out := out ++ (if args.isEmpty || (opensTerm out && cs[j]? != some '.') then text else "(" ++ text ++ ")")
      i := j
    else
      out := out.push cs[i]!
      i := i + 1
  return out

/-! ## Statements in the notation of the file -/

/-- A proposition that the file spells out. -/
structure Source where
  text : String
  lctx : LocalContext
  type : Expr
  deriving Inhabited

/-- Does `text` say `e` in this context? Only abbreviations and instances are unfolded. -/
def readsAs (ctx : ContextInfo) (lctx : LocalContext) (text : String) (e : Expr) : IO Bool := do
  try
    ctx.runMetaM lctx do
      withLCtx lctx (← localInstancesOf lctx) do
        let .ok stx := Parser.runParserCategory (← getEnv) `term text | return false
        let isT := (← instantiateMVars (← inferType e)).isSort
        let levels ← levelNamesOf lctx e
        let e' ← (Term.withLevelNames levels do
          let x ← if isT then Term.elabType stx else Term.elabTerm stx none
          Term.synthesizeSyntheticMVarsNoPostponing
          instantiateMVars x).run'
        if e'.hasExprMVar || e'.hasSorry then return false
        let ok ← withReducibleAndInstances (isDefEq e' (← instantiateMVars e))
        if !ok && (← IO.getEnv "PACLIB_HF_DEBUG") == some "2" then
          IO.eprintln s!"[readsAs] {text}\n  read {← withOptions (·.setBool `pp.explicit true) (PrettyPrinter.ppExpr e')}\n  for {← withOptions (·.setBool `pp.explicit true) (PrettyPrinter.ppExpr e)}"
        return ok
  catch ex =>
    if (← IO.getEnv "PACLIB_HF_DEBUG") == some "2" then IO.eprintln s!"[readsAs] {text}: {ex}"
    return false

/-- A value put in for a name of a source's text: bare, in brackets, or with its type. -/
structure Value where
  bare : String
  type : String
  /-- a variable needs no brackets -/
  isVar : Bool
  deriving Inhabited

/-- `t` cut at every place where it names something in `vals`: the text before each place, the value, and the text after the last. -/
def cutAt (t : String) (vals : Array (String × Value)) : Array (String × Value) × String := Id.run do
  let cs := t.toList.toArray
  let mut out := #[]
  let mut cur := ""
  let mut i := 0
  while i < cs.size do
    if isIdChar cs[i]! && (i == 0 || (!isIdChar cs[i - 1]! && cs[i - 1]! != '.')) then
      let mut j := i
      while j < cs.size && isIdChar cs[j]! do j := j + 1
      let tok := String.ofList (cs.extract i j).toList
      match vals.find? (·.1 == tok) with
      | some (_, v) => out := out.push (cur, v); cur := ""
      | none => cur := cur ++ tok
      i := j
    else
      cur := cur.push cs[i]!; i := i + 1
  return (out, cur)

/-- `e` as the text of a source with other values for its variables. -/
def fromSource? (ctx : ContextInfo) (lctx : LocalContext) (srcs : Array Source) (e : Expr) : IO (Option String) := do
  for s in srcs do
    -- the names in the text that stand for something else in `e`: `l ↦ a :: l'`
    let vals? : Option (Array (String × Value)) ← try
        ctx.runMetaM lctx do
          let e ← instantiateMVars e
          if e.hasExprMVar then return none
          let mut used := collectFVars {} (← instantiateMVars s.type)
          let mut fs : Array FVarId := #[]
          -- a `let` of the source that is not here has its value put in
          let mut lets : Array (FVarId × Expr) := #[]
          for d in s.lctx.decls.toArray.filterMap id |>.reverse do
            if used.fvarSet.contains d.fvarId then
              if d.isLet && lctx.contains d.fvarId then continue
              if d.isLet then
                let v ← instantiateMVars d.value
                lets := lets.push (d.fvarId, v)
                used := collectFVars used v
                continue
              fs := fs.push d.fvarId
              used := collectFVars used (← instantiateMVars d.type)
          let xs := fs.reverse
          -- the last `let` first: a value may mention the ones before it
          let putIn (e : Expr) : Expr := lets.foldl (fun e (f, v) => e.replaceFVarId f v) e
          let typeOf (f : FVarId) : MetaM Expr := return putIn (← instantiateMVars (← f.getType))
          let abs ← withLCtx s.lctx #[] <| if lets.isEmpty then do mkLambdaFVars (xs.map mkFVar) (← instantiateMVars s.type) else do
            let body := (putIn (← instantiateMVars s.type)).abstract (xs.map mkFVar)
            let mut e := body
            for k in (List.range xs.size).reverse do
              let t := (← typeOf xs[k]!).abstract ((xs.extract 0 k).map mkFVar)
              e := .lam (← xs[k]!.getUserName) t e .default
            return e
          withLCtx lctx (← localInstancesOf lctx) <| withNewMCtxDepth do
            let (ms, _, body) ← lambdaMetaTelescope abs
            if !(← withReducibleAndInstances (isDefEq body e)) then return none
            let mut out := #[]
            for (f, v) in lets do
              let n := (s.lctx.get! f).userName.toString
              if !names s.text n then continue
              let v ← instantiateMVars ((putIn v).replaceFVars (xs.map mkFVar) ms)
              if v.hasExprMVar then return none
              let t := (← PrettyPrinter.ppExpr v).pretty 100000
              if t.length > max 60 s.text.length then return none
              out := out.push (n, { bare := t, type := (← PrettyPrinter.ppExpr (← inferType v)).pretty 100000, isVar := false })
            for f in xs, m in ms do
              let n := (s.lctx.get! f).userName.toString
              if !names s.text n then continue
              let v ← instantiateMVars m
              if v.hasExprMVar then return none
              if let .fvar x := v then
                let n' := (← x.getUserName).toString
                if n' != n then out := out.push (n, { bare := n', type := "", isVar := true })
              else
                let t := (← PrettyPrinter.ppExpr v).pretty 100000
                if t.length > max 60 s.text.length then return none
                out := out.push (n, { bare := t, type := (← PrettyPrinter.ppExpr (← inferType v)).pretty 100000, isVar := false })
            return some out
      catch _ => pure none
    let some vals := vals? | continue
    let (parts, last) := cutAt s.text vals
    let write (how : Array Nat) : String := Id.run do
      let mut t := ""
      for h : k in [0:parts.size] do
        let (before, v) := parts[k]
        t := t ++ before ++ (match how[k]! with
          | 0 => v.bare
          | 1 => s!"({v.bare})"
          | _ => s!"({v.bare} : {v.type})")
      return t ++ last
    -- `[]` and `∅` say nothing about their type, so the first of them shows it
    let empty (v : Value) := v.bare == "[]" || v.bare == "∅"
    let atom (v : Value) := v.isVar || v.bare.all fun c => isIdChar c || c == '.'
    let start (typed : Bool) : Array Nat := parts.map fun (_, v) => if v.isVar then 0 else if typed || empty v then 2 else if atom v then 0 else 1
    let mut how := start false
    if !(← readsAs ctx lctx (write how) e) then
      how := start true
      if !(← readsAs ctx lctx (write how) e) then continue
    -- fewer brackets and types, as long as the text says the same
    for k in (List.range parts.size).reverse.take 12 do
      let v := parts[k]!.2
      let next := if h : k + 1 < parts.size then parts[k + 1].1 else last
      if empty v && ((parts.extract 0 k).all (!empty ·.2) || next.startsWith ".") then continue
      for c in (List.range how[k]!) do
        if c == 1 && atom v then continue
        if how[k]! > c && (← readsAs ctx lctx (write (how.set! k c)) e) then how := how.set! k c
    return some (write how)
  return none

/-- `(↑n : ℤ)` as `(n : ℤ)`: the arrow of a variable that shows its type anyway. -/
def dropArrows (t : String) : String := Id.run do
  let parts := t.splitOn "(↑"
  let mut out := parts.head!
  for p in parts.drop 1 do
    let x := (p.takeWhile isIdChar).toString
    out := out ++ (if !x.isEmpty && (p.drop x.length).toString.startsWith " : " then "(" else "(↑") ++ p
  return out

/-- Does a statement need brackets as the left side of an arrow? -/
def needsBrackets (t : String) : Bool := Id.run do
  let mut depth : Int := 0
  for w in t.splitOn " " do
    if depth == 0 && (["→", "↔", "∀", "∃", "fun", "if", "let", "∃!"].contains w) then return true
    depth := w.toList.foldl (fun d c => if "([{⟨".contains c then d + 1 else if ")]}⟩".contains c then d - 1 else d) depth
  return false

/-- `∃ j, j < i ∧ p` as `∃ j < i, p`, the first one that can be written so. -/
def boundedExists? (t : String) : Option String := Id.run do
  let ws := (t.splitOn " ").toArray
  let bare (w : String) : Int := w.toList.foldl (fun d c => if "([{⟨".contains c then d + 1 else if ")]}⟩".contains c then d - 1 else d) 0
  for i in [0:ws.size] do
    if !ws[i]!.endsWith "∃" then continue
    let some x := ws[i + 1]? | continue
    let some y := ws[i + 2]? | continue
    let some op := ws[i + 3]? | continue
    if x != y ++ "," || !["<", "≤", ">", "≥", "∈", "≠", "⊆"].contains op then continue
    let mut depth : Int := 0
    for j in [i + 4:ws.size] do
      if depth == 0 && ws[j]! == "∧" then
        let l := (ws.extract 0 (i + 1)).push y ++ ws.extract (i + 3) (j - 1) |>.push (ws[j - 1]! ++ ",")
        return some (" ".intercalate (l ++ ws.extract (j + 1) ws.size).toList)
      if depth == 0 && ["→", "↔", "∨"].contains ws[j]! then break
      depth := depth + bare ws[j]!
      if depth < 0 then break
  return none

/-- `e` as text: as the file writes it, or as Lean prints it. -/
partial def stateText? (ctx : ContextInfo) (lctx : LocalContext) (srcs : Array Source) (e : Expr) : IO (Option String) := do
  let e ← try ctx.runMetaM lctx (instantiateMVars e) catch _ => pure e
  if let some t ← fromSource? ctx lctx srcs e then return some t
  -- both sides of an arrow
  if let .forallE _ a b _ := e then
    if !b.hasLooseBVars && !srcs.isEmpty then
      if let (some s, some t) := (← stateText? ctx lctx srcs a, ← stateText? ctx lctx srcs b) then
        let r := (if needsBrackets s then s!"({s})" else s) ++ " → " ++ t
        if ← readsAs ctx lctx r e then return some r
  let print (opts : Options → Options) : IO (Option String) := do
    try
      ctx.runMetaM lctx do
       -- `closure s` is printed with its topology if that is not the one that the instances give
       withLCtx lctx (← localInstancesOf lctx) <| withOptions (fun o => opts (o.setBool `pp.proofs true |>.setBool `pp.mvars false |>.setBool `pp.letVarTypes true)) do
        let t := (← PrettyPrinter.ppExpr e).pretty 100000
        if hasAuxNames t || (t.splitOn "✝").length > 1 then
          if (← IO.getEnv "PACLIB_HF_DEBUG").isSome then IO.eprintln s!"[hidden] {t}"
          return none
        return some t
    catch _ => return none
  let coe (o : Options) := o.setBool `pp.coercions.types true
  let num (o : Options) := o.setBool `pp.numericTypes true
  let bnd (o : Options) := o.setBool `pp.funBinderTypes true
  let debug := (← IO.getEnv "PACLIB_HF_DEBUG").isSome
  for opts in [id, coe, bnd, bnd ∘ coe, num, num ∘ coe] do
    if let some t ← print opts then
      if debug then IO.eprintln s!"[state] {t}"
      if ← readsAs ctx lctx t e then
        let mut t := t
        let t₁ := dropArrows t
        if t₁ != t then
          if ← readsAs ctx lctx t₁ e then t := t₁
        for _ in [0:8] do
          let some t' := boundedExists? t | break
          if !(← readsAs ctx lctx t' e) then break
          t := t'
        return some (" ".intercalate ((t.splitOn "\n").map trimS))
  let some t ← ppPaste ctx lctx e (strict := true) | return none
  return if (t.splitOn "✝").length > 1 || (t.splitOn "?m").length > 1 then none else some (" ".intercalate ((t.splitOn "\n").map trimS))

/-! ## Steps -/

/-- A step as the H-formalizer finds it. -/
structure Step where
  name : String
  /-- the context that the step is stated in -/
  lctx : LocalContext
  /-- what it may need from the context, in order -/
  delta : Array FVarId
  type : Expr
  /-- the binders and the statement, when the file has them (`have h (i : ι) : P i := …`) -/
  own? : Option (String × String) := none
  /-- the names of those binders -/
  ownNames : List String := []
  /-- the tactics of its proof, with marks, each with the column that its later lines are relative to -/
  body : Array (String × Nat)
  deriving Inhabited

/-- What of the context a step takes. -/
structure Choice where
  /-- hypotheses and instances that are left out -/
  drop : Std.HashSet FVarId := {}
  /-- `let` variables that the step takes as any value -/
  opened : Std.HashSet FVarId := {}
  /-- `let` variables whose values are put in -/
  inlined : Std.HashSet FVarId := {}
  /-- a use gives them, also when a later hypothesis determines them -/
  giveAll : Bool := false
  /-- keep what the proof does not name, and state everything as `∀ …` -/
  plain : Bool := false
  deriving Inhabited

structure Binder where
  fvar : FVarId
  name : String
  info : BinderInfo
  type : String
  isProp : Bool
  deriving Inhabited

/-- A step with its text. -/
structure Built where
  name : String
  binders : Array Binder := #[]
  /-- further binders as the file writes them -/
  more : String := ""
  statement : String
  intro : List String := []
  body : Array (String × Nat) := #[]
  /-- for each entry of `delta`, whether a use gives it as an argument -/
  passes : Array Bool
  deriving Inhabited

/-- A variable that a use cannot name: its name is inaccessible, or a later hypothesis has the same one. -/
def isHidden (lctx : LocalContext) (f : FVarId) : Bool :=
  let n := (lctx.get! f).userName
  n.hasMacroScopes || n.isInaccessibleUserName || (lctx.findFromUserName? n).any (·.fvarId != f)

/-- `a ≥ b` as `b ≤ a`, and `a > b` as `b < a`. -/
def flipGE (e : Expr) : Expr :=
  match e.getAppFnArgs, e.getAppFn with
  | (``GE.ge, #[α, i, a, b]), .const _ us => mkApp4 (.const ``LE.le us) α i b a
  | (``GT.gt, #[α, i, a, b]), .const _ us => mkApp4 (.const ``LT.lt us) α i b a
  | _, _ => e

/-- The step with the values of the `let` variables `c.inlined` in their place. `none` if a value is long. -/
def inlineLets (ctx : ContextInfo) (s : Step) (c : Choice) (body : Array (String × Nat)) : IO (Option (Step × Array (String × Nat))) := do
  if c.inlined.isEmpty then return some (s, body)
  let mut lctx := s.lctx
  let mut type ← ctx.runMetaM lctx (instantiateMVars s.type)
  let mut body := body
  for f in s.delta do
    if !c.inlined.contains f then continue
    let some (.ldecl _ _ n t v _ _) := lctx.find? f | return none
    let v ← ctx.runMetaM lctx (instantiateMVars v)
    let t ← ctx.runMetaM lctx (instantiateMVars t)
    let some vt ← stateText? ctx lctx #[] v | return none
    if vt.length > 50 then return none
    -- in the proof the value shows its type, as the `let` did
    let some tt ← stateText? ctx lctx #[] t | return none
    let atom := vt.all fun c => isIdChar c || c == '.'
    let put := if atom then vt else if vt.startsWith "fun " || vt.startsWith "(" then s!"({vt} : {tt})" else s!"({vt})"
    body := body.map fun (x, k) => (substAll x [(n.toString, put)], k)
    type := type.replaceFVarId f v
    let mut l := lctx
    for d in lctx do
      if d.fvarId == f then continue
      let dt ← ctx.runMetaM lctx (instantiateMVars d.type)
      let dv? ← d.value?.mapM fun v => ctx.runMetaM lctx (instantiateMVars v)
      if dt.containsFVar f || dv?.any (·.containsFVar f) then
        l := l.modifyLocalDecl d.fvarId fun
          | .cdecl i g n _ b k => .cdecl i g n (dt.replaceFVarId f v) b k
          | .ldecl i g n _ _ nd k => .ldecl i g n (dt.replaceFVarId f v) ((dv?.getD v).replaceFVarId f v) nd k
    lctx := l.erase f
  return some ({ s with lctx, type }, body)

/-- Write down a step. `body` is its proof with the marks resolved, and `calls` are the arguments it is used with. -/
def build (ctx : ContextInfo) (srcs : Array Source) (s0 : Step) (c : Choice) (body0 : Array (String × Nat)) (calls : Array (Array String)) :
    IO (Option Built) := do
  let some (s, body) ← inlineLets ctx s0 c body0 | return none
  let bodyText := "\n".intercalate (body.toList.map (·.1))
  -- a name for everything that has none
  let mut used : Std.HashSet String := s.lctx.foldl (fun u d => if isHidden s.lctx d.fvarId then u else u.insert d.userName.toString) {}
  let mut lctx := s.lctx
  let mut hidden : Std.HashSet FVarId := {}
  let delta := s.delta.filter (!c.inlined.contains ·)
  for f in delta do
    if isHidden s.lctx f then
      hidden := hidden.insert f
      let base := ((s.lctx.get! f).userName.eraseMacroScopes.toString.replace "✝" "").takeWhile isIdChar |>.toString
      let base := if base.isEmpty || !(base.toList.head!.isAlpha || base.toList.head!.toNat > 127) then "x" else base
      let mut n := base
      let mut k := 1
      while used.contains n do n := s!"{base}{if (base.toList.getLast!).isDigit then "_" else ""}{k}"; k := k + 1
      used := used.insert n
      lctx := lctx.setUserName f (.mkSimple n)
    if c.opened.contains f then
      lctx := lctx.modifyLocalDecl f fun
        | .ldecl i f n t _ _ k => .cdecl i f n t .default k
        | d => d
  let nameOf (f : FVarId) := (lctx.get! f).userName.toString
  let facts ← try some <$> ctx.runMetaM lctx do
      withLCtx lctx #[] <| delta.mapM fun f => do
        let d := lctx.get! f
        let t ← instantiateMVars d.type
        let v? ← d.value?.mapM (instantiateMVars ·)
        let isP ← isProp t
        let isC := (← isClass? t).isSome
        return (f, t, v?, isP, isC)
    catch _ => pure none
  let some facts := facts | return none
  let type ← ctx.runMetaM lctx (instantiateMVars s.type)
  -- what the step takes: the hypotheses that are not dropped, and the variables that something mentions
  let mut need := (collectFVars {} type).fvarSet
  let mut keptR : Array (FVarId × Expr × Option Expr × Bool × Bool) := #[]
  for (f, t, v?, isP, isC) in facts.reverse do
    let keep := need.contains f || c.plain || (if isP || isC then !c.drop.contains f else !hidden.contains f && !s.ownNames.contains (nameOf f) && names bodyText (nameOf f))
    if keep then
      keptR := keptR.push (f, t, v?, isP, isC)
      need := (collectFVars { fvarSet := need } t).fvarSet
      if let some v := v? then need := (collectFVars { fvarSet := need } v).fvarSet
  let kept := keptR.reverse
  -- up to the first `let` they are binders; from there on, and always when `plain`, they are part of the statement
  let nBind := if c.plain then 0 else (kept.findIdx? (·.2.2.1.isSome)).getD kept.size
  let mut binders : Array Binder := #[]
  for i in [0:nBind] do
    let some (f, t, _, isP, isC) := kept[i]? | break
    let k := (s.delta.idxOf? f).getD 0
    -- an instance is found where the step is used, unless the use builds it
    let given := calls.any fun a => (a[k]?.getD "").toList.contains markOpen
    let inst := isC && !given
    -- a variable that a use cannot name is found from a later hypothesis, if that is given
    let found := !isP && !c.giveAll && (hidden.contains f || c.opened.contains f) && (kept.extract (i + 1) nBind).any fun (f', t', _, isP', _) =>
      isP' && !hidden.contains f' && t'.containsFVar f
    let some text ← if isP then stateText? ctx lctx srcs (flipGE t) else stateText? ctx lctx #[] t | return none
    let named := !hidden.contains f && names bodyText (nameOf f)
    binders := binders.push
      { fvar := f, name := if inst && !named then "" else nameOf f, info := if inst then .instImplicit else if found then .implicit else .default,
        type := text, isProp := isP }
  let rest := kept.extract nBind kept.size
  let passes := s.delta.map fun f => match binders.find? (·.fvar == f) with
    | some b => b.info == .default
    | none => rest.any fun (f', _, v?, _, _) => f' == f && v?.isNone
  let intro := rest.toList.map fun (f, _) => nameOf f
  if rest.isEmpty then
    if let some (bs, t) := s.own? then
      if ← readsAs ctx lctx (if bs.isEmpty then t else s!"∀ {bs}, {t}") type then
        return some { name := s.name, binders, more := bs, statement := t, body, passes }
  let full ← ctx.runMetaM lctx <| withLCtx lctx #[] do
    let e ← mkForallFVars (rest.map fun x => mkFVar x.1) type (usedLetOnly := false) (binderInfoForMVars := .default)
    return explicit rest.size e
  let some statement ← stateText? ctx lctx srcs full | return none
  return some { name := s.name, binders, statement, intro := intro ++ s.ownNames, body, passes }
where
  explicit : Nat → Expr → Expr
    | n + 1, .forallE x t b _ => .forallE x t (explicit n b) .default
    | n + 1, .letE x t v b nd => .letE x t v (explicit n b) nd
    | _, e => e

/-! ## Lines -/

def spaces (n : Nat) : String := String.ofList (List.replicate n ' ')

/-- Re-indent a text: its first line at `ind`, the others keep their offset from `col`. -/
def reindent (txt : String) (col ind : Nat) : Array String :=
  ((txt.splitOn "\n").toArray.mapIdx fun i l =>
    if i == 0 then spaces ind ++ trimS l
    else spaces (ind + ((l.toList.takeWhile (· == ' ')).length - col)) ++ trimS l).filter fun l => trimS l != ""

/-- Where a statement may be broken: after these, outside all brackets, the first ones before the later ones. -/
def breaks : List (List String) := [[";"], ["→", "↔"], ["∧", "∨"], ["=", "≤", "<", "≠", "∣", "⊆", "∈"], [","]]

/-- Cut a term that is longer than `n` at a blank: the last one within `n` that is in the fewest brackets and in no `by` block. -/
def breakTerm? (t : String) (n : Nat) : Option (String × String) := Id.run do
  let ws := (t.splitOn " ").toArray
  let mut depth : Int := 0
  let mut len := 0
  -- the depths at which a `by` block is open
  let mut bys : List Int := []
  let mut best : Option (Nat × Int) := none
  for h : i in [0:ws.size] do
    let w := ws[i]
    if i > 0 then
      if len > n then break
      -- not after a word that starts something, and not in the first few words
      if bys.isEmpty && i > 1 && !["fun", "∀", "∃", "↑", "¬", "exact", "let"].contains ws[i - 1]! && (best.all fun (_, d) => depth ≤ d) then
        best := some (i, depth)
    depth := w.toList.foldl (fun d c => if "([{⟨".contains c then d + 1 else if ")]}⟩".contains c then d - 1 else d) depth
    bys := bys.dropWhile fun d => depth < d
    if (trimBrackets w) == "by" then bys := depth :: bys
    len := len + w.length + (if i == 0 then 0 else 1)
  let some (i, _) := best | return none
  return some (" ".intercalate (ws.extract 0 i).toList, " ".intercalate (ws.extract i ws.size).toList)
where trimBrackets (w : String) : String := String.ofList (w.toList.dropWhile fun c => "([{⟨".contains c)

/-- Break the lines that are too long and that the tool wrote: `was` are the lines of the file. -/
def fold (ls : Array String) (was : String) (ind : Nat) : Array String := Id.run do
  let mut out := #[]
  for l in ls do
    let mut l := l
    if l.length + ind > width && (was.splitOn (trimS l)).length == 1 then
      let lead := (l.toList.takeWhile (· == ' ')).length
      -- what follows a bullet or `| c =>` goes under it
      let lead := lead + (if (trimS l).startsWith "·" || (trimS l).startsWith "|" then 4 else 2)
      for _ in [0:20] do
        if l.length + ind ≤ width then break
        let body := trimS l
        let own := l.length - body.length
        let some (a, b) := breakTerm? body (width - ind - own) | break
        out := out.push (spaces own ++ a)
        l := spaces lead ++ b
    out := out.push l
  return out

/-- `| c =>` and its `exact` on one line, where they fit. -/
def joinArms (ls : Array String) (was : String) (ind : Nat) : Array String := Id.run do
  let lead (l : String) := (l.toList.takeWhile (· == ' ')).length
  let mut out : Array String := #[]
  for h : i in [0:ls.size] do
    let l := ls[i]
    let alone := match ls[i + 1]? with | some n => lead n < lead l | none => true
    match out.back? with
    | some p =>
      if p.endsWith " =>" && (p.splitOn "| ").length > 1 && (trimS l).startsWith "exact " && alone && lead p < lead l &&
          (was.splitOn (trimS l)).length == 1 && p.length + 1 + (trimS l).length + ind ≤ width then
        out := out.pop.push (p ++ " " ++ trimS l)
      else out := out.push l
    | none => out := out.push l
  return out

/-- The lines as the tool writes them. -/
def foldLines (ls : Array String) (was : String) (ind : Nat) : Array String := fold (joinArms ls was ind) was ind

/-- A statement as lines, the first with room for `first` characters, the others for `rest`. -/
partial def breakStatement (t : String) (first rest : Nat) : Array String := Id.run do
  if t.length ≤ first then return #[t]
  let ws := (t.splitOn " ").toArray
  -- a hypothesis `(h : T)` is broken as `T` is
  let base : Int := if t.startsWith "(" && ws[1]?.any (· == ":") then -1 else 0
  for ops in breaks do
    let mut depth : Int := base
    let mut len := 0
    let mut best : Option Nat := none
    for h : i in [0:ws.size] do
      let w := ws[i]
      depth := w.toList.foldl (fun d c => if "([{⟨".contains c then d + 1 else if ")]}⟩".contains c then d - 1 else d) depth
      len := len + w.length + (if i == 0 then 0 else 1)
      if len > first then break
      if depth == 0 && i + 1 < ws.size && (ops.contains w || ((ops == [","] || ops == [";"]) && w.endsWith ops.head!)) then best := some i
    if let some i := best then
      return #[" ".intercalate (ws.extract 0 (i + 1)).toList] ++ breakStatement (" ".intercalate (ws.extract (i + 1) ws.size).toList) rest rest
  let some (a, b) := breakTerm? t first | return #[t]
  return #[a] ++ breakStatement b rest rest

/-- The lines of `HEAD ARGS : STATEMENT TAIL`. -/
def header (head : String) (args : Array String) (statement tail : String) (ind : Nat) : Array String := Id.run do
  let mut out : Array String := #[]
  let mut cur := head
  for a in args do
    if (cur ++ " " ++ a).length + ind + 2 ≤ width then cur := cur ++ " " ++ a
    else
      -- a hypothesis that is longer than a line
      out := out.push cur
      let ls := breakStatement a (width - ind - 4) (width - ind - 8)
      out := out ++ (ls.extract 0 (ls.size - 1)).mapIdx fun i l => spaces (if i == 0 then 4 else 6) ++ l
      cur := spaces (if ls.size > 1 then 6 else 4) ++ ls.back!
  let colon := if head == "show" then "" else " :"
  if (cur ++ colon ++ " " ++ statement ++ tail).length + ind ≤ width then return out.push (cur ++ colon ++ " " ++ statement ++ tail)
  let ls := if colon.isEmpty then breakStatement statement (width - ind - 5) (width - ind - 4) else
    breakStatement statement (width - ind - 4 - tail.length) (width - ind - 6 - tail.length)
  if colon.isEmpty then
    return (out.push (cur ++ " " ++ ls[0]!)) ++ (ls.extract 1 ls.size).map (spaces 4 ++ ·)
  out := out.push (cur ++ colon)
  return out ++ ls.mapIdx fun i l => spaces (if i == 0 then 4 else 6) ++ l ++ (if i + 1 == ls.size then tail else "")

/-- The arguments of a step as text, neighbours of the same type together. -/
def binderTexts (bs : Array Binder) : Array String := Id.run do
  let mut out : Array (List String × BinderInfo × String × Bool) := #[]
  for b in bs do
    match out.back? with
    | some (ns, i, t, false) =>
      if i == b.info && t == b.type && !b.isProp && i != .instImplicit then
        out := out.pop.push (ns ++ [b.name], i, t, false); continue
    | _ => pure ()
    out := out.push ([b.name], b.info, b.type, b.isProp)
  return out.map fun (ns, i, t, _) =>
    let body := if ns == [""] then t else " ".intercalate ns ++ " : " ++ t
    match i with
    | .instImplicit => s!"[{body}]"
    | .implicit => "{" ++ body ++ "}"
    | _ => s!"({body})"

/-- Binders as the file writes them, each group by itself. -/
def groups (t : String) : Array String := Id.run do
  let mut out := #[]
  let mut cur := ""
  let mut depth : Int := 0
  for w in t.splitOn " " do
    depth := w.toList.foldl (fun d c => if "([{⟨⦃".contains c then d + 1 else if ")]}⟩⦄".contains c then d - 1 else d) depth
    cur := if cur.isEmpty then w else cur ++ " " ++ w
    if depth == 0 then
      if !cur.isEmpty then out := out.push cur
      cur := ""
  return if cur.isEmpty then out else out.push cur

/-- How far right the lines after the first are, at least. -/
def minLead (t : String) : Option Nat :=
  ((t.splitOn "\n").drop 1).foldl (init := none) fun m l => if (trimS l).isEmpty then m else
    let k := (l.toList.takeWhile (· == ' ')).length
    some (m.elim k (min k))

/-- The column of a tactic `exact e` whose term may have lines at its own column: as a tactic it needs them two further right. -/
def tacticCol (t : String) (col : Nat) : Nat :=
  if t.startsWith "exact " && (minLead t).any (· < col + 2) then col - 2 else col

/-- The one term that proves the step, if its proof is one `exact`. -/
def termOf? (body : Array (String × Nat)) : Option String :=
  match body with
  | #[(t, _)] =>
    let e := String.ofList (t.toList.drop 6)
    if t.startsWith "exact " && !(e.startsWith "by ") && !(e.startsWith "by\n") then some e else none
  | _ => none

/-- The lines of a step. With `stub`, `sorry` stands for its proof. -/
def Built.lines (b : Built) (stub : Bool := false) : Array String := Id.run do
  let args := binderTexts b.binders ++ groups b.more
  let head := s!"have {b.name}"
  if stub then return header head args b.statement " := sorry" 2
  if b.intro.isEmpty then
    if let some e := termOf? b.body then
      let one := header head args b.statement s!" := {e}" 2
      if one.size == 1 && !e.contains '\n' then return one
      return header head args b.statement " :=" 2 ++ reindent e b.body[0]!.2 2
  let intro := if b.intro.isEmpty then #[] else #["  intro " ++ " ".intercalate b.intro]
  return header head args b.statement " := by" 2 ++ intro ++ b.body.flatMap fun (t, c) => reindent t (tacticCol t c) 2

end Paclib.StepText
