import Paclib.Tactic.IR.ToSyntax

/-!
# IR as Stitch s-expressions (M1b)

Stitch (SPEC §5.4) works on an untyped lambda calculus written as s-expressions: primitives,
applications `(f a b)` (curried), `(lam body)` and de Bruijn variables `$i`; abstraction bodies use
`#i` for their arguments. This file encodes paclib IR into that form, decodes it back, and finds
and rewrites the uses of an abstraction (`Sx.rewrite`), so that paclib can apply the abstractions it
has checked itself instead of trusting Stitch's rewriting.

Encoding (every primitive is a single token; payloads are percent-escaped):

* `bvar i` ↦ `$i`; `const n k` ↦ `c:n` (or `C:n` with `keepAll`);
* `app f args` ↦ `(f' args*)`. When `f` is a constant, the `@` flag and the printing hint are
  folded into its token (`c:Eq.trans|d:trans:0`); otherwise they go on an `A:` head token;
* binders keep their name and binder info: `lam` ↦ `(L:n:bi ty (lam body))`, `pi` ↦ `(P:n:bi …)`,
  `let`/`have` ↦ `(H:n:nondep ty val (lam body))`;
* `tac text goal` ↦ `T:text` applied to its goal; `tacStep` ↦ `(K:text:names (lam … body))`;
* `showFrom t b` ↦ `(W t b)`; literals `n:5`, `r:5`, `s:…`; sorts `S:p|t|a`; `synth` ↦ `Y`.

Parts that the chosen print options never print (binder types of default lambdas without
`binderTypes`, leaf goals without `ascribeLeaves`, step-leaf goals) are encoded as `_` and decode to
`hole`, so that they do not count towards compression.
-/

namespace Paclib

open Lean

/-- Untyped curried lambda terms, as Stitch sees them. `hole i` is an abstraction argument `#i`. -/
inductive Sx where
  | atom (s : String)
  | var (i : Nat)
  | hole (i : Nat)
  | lam (body : Sx)
  | app (f a : Sx)
  deriving BEq, Inhabited, Hashable, Repr

namespace Sx

/-! ## Tokens -/

private def safeChar (c : Char) : Bool :=
  c.isAlphanum || c == '_' || c == '.' || c == '\'' || c == '!' || c == '?'

/-- Percent-escape everything but a few safe ASCII characters (UTF-8 bytes for the rest). -/
def esc (s : String) : String := Id.run do
  let mut out := ""
  for c in s.toList do
    if safeChar c && c.toNat < 128 then out := out.push c
    else
      for b in (String.singleton c).toUTF8.toList do
        let h := Nat.toDigits 16 b.toNat
        let h := if h.length == 1 then '0' :: h else h
        out := out ++ "%" ++ String.ofList (h.map Char.toUpper)
  return out

def unesc (s : String) : String := Id.run do
  let cs := s.toList.toArray
  let mut bytes : ByteArray := .empty
  let mut i := 0
  while i < cs.size do
    if cs[i]! == '%' && i + 2 < cs.size then
      let hex := String.ofList [cs[i+1]!, cs[i+2]!]
      let v := hex.toList.foldl (fun acc c =>
        acc * 16 + (if c.isDigit then c.toNat - '0'.toNat else c.toLower.toNat - 'a'.toNat + 10)) 0
      bytes := bytes.push v.toUInt8
      i := i + 3
    else
      for b in (String.singleton cs[i]!).toUTF8.toList do bytes := bytes.push b
      i := i + 1
  return (String.fromUTF8? bytes).getD s

/-- A name as `.`-separated escaped components. -/
def escName (n : Name) : String :=
  ".".intercalate (n.components.map fun
    | .str _ s => esc s
    | .num _ k => s!"%23{k}"
    | .anonymous => "")

def unescName (s : String) : Name :=
  (s.splitOn ".").foldl (fun n c =>
    let c' := unesc c
    if c'.startsWith "#" then
      match (c'.drop 1).toString.toNat? with
      | some k => .num n k
      | none => .str n c'
    else .str n c') .anonymous

private def biCode : BinderInfo → String
  | .default => "d" | .implicit => "i" | .strictImplicit => "s" | .instImplicit => "c"

private def biOf : String → BinderInfo
  | "i" => .implicit | "s" => .strictImplicit | "c" => .instImplicit | _ => .default

private def hintCode (explicit : Bool) : AppHint → String
  | .none => if explicit then "@" else ""
  | .dot f i => (if explicit then "@" else "") ++ s!"d:{esc (toString f)}:{i}"
  | .anon => (if explicit then "@" else "") ++ "a"

private def hintOf (s : String) : Bool × AppHint :=
  let (explicit, s) := if s.startsWith "@" then (true, (s.drop 1).toString) else (false, s)
  if s == "a" then (explicit, .anon)
  else if s.startsWith "d:" then
    match (s.drop 2).toString.splitOn ":" with
    | [f, i] => (explicit, .dot (unesc f).toName (i.toNat?.getD 0))
    | _ => (explicit, .none)
  else (explicit, .none)

/-! ## Printing and parsing -/

/-- Application spine: head and arguments. -/
partial def spine : Sx → Sx × Array Sx
  | app f a => let (h, as) := spine f; (h, as.push a)
  | e => (e, #[])

def mkApps (f : Sx) (args : Array Sx) : Sx := args.foldl .app f

partial def toString : Sx → String
  | atom s => s
  | var i => s!"${i}"
  | hole i => s!"#{i}"
  | lam b => s!"(lam {toString b})"
  | e@(app ..) =>
    let (h, as) := spine e
    "(" ++ " ".intercalate (toString h :: as.toList.map toString) ++ ")"

instance : ToString Sx := ⟨Sx.toString⟩

private partial def tokenize (s : String) : Array String := Id.run do
  let mut out := #[]
  let mut cur := ""
  for c in s.toList do
    if c == '(' || c == ')' || c.isWhitespace then
      if !cur.isEmpty then out := out.push cur; cur := ""
      if c != ' ' && !c.isWhitespace then out := out.push (String.singleton c)
    else cur := cur.push c
  if !cur.isEmpty then out := out.push cur
  return out

private partial def parseAt (toks : Array String) (i : Nat) : Except String (Sx × Nat) := do
  let some t := toks[i]? | throw "unexpected end of s-expression"
  if t == "(" then
    if toks[i+1]? == some "lam" then
      let (b, j) ← parseAt toks (i + 2)
      unless toks[j]? == some ")" do throw "expected ) after lam body"
      return (.lam b, j + 1)
    let mut items : Array Sx := #[]
    let mut j := i + 1
    while toks[j]? != some ")" do
      if j ≥ toks.size then throw "unbalanced parentheses"
      let (x, j') ← parseAt toks j
      items := items.push x
      j := j'
    let some h := items[0]? | throw "empty list"
    return (mkApps h (items.extract 1 items.size), j + 1)
  if t == ")" then throw "unexpected )"
  if t.startsWith "$" then
    match (t.drop 1).toString.toNat? with
    | some k => return (.var k, i + 1)
    | none => throw s!"bad variable {t}"
  if t.startsWith "#" then
    match (t.drop 1).toString.toNat? with
    | some k => return (.hole k, i + 1)
    | none => throw s!"bad hole {t}"
  return (.atom t, i + 1)

def parse (s : String) : Except String Sx := do
  let toks := tokenize s
  let (e, j) ← parseAt toks 0
  if j != toks.size then throw "trailing tokens"
  return e

/-! ## IR ↔ Sx -/

/-- What the encoding may drop because the print options never print it. -/
structure Drop where
  binderTypes : Bool := false
  goals : Bool := false
  /-- The motive of a rewrite step `Eq.mpr (id (congrArg motive h)) p`, which is printed as
  `rw [h]` with notation on and inferred again by `rw`. -/
  rwMotives : Bool := false
  /-- Encode types (pi types, binder types, `show` types, leaf goals) as one opaque token
  `Q:<their encoding>`, so that compression looks for patterns in proofs only. Lossless. -/
  opaqueTypes : Bool := false

def Drop.ofOpts (o : PrintOptions) : Drop :=
  { binderTypes := !o.binderTypes, goals := !o.ascribeLeaves, rwMotives := o.useNotation,
    opaqueTypes := true }

/-- `id (congrArg motive h)` (the first argument of `Eq.mpr` in a rewrite step) with the motive
dropped. -/
private def dropRwMotive : IR → Option IR
  | .app (.const ``id k) #[x] e hint => (dropRwMotive x).map fun x' => .app (.const ``id k) #[x'] e hint
  | .app (.const ``congrArg k) #[_, h] e hint => some (.app (.const ``congrArg k) #[.hole "dropped", h] e hint)
  | _ => none

def underscore : Sx := .atom "_"

partial def ofIR (d : Drop) : IR → Sx
  | t@(.pi ..) => if d.opaqueTypes then opaqueTy t else ofPi d t
  | .app f@(.const ``Eq.mpr _) #[h, rest] e hint =>
    let h' := if d.rwMotives then (dropRwMotive h).getD h else h
    ofIRApp d f #[h', rest] e hint
  | .app f args e hint => ofIRApp d f args e hint
  | .bvar i => .var i
  | .const n k => .atom ((if k then "C:" else "c:") ++ escName n)
  | .lam n bi ty b =>
    let ty' := if d.binderTypes && bi == .default then underscore else ty' d ty
    mkApps (.atom s!"L:{escName n}:{biCode bi}") #[ty', .lam (ofIR d b)]
  | .letE n ty v b nd =>
    mkApps (.atom s!"H:{escName n}:{if nd then 1 else 0}") #[ty' d ty, ofIR d v, .lam (ofIR d b)]
  | .natLit n => .atom s!"n:{n}"
  | .rawNat n => .atom s!"r:{n}"
  | .strLit s => .atom s!"s:{esc s}"
  | .sort .prop => .atom "S:p"
  | .sort .type => .atom "S:t"
  | .sort .any => .atom "S:a"
  | .synth => .atom "Y"
  | .tac t g =>
    if d.goals then .atom s!"T:{esc t}" else .app (.atom s!"T:{esc t}") (ty' d g)
  | .tacStep t _ ns b =>
    let body := ns.foldl (fun acc _ => Sx.lam acc) (ofIR d b)
    .app (.atom s!"K:{esc t}:{",".intercalate (ns.toList.map escName)}") body
  | .showFrom t b => mkApps (.atom "W") #[ty' d t, ofIR d b]
  | .hole "dropped" => underscore
  | .hole r => .atom s!"X:{esc r}"
where
  opaqueTy (t : IR) : Sx := .atom ("Q:" ++ esc (toString (ofIR {} t)))
  ty' (d : Drop) (t : IR) : Sx :=
    match t with
    | .hole "dropped" => underscore
    | .sort _ => ofIR d t
    | t => if d.opaqueTypes then opaqueTy t else ofIR d t
  ofPi (d : Drop) : IR → Sx
    | .pi n bi ty b => mkApps (.atom s!"P:{escName n}:{biCode bi}") #[ofIR d ty, .lam (ofIR d b)]
    | t => ofIR d t
  ofIRApp (d : Drop) (f : IR) (args : Array IR) (explicit : Bool) (hint : AppHint) : Sx :=
    let code := hintCode explicit hint
    let args' := args.map (ofIR d)
    match f with
    | .const n k =>
      let tok := (if k then "C:" else "c:") ++ escName n ++ (if code.isEmpty then "" else "|" ++ code)
      if args.isEmpty then mkApps (.atom ("A:" ++ code)) #[.atom tok] else mkApps (.atom tok) args'
    | _ =>
      if code.isEmpty && !args.isEmpty then mkApps (ofIR d f) args'
      else mkApps (.atom ("A:" ++ code)) (#[ofIR d f] ++ args')

/-- Decode. `holes` maps abstraction argument `#i` to a de Bruijn level (index into the outer
context, counted from the outside); `depth` is the number of binders entered so far, and
`fns` resolves abstraction names (`fn_3`) to constants. -/
partial def toIR (fns : String → Option Name) (holes : Nat → Option Nat := fun _ => none)
    (depth : Nat := 0) : Sx → Except String IR
  | .var i => return .bvar i
  | .hole i =>
    match holes i with
    | some lvl => return .bvar (depth + lvl)
    | none => throw s!"unexpected #{i}"
  | .lam _ => throw "bare lam"
  | e => do
    let (h, args) := spine e
    let dec := toIR fns holes depth
    -- the body under `k` binders; an abstraction argument in place of the (remaining) binders
    -- is a function of them: `#i` becomes `#i y₁ … yᵣ` (eta-expanded)
    let decUnder (k : Nat) (x : Sx) : Except String IR := do
      let mut x := x
      for j in [0:k] do
        match x with
        | .lam b => x := b
        | .hole _ =>
          let r := k - j
          let f ← toIR fns holes (depth + k) x
          return .app f ((Array.range r).reverse.map IR.bvar)
        | _ => throw "expected lam"
      toIR fns holes (depth + k) x
    match h with
    | .atom "_" => if args.isEmpty then return .hole "dropped" else throw "applied _"
    | .atom tok =>
      if let some n := fns tok then
        if args.isEmpty then return .const n false
        return .app (.const n false) (← args.mapM dec)
      let (kind, rest) := match tok.splitOn ":" with
        | k :: r => (k, ":".intercalate r)
        | [] => ("", "")
      match kind with
      | "c" | "C" =>
        let (nm, code) := match rest.splitOn "|" with
          | [a] => (a, "")
          | a :: b => (a, "|".intercalate b)
          | [] => (rest, "")
        let c := IR.const (unescName nm) (kind == "C")
        if args.isEmpty then
          if code.isEmpty then return c else throw "flagged constant without arguments"
        let (explicit, hint) := hintOf code
        return .app c (← args.mapM dec) explicit hint
      | "A" =>
        let some f := args[0]? | throw "A: without function"
        let (explicit, hint) := hintOf rest
        return .app (← dec f) (← (args.extract 1 args.size).mapM dec) explicit hint
      | "L" | "P" =>
        let [n, bi] := rest.splitOn ":" | throw "bad binder token"
        let #[ty, b] := args | throw "binder arity"
        let ty' ← dec ty
        let b' ← decUnder 1 b
        if kind == "L" then return .lam (unescName n) (biOf bi) ty' b'
        return .pi (unescName n) (biOf bi) ty' b'
      | "H" =>
        let [n, nd] := rest.splitOn ":" | throw "bad let token"
        let #[ty, v, b] := args | throw "let arity"
        return .letE (unescName n) (← dec ty) (← dec v) (← decUnder 1 b) (nd == "1")
      | "n" => if args.isEmpty then return .natLit (rest.toNat?.getD 0) else throw "applied literal"
      | "r" => if args.isEmpty then return .rawNat (rest.toNat?.getD 0) else throw "applied literal"
      | "s" => if args.isEmpty then return .strLit (unesc rest) else throw "applied literal"
      | "S" =>
        if !args.isEmpty then throw "applied sort"
        return .sort (match rest with | "p" => .prop | "t" => .type | _ => .any)
      | "Y" => if args.isEmpty then return .synth else throw "applied synth"
      | "Q" =>
        let inner ← parse (unesc rest)
        let t ← toIR fns (fun _ => none) depth inner
        if args.isEmpty then return t else return .app t (← args.mapM dec)
      | "X" => if args.isEmpty then return .hole (unesc rest) else throw "applied hole"
      | "T" =>
        match args with
        | #[] => return .tac (unesc rest) (.hole "dropped")
        | #[g] => return .tac (unesc rest) (← dec g)
        | _ => throw "tac arity"
      | "K" =>
        let parts := rest.splitOn ":"
        let text := unesc (parts.headD "")
        let names := match parts[1]? with
          | some "" | none => #[]
          | some ns => (ns.splitOn ",").toArray.map unescName
        let #[b] := args | throw "tacStep arity"
        return .tacStep text (.hole "dropped") names (← decUnder names.size b)
      | "W" =>
        let #[t, b] := args | throw "show arity"
        return .showFrom (← dec t) (← dec b)
      | _ => throw s!"unknown token {tok}"
    | .var _ | .hole _ =>
      let f ← dec h
      if args.isEmpty then return f else return .app f (← args.mapM dec)
    | _ => throw "unexpected head"

/-! ## Matching and rewriting -/

partial def hasLooseVarBelow (d : Nat) (e : Sx) (depth : Nat := 0) : Bool :=
  match e with
  | var i => i ≥ depth && i - depth < d
  | lam b => hasLooseVarBelow d b (depth + 1)
  | app f a => hasLooseVarBelow d f depth || hasLooseVarBelow d a depth
  | _ => false

/-- Lower the free variables of `e` by `d` (they must all be ≥ `d`). -/
partial def lower (d : Nat) (e : Sx) (depth : Nat := 0) : Sx :=
  match e with
  | var i => if i ≥ depth then var (i - d) else var i
  | lam b => lam (lower d b (depth + 1))
  | app f a => app (lower d f depth) (lower d a depth)
  | e => e

/-- Match `pat` (with `#i`) against `t`; `d` is the number of pattern binders entered. -/
partial def matchAt (pat t : Sx) (d : Nat) (σ : Array (Option Sx)) : Option (Array (Option Sx)) :=
  match pat, t with
  | hole i, t =>
    if hasLooseVarBelow d t then none
    else
      let v := lower d t
      match σ[i]? with
      | some (some w) => if w == v then some σ else none
      | some none => some (σ.set! i (some v))
      | none => none
  | atom a, atom b => if a == b then some σ else none
  | var i, var j => if i == j then some σ else none
  | lam p, lam b => matchAt p b (d + 1) σ
  | app pf pa, app tf ta => do matchAt pa ta d (← matchAt pf tf d σ)
  | _, _ => none

/-- Abstraction arguments that stand for the body of a binder (`(L:x:d ty #i)`): the binder
tokens (`L:x:d`, innermost last) to wrap the argument in, so that it decodes as `fun x => …`. -/
partial def binderHoles (pat : Sx) (acc : Std.HashMap Nat (Array String) := {}) :
    Std.HashMap Nat (Array String) :=
  let (h, args) := spine pat
  let acc := args.foldl (fun acc a => binderHoles a acc) acc
  let acc := match pat with | lam b => binderHoles b acc | _ => acc
  match h, args.back? with
  | atom tok, some last =>
    let parts := tok.splitOn ":"
    let names : Array String := match parts with
      | "L" :: n :: _ | "P" :: n :: _ | "H" :: n :: _ => #[n]
      | "K" :: _ :: ns :: _ => if ns.isEmpty then #[] else (ns.splitOn ",").toArray
      | _ => #[]
    if names.isEmpty then acc else
    -- peel the binders the pattern itself has
    let rec peel (x : Sx) (j : Nat) : Option (Nat × Nat) :=
      match x with
      | lam b => if j < names.size then peel b (j + 1) else none
      | hole i => some (i, j)
      | _ => none
    match peel last 0 with
    | some (i, j) => acc.insert i ((names.extract j names.size).map (s!"L:{·}:d"))
    | none => acc
  | _, _ => acc

/-- Wrap `(lam … b)` in the binder tokens `toks` (types dropped). -/
partial def wrapBinders (toks : List String) (x : Sx) : Sx :=
  match toks, x with
  | t :: ts, lam b => mkApps (atom t) #[underscore, lam (wrapBinders ts b)]
  | _, x => x

/-- Abstraction arguments in order of first appearance (pre-order). Stitch numbers them from
the right; the learned lemma takes them in this order, so that, e.g., a motive comes before the
proof whose type mentions it. -/
partial def holeOrder (pat : Sx) (acc : Array Nat := #[]) : Array Nat :=
  match pat with
  | hole i => if acc.contains i then acc else acc.push i
  | lam b => holeOrder b acc
  | app f a => holeOrder a (holeOrder f acc)
  | _ => acc

/-- Rewrite every use of `pat` (arity `arity`) in `t` to `(fn args*)`, outermost first, with the
arguments in the order `order` (hole indices). -/
partial def rewrite (pat : Sx) (arity : Nat) (fn : String) (t : Sx)
    (order : Array Nat := (Array.range arity)) : Sx × Nat :=
  match matchAt pat t 0 (Array.replicate arity none) with
  | some σ =>
    let bh := binderHoles pat
    -- rewrite inside the arguments first, then wrap binder arguments (`fun x => …`)
    let (args', n) := order.foldl (fun (acc, n) i =>
      let (a', k) := rewrite pat arity fn ((σ[i]?.getD none).getD underscore) order
      (acc.push (wrapBinders ((bh.get? i).getD #[]).toList a'), n + k)) (#[], 0)
    (mkApps (.atom fn) args', n + 1)
  | none =>
    match t with
    | lam b => let (b', n) := rewrite pat arity fn b order; (lam b', n)
    | app f a =>
      let (f', n) := rewrite pat arity fn f order
      let (a', m) := rewrite pat arity fn a order
      (app f' a', n + m)
    | t => (t, 0)

partial def atoms (e : Sx) (acc : Std.HashMap String Nat := {}) : Std.HashMap String Nat :=
  match e with
  | atom a => acc.insert a (acc.getD a 0 + 1)
  | lam b => atoms b acc
  | app f a => atoms a (atoms f acc)
  | _ => acc

partial def countApps : Sx → Nat
  | app f a => 1 + countApps f + countApps a
  | lam b => countApps b
  | _ => 0

/-- Approximate printed length (characters) of a token, for Stitch's cost model: Stitch then
optimizes roughly the source-size measure that is reported. -/
partial def tokenChars (tok : String) : Nat :=
  let parts := tok.splitOn ":"
  let payload := unesc (":".intercalate (parts.drop 1))
  let nameLen (s : String) : Nat :=
    -- printed names are usually shortened to their last component(s)
    let cs := (s.splitOn "|").headD s |>.splitOn "."
    (cs.getLastD s).length + (if cs.length > 1 then 2 else 0)
  let notationNames : List String := ["HAdd.hAdd", "HSub.hSub", "HMul.hMul", "HDiv.hDiv", "HMod.hMod",
    "HPow.hPow", "HAppend.hAppend", "HSMul.hSMul", "HVAdd.hVAdd", "Eq", "Ne", "LE.le", "LT.lt",
    "GE.ge", "GT.gt", "And", "Or", "Iff", "Not", "Neg.neg", "Inv.inv", "List.cons",
    "Membership.mem", "Function.comp", "Max.max", "Min.min", "Exists", "HEq", "Prod.mk",
    "Eq.mpr", "OfNat.ofNat"]
  match parts.headD "" with
  | "c" | "C" =>
    let (nm, code) := match payload.splitOn "|" with
      | [a] => (a, "")
      | a :: b => (a, "|".intercalate b)
      | [] => (payload, "")
    let code := if code.startsWith "@" then (code.drop 1).toString else code
    if code == "a" then 2                                  -- ⟨…⟩
    else if code.startsWith "d:" then                      -- x.field
      ((code.drop 2).toString.splitOn ":").headD "" |>.length |> (· + 1)
    else if nm == "id" || nm == "congrArg" then 1          -- inside `rw [h]`
    else if notationNames.contains nm then 3
    else nameLen nm
  | "L" => (unesc (parts.getD 1 "")).length + 2
  | "P" => (unesc (parts.getD 1 "")).length + 6
  | "H" => (unesc (parts.getD 1 "")).length + 9
  | "T" => payload.length + 3
  | "K" => (unesc (parts.getD 1 "")).length + 2
  | "W" => 9
  | "Q" =>
    -- an opaque type: the printed length of what it stands for
    match parse payload with
    | .ok t => (atoms t).fold (fun acc a k => acc + k * tokenChars a) 0 + countApps t
    | .error _ => payload.length / 4
  | "S" => 4
  | "n" | "r" => payload.length
  | "s" => payload.length + 2
  | _ => 1

/-- Shift the free variables (≥ `c`) of `e` up by `k`. -/
partial def shift (k : Nat) (e : Sx) (c : Nat := 0) : Sx :=
  match e with
  | var i => if i ≥ c then var (i + k) else var i
  | lam b => lam (shift k b (c + 1))
  | app f a => app (shift k f c) (shift k a c)
  | e => e

/-- Substitute `args` for the holes of an abstraction body. -/
partial def instantiate (body : Sx) (args : Array Sx) (d : Nat := 0) : Sx :=
  match body with
  | hole i => shift d (args[i]?.getD underscore)
  | lam b => lam (instantiate b args (d + 1))
  | app f a => app (instantiate f args d) (instantiate a args d)
  | e => e

/-- Inline the abstractions in `defs` (name ↦ body, arity): `(fn_3 a b)` becomes fn_3's body with
`a`, `b` for `#0`, `#1`. Used for the abstractions that were not accepted. -/
partial def inline (defs : Std.HashMap String (Sx × Nat)) (e : Sx) : Sx :=
  let (h, args) := spine e
  let args := args.map (inline defs)
  match h with
  | atom a =>
    match defs.get? a with
    | some (body, n) =>
      let r := inline defs (instantiate body (args.extract 0 n))
      mkApps r (args.extract n args.size)
    | none => mkApps h args
  | lam b => mkApps (lam (inline defs b)) args
  | _ => mkApps h args

partial def mentions (s : String) : Sx → Bool
  | atom a => a == s
  | lam b => mentions s b
  | app f a => mentions s f || mentions s a
  | _ => false

end Sx

end Paclib
