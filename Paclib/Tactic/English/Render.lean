import Paclib.Tactic.English.Phrases

/-!
# `paclib english`: statements

Turns what Lean has checked into English. It works on the expression that Lean made, and not on the text of the file, so it knows the type of
everything. There is nothing random in it, and no language model: the same statement always gives the same text.

* `term` writes an object: `f(x) + 1`.
* `noun` writes a type as the noun for its elements: "finite subset of `α`". `symbol` writes it as a set: `α`.
* `prop` writes a proposition as a clause: "for every `x ∈ s`, `f(x) = 0`".
* `intros` writes the variables and hypotheses of a statement as sentences: "Let `G` be a group. Suppose that …".

What has no phrase stays in Lean, and is counted in `St.missing`.
-/

namespace Paclib.English

open Lean Meta

structure Ctx where
  phrases : Phrases
  /-- the long facts that a proof refers to, by what they say. Each gets a number, like an equation -/
  used : Std.HashSet String := {}
  /-- in a proof, and not in a statement -/
  inProof : Bool := false
  /-- the definitions that a formula of this declaration calls by their name in Lean. Then it does that everywhere -/
  named : NameSet := {}
  /-- also between words, for what such a name stands for -/
  brief : Bool := false
  /-- what is known at this place of a proof -/
  scope : Option LocalContext := none
  /-- the letters for sets, by the text of the set -/
  letters : Std.HashMap String String := {}
  /-- the letters for functions, by `Named.key` -/
  maps : Std.HashMap String String := {}

/-- A set `{x | p}` in a proof. -/
structure NamedSet where
  /-- the text of the set, with the same name for all bound variables -/
  key : String
  /-- the text with the names that it has -/
  said : Array String := #[]
  /-- "the set of all `x` that …" -/
  long : Doc
  /-- a fact is used for this set, and only a letter can say that -/
  isNeeded : Bool := false
deriving Inhabited

/-- An object that a formula calls by its name in Lean, because its phrase has words: `finRotate` n for "the rotation of `{0, …, n − 1}` by one place". -/
structure Named where
  name : Name
  short : String
  long : Doc
  /-- for a letter: `π : M → M / K`. Then `long` is what the function is. -/
  arrow : Option Doc := none
  /-- what the letter stands for, with the letters to choose from -/
  key : String := ""
  letters : Array String := #[]
  /-- what is below the letter -/
  sub : String := ""
  /-- `long` is a sentence about the formula `short` -/
  isOnce : Bool := false
  /-- the variables in it are known at this place of the proof -/
  isKnown : Bool := false
deriving Inhabited

/-- What is explained only once. -/
def Named.id (n : Named) : Name := if n.key.isEmpty then n.name else .str .anonymous n.key

structure St where
  /-- the definitions without a phrase, and how often they came up -/
  missing : Std.HashMap Name Nat := {}
  /-- the numbers of the facts that have one, by what they say -/
  given : Std.HashMap String Nat := {}
  /-- how many numbers there are -/
  count : Nat := 0
  /-- what the names in formulas stand for -/
  names : Array Named := #[]
  /-- the sets of a proof -/
  sets : Array NamedSet := #[]

abbrev E := ReaderT Ctx (StateRefT St MetaM)

/-- A part of a sentence, and how tightly it binds. For an object that is Lean's precedence. For a proposition it is 10 for a single
statement, 6 for `and`, 5 for `or`, and 2 for what goes on to the end of the sentence, such as `if`. -/
structure Out where
  doc : Doc
  prec : Nat := 1000
deriving Inhabited

def Out.words (d : Doc) : Out := { doc := d, prec := 1 }

/-- `(…)` if `o` binds less tightly than `p`. -/
def Out.at (o : Out) (p : Nat) : Doc :=
  if o.prec < p then (if o.doc.isMath then math "(" ++ o.doc ++ math ")" else text "(" ++ o.doc ++ text ")") else o.doc

/-- A name of Lean is between these two characters, first as the text has it, and then in full, with the third one between them. A page can use that to show what the
name stands for, or to write something else. -/
def nameStart : Char := '\x02'
def nameEnd : Char := '\x03'
def nameFull : Char := '\x04'

def shortName (n : Name) : String :=
  let s := ((privateToUserName? n).getD n).toString (escape := false)
  if s.startsWith "Paclib." then (s.drop 7).toString else s

def marked (s : String) (n : Name) : String := (((("".push nameStart) ++ s).push nameFull) ++ shortName n).push nameEnd

/-- The name of a lemma or a definition in a text. -/
def leanName (n : Name) : Doc := lean (marked (shortName n) n)

/-- The definition `n` in a formula, by the last part of its name. -/
def mathName (n : Name) : Doc :=
  let s := match (privateToUserName? n).getD n with
    | .str _ s => s
    | n => n.toString (escape := false)
  math (marked s n)

def Doc.hasName (d : Doc) : Bool := d.any fun (k, s) => k == .math && s.contains nameStart

/-- A formula in plain text, as in a block of code: `x^(n + 1)`. `scripts/english/text.py` does the same. -/
def plain (s : String) : String := Id.run do
  let mut out := ""
  let mut stack : List (Bool × String) := []
  let cs := s.toList.toArray
  let mut i := 0
  while i < cs.size do
    let c := cs[i]!
    if (c == '^' || c == '_') && cs[i + 1]? == some '{' then
      stack := (true, out.push c) :: stack
      out := ""
      i := i + 2
      continue
    if c == '{' then stack := (false, "") :: stack
    if c == '}' then
      if let (isPower, before) :: rest := stack then
        stack := rest
        if isPower then
          if out == "−1" then
            out := (before.dropEnd 1).toString ++ "⁻¹"
            i := i + 1
            continue
          out := before ++ (if out.length == 1 || out.all Char.isAlphanum || (out.startsWith "⌊" && out.endsWith "⌋" && (out.splitOn "⌊").length == 2) then out else "(" ++ out ++ ")")
          i := i + 1
          continue
    if c == nameFull then
      while i < cs.size && cs[i]! != nameEnd do i := i + 1
    if c != '$' && c != '`' && c != nameStart && c != nameFull then out := out.push c
    i := i + 1
  return out

/-- How long a text is on the page. -/
def width (d : Doc) : Nat := (plain d.render).length

def joinWith (sep last : Doc) (ds : Array Doc) : Doc :=
  if h : ds.size = 0 then #[] else Id.run do
    let mut out := ds[0]
    for i in [1:ds.size] do out := out ++ (if i + 1 == ds.size then last else sep) ++ ds[i]!
    return out

/-- "`¬p(x)`" for "`p(x)` does not hold". Next to other facts, "`q(x)` and `p(x)` does not hold" could be about both. -/
def besideOthers (ds : Array Doc) : Array Doc := if ds.size < 2 then ds else ds.map fun d => match d with
  | #[(.math, x), (.text, s)] => if s == " does not hold" then math ("¬" ++ x) else d
  | _ => d

/-- "A, B and C" -/
def listOf (ds : Array Doc) : Doc := joinWith ", " " and " (besideOthers ds)

def isLetterFor (c : Char) : Bool := c.isAlpha

/-- "a" or "an", by the sound of what follows. -/
def article (d : Doc) : String :=
  let (k, s) : Kind × String := d[0]?.getD (.text, "")
  let word := String.ofList ((s.toList.dropWhile (fun c => c == '(' || c == '{')).takeWhile Char.isAlpha)
  let vowel : Bool := match word.toList with
    | [] => s.startsWith "8"
    | [c] => "AEFHILMNORSXaefhilmnorsx".toList.contains c
    | c :: _ => if k == .text then "aeiouAEIOU".toList.contains c && !word.startsWith "uni" && !word.startsWith "one" && !word.startsWith "Eu"
        else "aeiouAEIOU".toList.contains c
  if vowel then "an " else "a "

/-- Without the "a" or "an" at the start. -/
def dropArticle (d : Doc) : Doc :=
  match (d[0]? : Option (Kind × String)) with
  | some (.text, s) => if s.startsWith "a " then text (s.drop 2).toString ++ d.extract 1 d.size
    else if s.startsWith "an " then text (s.drop 3).toString ++ d.extract 1 d.size else d
  | _ => d

/-- The noun for the elements of a type. -/
structure Noun where
  before : Doc := #[]
  one : String
  many : String
  after : Doc := #[]
  /-- what follows the plural, if that is different -/
  afterMany : Option Doc := none
  /-- the set, for "element of …" -/
  elem : Option Doc := none
deriving Inhabited

def Noun.sing (n : Noun) : Doc := n.before ++ text n.one ++ n.after
def Noun.plur (n : Noun) : Doc := n.before ++ text n.many ++ n.afterMany.getD n.after
def Noun.a (n : Noun) : Doc := text (article n.sing) ++ n.sing

def commaMath (names : Array String) : Doc := math (", ".intercalate names.toList)
def andMath (names : Array String) : Doc := listOf (names.map math)

/-- "finite subset `s` of `α`", or `x ∈ α`. -/
def Noun.named (n : Noun) (names : Array String) : Doc :=
  match n.elem with
  | some s => if s.isMath then commaMath names ++ math " ∈ " ++ s
    else if names.size == 1 then text "element " ++ andMath names ++ text " of " ++ s else text "elements " ++ andMath names ++ text " of " ++ s
  | none => n.before ++ text (if names.size == 1 then n.one else n.many) ++ text " " ++ andMath names ++ (if names.size == 1 then n.after else n.afterMany.getD n.after)

/-- Whether `named` needs "a" or "every" in front of a noun. -/
def Noun.isSet (n : Noun) : Bool := (n.elem.map Doc.isMath).getD false

/-- Take facts such as "`m` is maximal" into the noun: "maximal ideal". The answer also has the facts that are left. -/
def Noun.absorb (n : Noun) (name : String) (facts : Array Out) : Noun × Array Out := Id.run do
  if n.elem.isSome then return (n, facts)
  let mut words := #[]
  let mut left := #[]
  for o in facts do
    if let #[(.math, x), (.text, s)] := o.doc then
      if x == name && s.startsWith " is " && !((s.drop 4).toString.contains ' ') && !(s.drop 4).toString.startsWith "not" then
        words := words.push (s.drop 4).toString
        continue
    left := left.push o
  return ({ n with before := text (String.join (words.toList.map (· ++ " "))) ++ n.before }, left)

def cleanName (n : Name) : String :=
  let s := n.eraseMacroScopes.toString (escape := false)
  let s := s.replace "✝" "" |>.replace "inst" "i"
  if s == "" || s == "[anonymous]" then "x" else s

def miss (n : Name) : E Unit := modify fun s => { s with missing := s.missing.insert n (s.missing.getD n 0 + 1) }

/-- How Lean prints it, on one line. -/
def leanText (e : Expr) : E Doc := do
  let f ← withOptions (fun o => (o.setBool `pp.proofs false).setBool `pp.mvars false) (ppExpr e)
  let s := " ".intercalate (((f.pretty 100000).replace "\n" " ").splitOn " " |>.filter (· != ""))
  return lean (if s.length > 160 then (s.take 150).toString ++ " …" else s)

/-- The explicit arguments, and the others by their name. -/
def splitArgs (e : Expr) : E (Array Expr × Array (Name × Expr)) := do
  let some c := e.getAppFn.constName? | return (e.getAppArgs, #[])
  let some ci := (← getEnv).find? c | return (e.getAppArgs, #[])
  let mut ty := ci.type
  let mut out := #[]
  let mut named := #[]
  for a in e.getAppArgs do
    match ty with
    | .forallE n _ b bi =>
      if bi.isExplicit then out := out.push a else named := named.push (n, a)
      ty := b
    | _ => out := out.push a
  return (out, named)

def natLit? (e : Expr) : Option Nat :=
  match e.consumeMData with
  | .lit (.natVal n) => some n
  | e => if e.isAppOfArity ``OfNat.ofNat 3 then (match e.getArg! 1 with | .lit (.natVal n) => some n | _ => none)
    else if e.isConstOf ``Nat.zero then some 0 else none

abbrev Bindings := Array (String × Expr)

/-- Use a name for a bound variable that means nothing else in `body`. -/
def freshFor (n : Name) (body : Expr) : MetaM Name := do
  let n := if n.isAnonymous || n.hasMacroScopes then n.eraseMacroScopes else n
  let n := if n.isAnonymous then `x else n
  let mut used : Array String := #[]
  for f in (collectFVars {} body).fvarIds do
    -- the name of a condition is never written
    if (← isClass? (← f.getType)).isNone then used := used.push (cleanName (← f.getUserName))
  let base := cleanName n
  if !used.contains base then return .mkSimple base
  for i in ["'", "''", "₁", "₂", "₃", "₄", "₅"] do
    if !used.contains (base ++ i) then return .mkSimple (base ++ i)
  return .mkSimple base

/-- `f` applied to a new variable. -/
def openFun {α : Type} (f : Expr) (hint : Name) (k : Expr → Expr → E α) : E α := do
  let f := f.consumeMData
  match f with
  | .lam n t b _ => do
    -- a variable that is not used may have any name
    let n ← freshFor (if n.isInternal || n.eraseMacroScopes.isAnonymous then hint else n) b
    withLocalDeclD n t fun x => k x (b.instantiate1 x).headBeta
  | _ =>
    let ty ← whnf (← inferType f)
    match ty with
    | .forallE n t _ _ =>
      let n ← freshFor (if n.isInternal || n.eraseMacroScopes.isAnonymous || n.hasMacroScopes then hint else n) f
      withLocalDeclD n t fun x => k x (mkApp f x).headBeta
    | _ => throwError "not a function"

/-- What `Coe` and the like put around an object. -/
partial def stripFun (e : Expr) : Expr :=
  -- `DFunLike.coe f x y` is `f x y`. The result has no type, so it is only for finding a phrase
  if e.isAppOf `DFunLike.coe && e.getAppNumArgs ≥ 5 then stripFun (mkAppN (e.getArg! 4) (e.getAppArgs.extract 5 e.getAppNumArgs)) else e

mutual

/-- Match `e` with a pattern, and go on with what its names stand for. -/
partial def matchPat {α : Type} (p : Pat) (e : Expr) (bs : Bindings) (k : Bindings → E (Option α)) : E (Option α) := do
  let e := e.consumeMData
  match p with
  | .wild => k bs
  | .var n => match bs.find? (·.1 == n) with
    | some (_, e') => if ← withReducible (isDefEq e e') then k bs else return none
    | none => k (bs.push (n, e))
  | .lit n => if natLit? e == some n then k bs else return none
  | .app c ps =>
    let e := stripFun e
    if e.getAppFn.constName? != some c then return none
    let (args, _) ← splitArgs e
    if args.size != ps.size then return none
    matchPats ps.toList args.toList bs k
  | .fn xs b => matchFn xs.toList b e bs k

partial def matchFn {α : Type} (xs : List String) (b : Pat) (e : Expr) (bs : Bindings) (k : Bindings → E (Option α)) : E (Option α) := do
  match xs with
  | [] => matchPat b e bs k
  | x :: xs =>
    let isFn := e.eta.isLambda || (← whnf (← inferType e)).isForall
    if !isFn then return none
    openFun e (.mkSimple x) fun v body => matchFn xs b body (bs.push (x, v)) k

partial def matchPats {α : Type} (ps : List Pat) (es : List Expr) (bs : Bindings) (k : Bindings → E (Option α)) : E (Option α) := do
  match ps, es with
  | [], _ => k bs
  | p :: ps, e :: es => matchPat p e bs fun bs => matchPats ps es bs k
  | _, [] => return none

end

/-- Match a definition with its arguments. `k` also gets the arguments that are left. -/
def matchPattern {α : Type} (p : Pattern) (e : Expr) (bs : Bindings) (k : Bindings → Array Expr → E (Option α)) : E (Option α) := do
  if e.getAppFn.constName? != some p.head then return none
  let (args, named) ← splitArgs e
  if args.size < p.args.size then return none
  let mut ps := p.args.toList
  let mut es := (args.extract 0 p.args.size).toList
  for (n, q) in p.named do
    let some (_, a) := named.find? (·.1 == n) | return none
    ps := ps ++ [q]
    es := es ++ [a]
  matchPats ps es bs fun bs => do
    for (c, a) in p.conds do
      let some (_, x) := bs.find? (·.1 == a) | return none
      let some t ← (try some <$> (mkAppM c #[x] : MetaM Expr) catch _ => pure none) | return none
      if (← synthInstance? t).isNone then return none
    k bs (args.extract p.args.size args.size)

/-- The relations that can stand right after a bound variable: "for every `x ≤ a`". -/
def relations : List String := ["∈ ", "≤ ", "< ", "≥ ", "> ", "⊆ ", "≠ ", "⊂ ", "∉ "]

/-- A proposition as a part of a sentence: "for all `x ∈ s`", and what holds for them. -/
structure Clause where
  /-- what it says as a whole. Two facts with the same key are the same -/
  key : String
  pre : Doc := #[]
  body : Out
  whole : Doc := #[]
deriving Inhabited

/-- "`a = a`", for a fact about another form of the same formula. -/
def Clause.isTrivial (c : Clause) : Bool :=
  c.pre.isEmpty && c.body.doc.isMath && match (String.join (c.body.doc.toList.map (·.2))).splitOn " = " with
    | [a, b] => a == b
    | _ => false

def startsWith (d : Doc) (ws : List String) : Bool := match (d[0]? : Option (Kind × String)) with
  | some (.text, s) => ws.any fun w => s.startsWith w
  | _ => false

/-- "we have `x = y`" -/
def having (d : Doc) : Doc :=
  -- the number of a fact can come after it
  if startsWith d ["there is a contradiction"] then text ("we have" ++ ((d[0]?.map (·.2)).getD "" |>.drop 8).toString) ++ d.extract 1 d.size
  else if startsWith d ["there ", "if ", "for ", "exactly ", "it is "] then d
  -- "we have `x ∈ s` and `y ∈ s`", but "we have that `y` can be reached from `x`"
  else if d.all fun (k, s) => k == .math || (k == .text && ([" and ", ", ", ", and ", " or ", ", or "].contains s || !s.any (·.isAlpha))) then text "we have " ++ d
  else text "we have that " ++ d

/-- `d` without the "we have" of `having`. -/
def withoutHaving (d : Doc) : Doc := match (d[0]? : Option (Kind × String)) with
  | some (.text, s) =>
    if s.startsWith "we have a contradiction" then text ("this is" ++ (s.drop 7).toString) ++ d.extract 1 d.size
    else if s.startsWith "we have that " then text (s.drop 13).toString ++ d.extract 1 d.size
    else if s.startsWith "we have " then text (s.drop 8).toString ++ d.extract 1 d.size else d
  | _ => d

/-- `(…)` like `Out.at`, but not for "for all …" and "there exists …" before a comma. -/
def Out.before (o : Out) (p : Nat) : Doc := if startsWith o.doc ["for ", "there "] && (o.doc.render.splitOn " if and only if ").length == 1 then o.doc else o.at p

/-- "for all `i ∈ s` with `r(i, j)`, we have `j ∈ s`". A formula after a condition would look like one more condition. -/
def quantifying (pre body : Doc) : Doc :=
  let isMath (x : Option (Kind × String)) : Bool := match x with | some (.math, _) => true | _ => false
  let needs := isMath body[0]? && ([" such that ", "if "].any fun w => (pre.render.splitOn w).length > 1) || isMath pre.back? && isMath body[0]? && (pre.render.splitOn " with ").length > 1
  pre ++ text ", " ++ (if needs then having body else body)

def Clause.claim (c : Clause) : Doc := if c.pre.isEmpty then having c.body.doc else c.pre ++ text ", " ++ having c.body.doc

def isAux (n : Name) : Bool :=
  n.isInternalDetail || (match n with
    | .str _ s => ["rec", "casesOn", "recOn", "brecOn", "below", "ndrec", "mpr_prop", "noConfusion"].contains s || s.startsWith "match_"
    | _ => false)

/-- "`a` is prime" and "`b` is prime" as "`a` and `b` are prime". -/
def together (ps : Array Out) : Array Out := Id.run do
  let mut out : Array (Out × Array Doc × String) := #[]
  for o in ps do
    if let #[(.math, x), (.text, s)] := o.doc then
      if s.startsWith " is " && !s.startsWith " is a" && !(x.toList.contains ' ') then
        if let some (o', xs, s') := out.back? then
          if s' == s then
            out := out.pop.push (o', xs.push (math x), s)
            continue
        out := out.push (o, #[math x], s)
        continue
    out := out.push (o, #[], "")
  return out.map fun (o, xs, s) => if xs.size > 1 then { o with doc := listOf xs ++ text (" are " ++ (s.drop 4).toString) } else o

/-- "A, B and C". What goes on to the end of a sentence, such as "for every `x ∈ s`, …", comes last:
"A, for every …, and for every …". Inside a sentence, with `inside`, that is "and for every" each time. -/
def factList (ps : Array Out) (inside : Bool := false) : Doc := Id.run do
  let ps := together ps
  let isFor (o : Out) : Bool := startsWith o.doc ["for ", "if "]
  let simple := ps.filter (·.prec ≥ 7)
  if simple.size == ps.size then return listOf (ps.map (·.doc))
  let others := ps.filter (fun o => o.prec < 7 && !isFor o) ++ ps.filter (fun o => o.prec < 7 && isFor o)
  let simple := (simple.zip (if ps.size < 2 then simple.map (·.doc) else (besideOthers ((simple.map (·.doc)).push #[])).pop)).map fun (o, d) => { o with doc := d }
  if !inside then return joinWith ", " ", and " ((simple ++ others).map (·.doc))
  return joinWith ", and " ", and " ((if simple.isEmpty then #[] else #[joinWith ", " ", " (simple.map (·.doc))]) ++ others.map (·.doc))

/-- The kinds of variables: conditions on a type class, facts, and objects. -/
inductive Role | cond | fact | obj
deriving BEq, Inhabited

def roleOf (x : Expr) : MetaM Role := do
  let t ← instantiateMVars (← inferType x)
  if (← isClass? t).isSome then return .cond
  if ← isProp t then return .fact
  return .obj

/-- Two objects with the same name get different names: `cases` can make `a` and `a`, and we write `a` and `a'`. -/
def apart (lctx : LocalContext) : MetaM LocalContext := do
  let mut seen : Std.HashSet String := {}
  let mut all : Std.HashSet String := {}
  let mut out := lctx
  for d in lctx do if !d.isImplementationDetail && (← roleOf d.toExpr) == .obj then all := all.insert (cleanName d.userName)
  for d in lctx do
    if d.isImplementationDetail || (← roleOf d.toExpr) != .obj then continue
    let mut s := cleanName d.userName
    if seen.contains s then
      while all.contains s do s := s ++ "'"
      out := out.setUserName d.fvarId (.mkSimple s)
    seen := seen.insert s
    all := all.insert s
  return out

/-- The variables `xs` of `e` get other names than the ones that `e` is about, and than each other. Variables that `e` does not mention do not count, so a
fact reads the same everywhere. -/
def distinct (e : Expr) (xs : Array Expr) : MetaM LocalContext := do
  let mut lctx ← getLCtx
  let mut seen : Std.HashSet String := {}
  for x in (collectFVars {} e).fvarIds do if (← roleOf (.fvar x)) == .obj then seen := seen.insert (cleanName (← x.getUserName))
  for x in xs do
    if (← roleOf x) != .obj then continue
    let mut n := cleanName (← x.fvarId!.getUserName)
    if seen.contains n then
      while seen.contains n do n := n ++ "'"
      lctx := lctx.setUserName x.fvarId! (.mkSimple n)
    seen := seen.insert n
  return lctx

/-- The variables from `j` on that have the type `t`. In a `do` block a `←` in a condition runs before the rest of the condition, so this is a
function. -/
partial def sameType (xs : Array Expr) (t : Expr) (j : Nat) : MetaM Nat := do
  if h : j < xs.size then
    if (← inferType xs[j]) == t then return ← sameType xs t (j + 1)
  return j

partial def notObj (xs : Array Expr) (j : Nat) : MetaM Nat := do
  if h : j < xs.size then
    if (← roleOf xs[j]) != .obj then return ← notObj xs (j + 1)
  return j

/-- A long fact gets a number, and a proof refers to it by that. Others are written again. -/
def isLong (d : Doc) : Bool := width d > 100

/-- With the same name for all bound variables. -/
def anonymous (e : Expr) : MetaM Expr := Core.transform e (pre := fun e => match e with
  | .lam _ t b i => return .continue (some (.lam `x t b i))
  | .forallE _ t b i => return .continue (some (.forallE `x t b i))
  | _ => return .continue)

mutual

/-- What identifies a fact: its text, with the same names for bound variables everywhere. -/
partial def keyOf (e : Expr) : E String := do
  let old ← get
  let k ← withReader ({ · with used := {}, inProof := true, named := {}, letters := {}, scope := none }) do return (← prop (← anonymous (← instantiateMVars e))).doc.render
  set old
  return k

/-- The fact `o`, which is `e`, with a number if a proof refers to it by that. -/
partial def numbered (e : Expr) (o : Out) : E Out := do
  if (← read).used.isEmpty then return o
  let key ← keyOf e
  if !(← read).used.contains key || (← get).given.contains key then return o
  let k := (← get).count + 1
  modify fun s => { s with given := s.given.insert key k, count := k }
  return { o with doc := o.doc ++ text s!" ({k})" }

/-- Write the phrase `p` with the arguments `bs`. -/
partial def fill (p : Phrase) (bs : Bindings) (plural : Bool := false) (isClaim : Bool := false) : E Out := do
  if let #[.slot _ n _] := p.pieces then
    if let some (_, e) := bs.find? (·.1 == n) then return ← any e
  let mut d : Doc := #[]
  for h : i in [0:p.pieces.size] do
    match p.pieces[i] with
    | .lit k s => d := d.push' k s
    | .num a b => d := d.push' .text (if plural then b else a)
    | .slot k n prec =>
      let base := argName n
      let some (_, e) := bs.find? (·.1 == base) | throwError "phrases: there is no argument {n}"
      let o ← if base == n then any e else if n.endsWith "*" then return_ (Out.words (← noun e).plur) else minusOne e
      -- "`{x ∈ s | ¬p(x)}`"
      if k == .math then if let some a := (stripFun e).consumeMData.not? then if a.isApp && a.getAppFn.isFVar then
        d := d ++ math "¬" ++ (← prop a).doc
        continue
      let o ← if k == .math || (← read).brief || (← isNamed e) then symbolic e o else pure o
      -- words in the middle of words: "the function (the list of `f` followed by `g`), changed to …"
      d := d ++ (if k == .math then o.at prec else if !isClaim && o.prec == 1 && i + 1 < p.pieces.size then o.at 2 else o.doc)
  return { doc := d, prec := if p.isMath || p.prec != 1000 then p.prec else 1 }
where return_ (o : Out) : E Out := pure o

/-- The definition `c` with its arguments, as Lean writes it: `finRotate` n. -/
partial def leanApp (c : Name) (args : Array Expr) : E Out := do
  let args ← args.filterM fun a => return !(← isProof a)
  if args.isEmpty then return { doc := mathName c }
  let ds ← args.mapM fun a => do
    let d := (← symbolic a (← any a)).at 1000
    -- `f(t)` gets brackets here
    let s := plain d.render
    let isAtom := ["(", "[", "{", "|", "⌊"].any (s.startsWith ·) || !s.contains '('
    return if !d.isMath || isAtom then d else math "(" ++ d ++ math ")"
  return { doc := mathName c ++ math " " ++ joinWith (math " ") (math " ") ds, prec := 75 }

/-- The text for `Fin.val i` is that for `i`. -/
partial def behind (e : Expr) : E (Option Expr) := do
  -- only the first entry that fits
  let r ← lookup e fun en bs rest => do
    let some p := en.main | return some none
    let #[.slot _ n _] := p.pieces | return some none
    return some (if rest.isEmpty then (bs.find? (·.1 == n)).map (·.2) else none)
  return r.join

/-- Is there a formula in the text that has the definition of `e` by its name? -/
partial def isNamed (e : Expr) : E Bool := do
  if (← read).named.isEmpty then return false
  let e := stripFun (← instantiateMVars e).consumeMData.headBeta
  if let some e := ← behind e then return ← isNamed e
  let some c := e.getAppFn.constName? | return false
  let { named, phrases, .. } ← read
  if named.contains c then return true
  -- another name for a function with the same letter
  let letters (c : Name) : Array (Array String) := (phrases.single.getD c #[]).filterMap fun en => en.letter.map (·.letters)
  let ls := letters c
  return !ls.isEmpty && named.toList.any fun c => (letters c).any ls.contains

/-- `x ↦ b`, and `(x, y) ↦ b` in place of `x ↦ y ↦ b`. -/
partial def arrow (x : Doc) (b : Out) (more : Bool := true) : E Out := do
  let long : Out := { doc := x ++ math " ↦ " ++ b.at 10, prec := 10 }
  -- `x ↦ f(x)` is `f`
  if let (#[(.math, x)], #[(.math, s)]) := (x, b.doc) then
    if s.endsWith s!"({x})" then
      let f := (s.dropEnd (x.length + 2)).toString
      if f != "" && f != x && f.all (fun c => isIdentChar c || c == '.' || c == nameStart || c == nameFull || c == nameEnd) then return { doc := math f }
  if !more || b.prec != 10 then return long
  let some (.math, s) := (b.doc[0]? : Option (Kind × String)) | return long
  let v :: rest := s.splitOn " ↦ " | return long
  if rest.isEmpty then return long
  let v := if v.startsWith "(" && v.endsWith ")" then ((v.drop 1).dropEnd 1).toString else v
  -- a variable that another one hides is not used
  let x := if (v.splitOn ", ").contains (String.join (x.toList.map (·.2))) then math "_" else x
  return { doc := math "(" ++ x ++ math s!", {v}) ↦ {" ↦ ".intercalate rest}" ++ b.doc.extract 1 b.doc.size, prec := 10 }

/-- The letters that `p` has for itself, such as `x` in "the map `x ↦ r · x`", other than those of the variables that are there or in its arguments. -/
partial def freshen (p : Phrase) (bs : Bindings) : E Phrase := do
  let mut taken := (← getLCtx).foldl (init := ({} : Std.HashSet String)) fun t d => if d.isImplementationDetail then t else t.insert (cleanName d.userName)
  for q in p.pieces do
    let .slot _ n _ := q | continue
    let some (_, e) := bs.find? (·.1 == argName n) | continue
    for w in ((plain (← any e).doc.render).split fun c => !isIdentChar c || c == '_').toList do taken := taken.insert w.toString
  let mut out := p
  for (x, others) in [("x", ["y", "z", "v", "w"]), ("a", ["c", "b", "d"]), ("k", ["j", "i", "l"])] do
    if !taken.contains x then continue
    let some y := others.find? (!taken.contains ·) | continue
    let isPart (c : Char) : Bool := isIdentChar c && c != '_'
    let change (s : String) : String := Id.run do
      let mut done := ""
      let mut w := ""
      for c in s.toList do
        if isPart c then w := w.push c else
          done := (done ++ if w == x then y else w).push c
          w := ""
      return done ++ if w == x then y else w
    out := { out with pieces := out.pieces.map fun
      | .lit .math s => .lit .math (change s)
      | q => q }
  return out

/-- A letter for a function that has words for a phrase: `π(m)` for the class of `m` in `M / K`. -/
partial def lettered (e : Expr) : E (Option Out) := do
  lookup e fun en bs rest => do
    let some l := en.letter | return none
    let whole := mkAppN e.getAppFn (e.getAppArgs.extract 0 (e.getAppNumArgs - rest.size))
    let some t ← typeOf whole | return none
    let some (a, b) ← domains t | return none
    let a ← symbolic a (← symbol a)
    let b ← symbolic b (← symbol b)
    if !a.doc.isMath || !b.doc.isMath then return none
    let what := (← fill (← freshen l.what bs) bs).doc
    let some c := e.getAppFn.constName? | return none
    -- a long argument is not below the letter
    let sub ← match l.sub with
      | none => pure none
      | some n => match bs.find? (·.1 == n) with
        | none => pure none
        | some (_, r) => do
          let o ← symbolic r (← any r)
          pure (if o.doc.isMath && width o.doc ≤ 8 then some o.doc else none)
    let arrow := math " : " ++ a.at 26 ++ math " → " ++ b.at 26
    -- the phrase has all that the function depends on: "the quotient map modulo `N`"
    let same := plain (← fill (en.main.getD l.what) bs).doc.render
    let key := s!"{l.letters[0]!}{plain arrow.render}{if sub.isSome then "" else ", " ++ same}"
    let letter := (← read).maps.getD key l.letters[0]!
    let short := math (marked letter c) ++ (match sub with | some d => math "_{" ++ d ++ math "}" | none => #[])
    let str := String.join (short.toList.map (·.2))
    let inside ← instantiateMVars whole
    let isKnown := match (← read).scope with
      | some lctx => (collectFVars {} inside).fvarIds.all (lctx.contains ·)
      | none => false
    remember { name := c, short := str, long := what, arrow := some (short ++ arrow), key, letters := l.letters, sub := (sub.map fun d => plain d.render).getD "", isKnown }
    return some (← applied { doc := short } rest)
where
  /-- the domain and the codomain of a function with the type `t` -/
  domains (t : Expr) : E (Option (Expr × Expr)) := do
    let t ← whnfR t
    if let .forallE _ a b _ := t then return if b.hasLooseBVars then none else some (a, b)
    let (args, _) ← splitArgs t
    if t.isAppOf `MulAut then return args.back?.map fun a => (a, a)
    if args.size < 2 then return none
    return some (args[args.size - 2]!, args[args.size - 1]!)
  /-- the type of `e`, which can apply a homomorphism like a function -/
  typeOf (e : Expr) : E (Option Expr) := do
    let mut t ← inferType e.getAppFn
    for x in e.getAppArgs do
      t ← whnfR t
      if let .forallE _ _ b _ := t then t := b.instantiate1 x else
        let some (_, b) ← domains t | return none
        t := b
    return some t

partial def remember (n : Named) : E Unit :=
  modify fun s => if s.names.any fun m => m.name == n.name && m.short == n.short && m.key == n.key then s else { s with names := s.names.push n }

/-- What a formula has for `e`, whose text is `o`. If that has words, it is the definition in Lean: `finRotate` n. -/
partial def symbolic (e : Expr) (o : Out) : E Out := do
  if o.prec > 1 || o.doc.isMath then return o
  let e := stripFun (← instantiateMVars e).consumeMData.headBeta
  let some c := e.getAppFn.constName? | return o
  if isAux c then return o
  let some ci := (← getEnv).find? c | return o
  if let some e := ← behind e then return ← symbolic e o
  if let some o := ← lettered e then return o
  -- the arguments of the definition, and those of the function that it gives
  let mut ty := ci.type
  let mut own := #[]
  let mut more := #[]
  let mut k := 0
  -- an implicit argument that the others do not show, such as the numbers in `S.chain f (h : m ≤ n)`
  let explicit ← (← splitArgs e).1.filterM fun a => try return !(← isProof a) catch _ => pure true
  let shown ← explicit.mapM fun a => try inferType a catch _ => pure a
  let isHidden (a : Expr) : E Bool := try
      let t ← inferType a
      if t.isProp || t.isSort || (← whnfR t).getForallBody.isSort || (← isClass? t).isSome || (← isProof a) then return false
      return !shown.any fun t => (t.find? (· == a)).isSome
    catch _ => pure false
  for a in e.getAppArgs do
    match ty with
    | .forallE _ _ b bi =>
      if bi.isExplicit || (bi.isImplicit && (← isHidden a)) then own := own.push a
      ty := b
      k := k + 1
    | _ => more := more.push a
  -- what has the phrase can be a value of it, such as `Sym2.lift ⟨f, _⟩`
  for i in [0:more.size + 1] do
    let isSaid ← lookup (mkAppN e.getAppFn (e.getAppArgs.extract 0 (k + i))) fun en _ rest => return if rest.isEmpty && en.main.isSome then some () else none
    if isSaid.isSome then
      own := own ++ more.extract 0 i
      more := more.extract i more.size
      k := k + i
      break
  let short ← leanApp c own
  if !short.doc.isMath then return o
  -- after `stripFun` there may be no type
  let whole := mkAppN e.getAppFn (e.getAppArgs.extract 0 k)
  let long ← withReader ({ · with brief := true }) (try any whole catch _ => term whole)
  let str := String.join (short.doc.toList.map (·.2))
  remember { name := c, short := str, long := long.doc }
  if more.isEmpty then return short
  applied short more

/-- `e − 1`, worked out when `e` is a number or ends in one: `n + 2` gives `n + 1`. -/
partial def minusOne (e : Expr) : E Out := do
  if let some n := natLit? e then return { doc := math (toString (n - 1)) }
  if e.isAppOf ``HAdd.hAdd && e.getAppNumArgs == 6 then
    if let some n := natLit? (e.getArg! 5) then
      let a ← symbolic (e.getArg! 4) (← any (e.getArg! 4))
      if n == 1 then return a
      if n > 1 then return { doc := a.at 65 ++ math s!" + {n - 1}", prec := 65 }
  return { doc := (← symbolic e (← any e)).at 65 ++ math " − 1", prec := 65 }

/-- Try the entries for the definition at the head of `e`. -/
partial def lookup {α : Type} (e : Expr) (k : Entry → Bindings → Array Expr → E (Option α)) : E (Option α) := do
  let some c := e.getAppFn.constName? | return none
  let some es := (← read).phrases.single.get? c | return none
  for en in es do
    let r ← matchPattern en.pats[0]! e #[] (k en)
    if r.isSome then return r
  return none

/-- An object, a type or a proposition. -/
partial def any (e : Expr) : E Out := do
  let ty ← inferType e
  if ty.isProp then return ← prop e
  if (← whnfR ty).isSort then return ← symbol e
  term e

/-- `f(x, y)` -/
partial def applied (f : Out) (args : Array Expr) : E Out := do
  let args ← args.filterM fun a => return !(← isProof a)
  if args.isEmpty then return f
  let ds ← args.mapM fun a => return (← symbolic a (← any a)).doc
  return { doc := f.at 1000 ++ math "(" ++ joinWith (math ", ") (math ", ") ds ++ math ")" }

/-- `⋃_{i ∈ s} A(i)` or `⋃_{i : p(i)} A(i)`, which Lean has as a union over `i` of the union over the proofs of the condition. -/
partial def bounded (e : Expr) : E (Option Out) := do
  unless [`iSup, `iInf, `Set.iUnion, `Set.iInter].any e.isAppOf && e.appArg!.isLambda do return none
  openFun e.appArg! `x fun x b => do
    let b := b.consumeMData
    if b.getAppFn.constName? != e.getAppFn.constName? || b.getAppNumArgs != e.getAppNumArgs || !b.appArg!.isLambda then return none
    let .lam _ p d _ := b.appArg! | return none
    if d.hasLooseBVars || !(← isProp p) then return none
    let i := (← any x).doc
    let n := if p.isAppOfArity ``Not 1 then p.appArg!.consumeMData else p
    let o ← if n.isApp && n.getAppFn.isFVar then do pure { doc := (if p == n then #[] else math "¬") ++ (← prop n).doc : Out } else prop p
    if o.doc.hasName then return none
    let c := String.join (o.doc.toList.map (·.2))
    -- `i ∈ s`, or `i : p(i)`
    let c := if o.doc.isMath && relations.any (fun r => c.startsWith (plain i.render ++ " " ++ r)) then c else plain i.render ++ " : " ++ c
    let t ← term (.app e.appFn! (← mkLambdaFVars #[x] d))
    let some (.math, s) := (t.doc[0]? : Option (Kind × String)) | return none
    let j := "_{" ++ String.join (i.toList.map (·.2)) ++ "}"
    let a :: rest := s.splitOn j | return none
    if rest.isEmpty then return none
    return some { t with doc := math (a ++ "_{" ++ c ++ "}" ++ j.intercalate rest) ++ t.doc.extract 1 t.doc.size }

partial def term (e : Expr) : E Out := do
  let e₀ := (← instantiateMVars e).consumeMData.headBeta
  let e := stripFun e₀
  if let some n := natLit? e then return { doc := math (toString n) }
  if let some l ← letterOf e then return { doc := math l }
  if let some o ← bounded e then return o
  -- `(g ∘ f)(x)` is `g(f(x))`
  if e.isAppOf ``Function.comp && e.getAppNumArgs ≥ 6 then
    let as := e.getAppArgs
    return ← term (mkAppN (mkApp as[3]! (mkApp as[4]! as[5]!)) (as.extract 6 as.size)).headBeta
  -- `Fin n` adds and multiplies modulo `n`
  if e.isAppOfArity ``Fin.val 2 then
    let i := e.appArg!.consumeMData
    for op in [``HAdd.hAdd, ``HMul.hMul] do
      if i.isAppOfArity op 6 then
        let n := e.getArg! 0
        return ← term (← mkAppM ``HMod.hMod #[← mkAppM op #[← mkAppM ``Fin.val #[i.getArg! 4], ← mkAppM ``Fin.val #[i.getArg! 5]], n])
  match e with
  | .fvar f => return { doc := math (cleanName (← f.getUserName)) }
  | .mvar _ => return { doc := math "?" }
  | .lit (.strVal s) => return { doc := lean s.quote }
  | .lit (.natVal n) => return { doc := math (toString n) }
  | .sort _ => symbol e
  | .forallE .. => symbol e
  | .letE n t v b _ => withLetDecl n t v fun x => do
    let o ← any (b.instantiate1 x)
    return Out.words (o.doc ++ text ", where " ++ math (cleanName n ++ " = ") ++ (← any v).doc ++ text ",")
  | .lam .. =>
    let e' := e.eta
    if !e'.isLambda then return ← term e'
    openFun e `x fun x b => do
      if (← inferType b).isProp && !(← isProp (← inferType x)) then
        return Out.words (text "the property of " ++ (← any x).doc ++ text " that " ++ (← prop b).doc)
      if b.isLambda then
        let two ← openFun b `y fun y c => do
          if !(← inferType c).isProp || (← isProp (← inferType x)) || (← isProp (← inferType y)) then return none
          return some (Out.words (text "the relation between " ++ (← any x).doc ++ text " and " ++ (← any y).doc ++ text " that " ++ (← prop c).doc))
        if let some o := two then return o
      if ← isProof x then return ← any b
      arrow (← any x).doc (← symbolic b (← any b)) b.isLambda
  | .proj s i x =>
    let some info := getStructureInfo? (← getEnv) s | return { doc := ← leanText e }
    let some f := info.fieldNames[i]? | return { doc := ← leanText e }
    return { doc := lean (toString f) ++ math "(" ++ (← any x).doc ++ math ")" }
  | .app .. | .const .. =>
    match e.getAppFn with
    | .const c _ =>
      let r ← lookup e fun en bs rest => do
        let some p := en.main | return none
        let o ← fill p bs
        if let some q := en.once then
          if o.doc.isMath then
            remember { name := c, short := String.join (o.doc.toList.map (·.2)), long := (← fill (← freshen q bs) bs).doc, key := "once", isOnce := true }
        if rest.isEmpty then return some o
        let o ← symbolic (mkAppN e.getAppFn (e.getAppArgs.extract 0 (e.getAppNumArgs - rest.size))) o
        -- `f^k(x)`
        applied (if c == ``HPow.hPow && o.doc.isMath then { o with prec := 1000 } else o) rest
      if let some o := r then return o
      if ← isProof e₀ then return Out.words (text "a proof")
      if isAux c then return { doc := ← leanText e }
      -- a function with a phrase that is not given all its arguments
      if (← read).phrases.single.contains c && (← whnfR (← inferType e₀)).isForall then
        return ← openFun e₀ `x fun x b => do
          if (← inferType b).isProp then return Out.words (text "the property of " ++ (← any x).doc ++ text " that " ++ (← prop b).doc)
          if (← whnfR (← inferType b)) matches .forallE _ _ (.sort .zero) _ then
            return ← openFun b `y fun y c => do
              return Out.words (text "the relation between " ++ (← any x).doc ++ text " and " ++ (← any y).doc ++ text " that " ++ (← prop c).doc)
          arrow (← any x).doc (← symbolic b (← any b))
      miss c
      let (args, _) ← splitArgs e
      leanApp c args
    | .lam .. => term e.headBeta
    | f => applied (← any f) e.getAppArgs
  | _ => return { doc := ← leanText e }

/-- A type as a set. -/
partial def symbol (e : Expr) : E Out := do
  let e := (← instantiateMVars e).consumeMData.headBeta
  match e with
  | .fvar _ => term' e
  | .sort l => return Out.words (text (if l.isZero then "the set of truth values" else "the class of sets"))
  | .forallE _ a b _ =>
    if !b.hasLooseBVars && !(← isProp a) then
      return { doc := (← symbolic a (← symbol a)).at 26 ++ math " → " ++ (← symbolic b (← symbol b)).at 25, prec := 25 }
    return Out.words (text "the set of " ++ (← noun e).plur)
  | .lam .. => term e
  | _ =>
    let some c := e.getAppFn.constName? | return ← term' e
    let r ← lookup e fun en bs rest => do
      if let some p := en.symbol then return some (← applied (← fill p bs) rest)
      let some _ := en.main | return none
      return some (Out.words (text "the set of " ++ (← noun e).plur))
    if let some o := r then return o
    if isAux c then return { doc := ← leanText e }
    miss c
    let (args, _) ← splitArgs e
    leanApp c args
where
  term' (e : Expr) : E Out := do
    match e with
    | .fvar f => return { doc := math (cleanName (← f.getUserName)) }
    | .app .. =>
      if e.getAppFn.isFVar then applied (← any e.getAppFn) e.getAppArgs else return { doc := ← leanText e }
    | _ => return { doc := ← leanText e }

/-- A type as the noun for its elements. -/
partial def noun (e : Expr) : E Noun := do
  let e := (← instantiateMVars e).consumeMData.headBeta
  match e with
  | .sort l => return if l.isZero then { one := "statement", many := "statements" } else { one := "set", many := "sets" }
  | .forallE .. => funNoun e
  | _ =>
    let r ← lookup e fun en bs rest => do
      if !rest.isEmpty then return none
      let some p := en.main | return none
      let i := (p.pieces.findIdx? (· matches .num ..)).getD p.pieces.size
      let before ← fill { p with pieces := p.pieces.extract 0 i } bs
      let after ← fill { p with pieces := p.pieces.extract (i + 1) p.pieces.size } bs
      let afterMany ← fill { p with pieces := p.pieces.extract (i + 1) p.pieces.size } bs true
      let (a, b) := match p.pieces[i]? with
        | some (.num a b) => (a, b)
        | _ => ("", "")
      let elem ← match p.pieces with
        | #[.lit .text "element", .num "" "s", .lit .text " of ", .slot _ n _] => match bs.find? (·.1 == n) with
          | some (_, x) => some <$> return (← any x).doc
          | none => pure none
        | _ => pure none
      return some { before := before.doc, one := a, many := b, after := after.doc, afterMany := some afterMany.doc, elem : Noun }
    if let some n := r then return n
    let s := (← symbol e).doc
    return { one := "element", many := "elements", after := text " of " ++ s, elem := some s }

/-- "function from `α` to `β`" -/
partial def funNoun (e : Expr) : E Noun := do
  forallTelescope e fun xs b => do
    let objs ← xs.filterM fun x => return (← roleOf x) != .cond
    let dep ← objs.anyM fun x => return b.containsFVar x.fvarId! || (← isProp (← inferType x)) || (← objs.anyM fun y => return (← inferType y).containsFVar x.fvarId!)
    let isSort := (← whnfR b).isSort
    if !dep then
      let doms ← objs.mapM fun x => do inferType x
      let os ← doms.mapM symbol
      let ds := os.map (·.doc)
      let dom := if os.size == 1 then os[0]!.at 2 else joinWith (math " × ") (math " × ") (os.map (·.at 36))
      if b.isProp then
        if doms.size == 2 then
          if doms[0]! == doms[1]! then return { one := "relation", many := "relations", after := text " on " ++ ds[0]! }
          return { one := "relation", many := "relations", after := text " between " ++ listOf ds }
        if doms.size == 1 then return { one := "property", many := "properties", after := text " of " ++ (← noun doms[0]!).plur }
        return { one := "relation", many := "relations", after := text " between elements of " ++ listOf ds }
      if isSort then return { one := "family", many := "families", after := text " of sets indexed by " ++ listOf ds }
      -- an operation
      if doms.all (· == b) && doms.size == 2 then return { one := "binary operation", many := "binary operations", after := text " on " ++ ds[0]! }
      return { one := "function", many := "functions", after := text " from " ++ dom ++ text " to " ++ (← symbol b).doc }
    let who ← quantified "every " "all " xs
    if b.isProp then return { one := "relation", many := "relations", after := text ", defined for " ++ who ++ text "," }
    let n ← noun b
    let what := if n.isSet then text "an element of " ++ n.elem.get! else n.a
    let rest := who ++ text ", " ++ what
    let (after, afterMany) := (text " that gives, for " ++ rest, text " that give, for " ++ rest)
    return { one := "function", many := "functions", after, afterMany }

/-- "every `x ∈ s` and every natural number `n` with …" -/
partial def quantified (each all : String) (xs : Array Expr) : E Doc := do
  let mut groups : Array Doc := #[]
  let mut sep : Array Bool := #[]
  let mut i := 0
  while i < xs.size do
    let x := xs[i]!
    match ← roleOf x with
    | .obj =>
      -- variables of one type go together
      let t ← inferType x
      let j ← sameType xs t (i + 1)
      let names ← (xs.extract i j).mapM fun y => return cleanName (← y.fvarId!.getUserName)
      -- the facts that come next
      let k ← notObj xs j
      let mut facts : Array Out := #[]
      for y in xs.extract j k do
        if let some o ← condOrFact (← inferType y) then facts := facts.push (← numbered (← inferType y) o)
      let n ← noun t
      let mut d : Doc := #[]
      -- `x ∈ s` in place of the name
      let rel := match facts[0]? with
        | some o => match o.doc with
          | #[(.math, s)] => if names.size == 1 && relations.any (fun r => s.startsWith (names[0]! ++ " " ++ r)) then some s else none
          | _ => none
        | none => none
      match rel with
      | some s =>
        facts := facts.extract 1 facts.size
        -- "subset `t ⊆ s`", without what `s` is a subset of
        let n ← if n.before.render.endsWith "subset" && s.startsWith (names[0]! ++ " ⊆ ") then (do
            let isFinite ← (xs.extract j k).anyM fun y => return (← instantiateMVars (← inferType y)).consumeMData.getAppArgs[0]?.any (·.consumeMData.isAppOf `Finset)
            return { n with before := if isFinite then text "subset" else n.before, after := #[], afterMany := none })
          else pure n
        let isMem := s.startsWith (names[0]! ++ " ∈ ") || s.startsWith (names[0]! ++ " ∉ ")
        if n.isSet || isMem then d := text (if each == "" || !(← read).inProof then each else all) ++ math s
        else d := text (if each == "" then article n.sing else each) ++ { n with elem := none }.named #[s]
      | none =>
        if n.isSet then d := text (if names.size == 1 && !(← read).inProof then each else all) ++ n.named names
        else if (← read).inProof && names.size == 1 then
          -- "every maximal ideal `m`"
          let (n, more) := n.absorb names[0]! facts
          facts := more
          d := text (if each == "" then article n.sing else each) ++ n.named names
        else d := text (if names.size == 1 then (if each == "" then article n.sing else each) else all) ++ n.named names
      if !facts.isEmpty then
        -- nothing comes after "there is `x` such that"
        let isEnd := each == "" && k == xs.size
        facts := together facts
        d := d ++ text (if facts.all (·.doc.isMath) && !isEnd then " with " else " such that ") ++ listOf (facts.mapIdx fun i o => o.at (if isEnd && i + 1 == facts.size then 2 else 7))
      groups := groups.push d
      sep := sep.push !facts.isEmpty
      i := k
    | _ => i := i + 1
  -- a group with conditions needs a comma after it
  let mut out : Doc := #[]
  for g in [0:groups.size] do
    if g > 0 then out := out ++ text (if sep[g - 1]! then (if g + 1 == groups.size then ", and " else ", ") else if g + 1 == groups.size then " and " else ", ")
    out := out ++ groups[g]!
  return out

/-- A fact or a condition, or nothing for a condition that is left out. -/
partial def condOrFact (t : Expr) : E (Option Out) := do
  let t ← instantiateMVars t
  if ← skipped t then return none
  some <$> prop t

/-- Is this a condition that is left out? -/
partial def skipped (t : Expr) : E Bool := do
  let t := t.consumeMData
  match t with
  | .forallE n a b bi => withLocalDecl n bi a fun x => skipped (b.instantiate1 x)
  | _ =>
    let some c := t.getAppFn.constName? | return false
    let some es := (← read).phrases.single.get? c | return false
    return es.any (·.main.isNone)

/-- Does an argument of the formula `p` consist of words, like "the degree of `f`"? Then the statement is a sentence, and not a formula. But if the other side
is a formula that has a name of Lean in it, or a formula has the name of this one, then this one is called by its name too. -/
partial def isWordy (p : Phrase) (bs : Bindings) : E Bool := do
  let mut words := false
  let mut names := false
  let mut all := true
  for q in p.pieces do
    let .slot _ n _ := q | continue
    let some (_, e) := bs.find? (·.1 == argName n) | continue
    let o ← any e
    if o.doc.hasName then names := true
    if o.prec ≤ 1 && !o.doc.isMath then
      words := true
      let old ← get
      if !(← symbolic e o).doc.isMath then all := false
      set old
      if ← isNamed e then names := true
  return words && !(names && all)

/-- A phrase for a proposition. -/
partial def claim (en : Entry) (bs : Bindings) (rest : Array Expr) : E (Option Out) := do
  let some p := en.main | return none
  if let some w := en.words then
    if p.isMath && (← isWordy p bs) then return some { ← fill w bs (isClaim := true) with prec := 10 }
  let o ← applied (← fill p bs (isClaim := true)) rest
  return some { o with prec := if p.prec == 1000 || p.isMath then 10 else p.prec }

partial def prop (e : Expr) : E Out := do
  let e := (← instantiateMVars e).consumeMData.headBeta
  let e := stripFun e
  let clause (d : Doc) (p := 10) : Out := { doc := d, prec := p }
  match e with
  | .forallE .. => forallProp e
  | .letE n t v b _ => withLetDecl n t v fun x => do
    return clause (text "with " ++ math (cleanName n ++ " = ") ++ (← any v).doc ++ text ", " ++ (← prop (b.instantiate1 x)).doc) 2
  | _ =>
  let args := e.getAppArgs
  match e.getAppFn.constName?, args.size with
  | some ``True, 0 => return clause (text "it is true")
  | some ``False, 0 => return clause (text "there is a contradiction")
  | some ``And, 2 =>
    let ps := conj ``And e
    let ds ← ps.mapIdxM fun k p => return (← prop p).at (if k + 1 == ps.size then 2 else 7)
    return clause (listOf ds) 6
  | some ``Or, 2 =>
    let ps := conj ``Or e
    let ds ← ps.mapIdxM fun k p => return (← prop p).at (if k + 1 == ps.size then 2 else 6)
    return clause (joinWith ", " " or " ds) 5
  | some ``Not, 1 => neg args[0]!
  | some ``Ne, 3 => if args[0]!.isProp then return clause (text "exactly one of " ++ (← prop args[1]!).at 10 ++ text " and " ++ (← prop args[2]!).at 10 ++ text " holds") else known e
  | some ``Iff, 2 => iff args[0]! args[1]!
  | some ``Eq, 3 => if args[0]!.isProp then iff args[1]! args[2]! else known e
  | some ``Exists, 2 => existsProp e
  | some `ExistsUnique, 2 =>
    openFun args[1]! `x fun x b => do
      return clause (text "there exists exactly one " ++ dropArticle (← quantified "" "" #[x]) ++ text " such that " ++ (← prop b).doc) 2
  | some ``Nonempty, 1 =>
    let t := args[0]!
    let isSet := t.isFVar || t.isAppOf `Set.Elem || t.isAppOf ``Subtype || t.getAppFn.isFVar
    if isSet then known e else return clause (text "there exists " ++ (← noun t).a)
  | some ``Membership.mem, 5 =>
    -- `x ∈ {y | p y}` is `p x`
    let s := args[3]!.consumeMData
    if (s.isAppOfArity `Set.ofPred 2 || s.isAppOfArity `setOf 2) && !(← hasLetter s) then prop (mkApp (s.getArg! 1) args[4]!).headBeta else known e
  | some _, _ => known e
  | none, _ =>
    let o ← term e
    return { o with prec := 10 }
where
  conj (c : Name) (e : Expr) : Array Expr :=
    if e.isAppOfArity c 2 then #[e.getArg! 0] ++ conj c (e.getArg! 1).consumeMData else #[e]
  known (e : Expr) : E Out := do
    if let some o ← lookup e claim then return o
    let some c := e.getAppFn.constName? | return { doc := ← leanText e }
    if isAux c then return { doc := ← leanText e, prec := 10 }
    if e.isAppOf ``ite || e.isAppOf ``dite || e.isAppOf ``Eq.mpr then return { doc := ← leanText e, prec := 10 }
    miss c
    let (args, _) ← splitArgs e
    let args ← args.filterM fun a => return !(← isProof a)
    if args.isEmpty then return { doc := leanName c ++ text " holds", prec := 10 }
    return { doc := leanName c ++ text " holds for " ++ listOf (← args.mapM fun a => return (← any a).doc), prec := 10 }
  iff (a b : Expr) : E Out := do
    let x ← prop a
    let y ← prop b
    let isOpen := x.prec < 3 && (x.before 3).render == x.doc.render
    return { doc := x.before 3 ++ text (if isOpen then ", if and only if " else " if and only if ") ++ y.at (if b.isAppOfArity ``Iff 2 then 3 else 2), prec := 2 }

/-- What a set `{x | p}` of a proof is called, if it is too long for a formula and has no variable that only its sentence knows. It is counted. -/
partial def letterOf (e : Expr) : E (Option String) := do
  if !(e.isAppOfArity `Set.ofPred 2 || e.isAppOfArity `setOf 2) || !(← read).inProof then return none
  let some lctx := (← read).scope | return none
  if !(collectFVars {} e).fvarIds.all (lctx.contains ·) then return none
  let some (key, _) ← setKey (← anonymous e) | return none
  if let some l := (← read).letters.get? key then return some l
  let some (said, isWordy) ← setKey e | return none
  if !isWordy && said.length < 25 then return none
  if (← get).sets.any (·.key == key) then modify fun s => { s with sets := s.sets.map fun n => if n.key == key && !n.said.contains said then { n with said := n.said.push said } else n }
  else
    let long ← openFun (e.getArg! 1) `x fun x p => do
      let name := cleanName (← x.fvarId!.getUserName)
      let n ← noun (← inferType x)
      let head := text "the set of all " ++ (if n.isSet then n.named #[name] else { n with one := n.many, after := n.afterMany.getD n.after }.named #[name])
      let o ← prop p
      -- "all `x` that can be reached from `i`", if `x` does not come up again
      let rest := o.doc.extract 1 o.doc.size
      let isThat := match o.doc[0]?, (rest[0]? : Option (Kind × String)) with
        | some (.math, m), some (.text, s) => m == name && s.startsWith " " && !s.startsWith " and" && !s.startsWith " or" && o.prec ≥ 7 && !rest.any fun (k, s) => k == .math && ((s.split fun c => !c.isAlphanum && c != '\'').toList.map (·.toString)).contains name
        | _, _ => false
      if !isThat then return head ++ text (if o.doc.isMath then " with " else " such that ") ++ o.doc
      return head ++ text " that" ++ rest.mapIdx fun i (k, s) => if i > 0 then (k, s) else
        (k, if s.startsWith " is " then " are " ++ (s.drop 4).toString else if s.startsWith " has " then " have " ++ (s.drop 5).toString else if s.startsWith " does " then " do " ++ (s.drop 6).toString else s)
    modify fun s => { s with sets := s.sets.push { key, said := #[said], long } }
  return none

/-- The text of a set `{x | p}`, and whether there are words in it. -/
partial def setKey (e : Expr) : E (Option (String × Bool)) := do
  let old ← get
  let r ← try some <$> withReader ({ · with used := {}, scope := none }) (known e) catch _ => pure none
  set old
  return r.map fun d => (plain d.render, d.any fun (k, s) => k != .math && s.any (·.isAlpha))
where known (e : Expr) : E Doc := return (← term e).doc

/-- Does the proof have a letter for the set `e`? -/
partial def hasLetter (e : Expr) : E Bool := return (← letterOf e).isSome

/-- "there exist `x ∈ s` and `y ∉ s` such that …" -/
partial def existsProp (e : Expr) : E Out := withReader ({ · with used := {} }) (go e #[])
where
  go (e : Expr) (xs : Array Expr) : E Out := do
    let e := e.consumeMData.headBeta
    if e.isAppOfArity ``Exists 2 then openFun (e.getArg! 1) `x fun x b => go b (xs.push x) else
    let ps := (conj e).filter (!·.isConstOf ``True)
    -- one more variable at the end belongs to the same sentence
    match ps.back? with
    | some p => if p.isAppOfArity ``Exists 2 then withFacts ps.pop.toList #[] fun hs => go p (xs ++ hs) else withFacts ps.toList #[] fun hs => finish (xs ++ hs)
    | none => finish xs
  withFacts (ps : List Expr) (hs : Array Expr) (k : Array Expr → E Out) : E Out := match ps with
    | [] => k hs
    | p :: ps => withLocalDeclD `h p fun h => withFacts ps (hs.push h) k
  finish (xs : Array Expr) : E Out := do
    -- facts that come before all variables
    let mut lead := #[]
    let mut i := 0
    while i < xs.size do
      if (← roleOf xs[i]!) == .obj then break
      lead := lead.push (← prop (← inferType xs[i]!))
      i := i + 1
    let xs := xs.extract i xs.size
    if xs.isEmpty then return { doc := listOf (lead.mapIdx fun k p => p.at (if k + 1 == lead.size then 2 else 7)), prec := 6 }
    let d ← existing xs
    if lead.isEmpty then return d
    return { doc := listOf ((lead.map (·.at 7)).push d.doc), prec := 2 }
  conj (e : Expr) : Array Expr :=
    if e.isAppOfArity ``And 2 then conj (e.getArg! 0) ++ conj (e.getArg! 1).consumeMData else #[e.consumeMData]

/-- "there exist `x ∈ s` and `y ∉ s` such that …", for variables and facts. -/
partial def existing (xs : Array Expr) : E Out := do
  let n := (← xs.filterM fun x => return (← roleOf x) == .obj).size
  let d ← quantified "" "" xs
  let isLong := [" such that ", " with "].any fun w => (d.render.splitOn w).length > 1
  return { doc := text (if n > 1 then "there exist " else "there exists ") ++ d, prec := if isLong then 2 else 10 }

/-- The facts that come before the first variable of a "for every": "if …, then ". -/
partial def condsFor (xs : Array Expr) : E Doc := do
  let mut ps := #[]
  for x in xs do
    match ← roleOf x with
    | .obj => break
    | .fact => if let some o ← condOrFact (← inferType x) then ps := ps.push (← numbered (← inferType x) o)
    | _ => pure ()
  return if ps.isEmpty then #[] else text "if " ++ (match ps with | #[p] => p.before 3 | _ => factList ps (inside := true)) ++ text ", then "

/-- "for every `x`, …" and "if …, then …" -/
partial def forallProp (e : Expr) : E Out := do
  forallTelescope e fun xs b => do
    -- names that mean something else already are not reused
    withLCtx (← distinct e xs) (← getLocalInstances) do
    let mut objs := false
    for x in xs do if (← roleOf x) == .obj then objs := true
    let b' ← prop b
    if objs then return { doc := (← condsFor xs) ++ quantifying (text "for " ++ (← quantified "every " "all " xs)) b'.doc, prec := 2 }
    let ps ← xs.filterMapM fun x => do (← condOrFact (← inferType x)).mapM (numbered (← inferType x))
    if ps.isEmpty then return b'
    if b.isFalse then
      if xs.size == 1 then return ← neg (← inferType xs[0]!)
    return { doc := text "if " ++ (match ps with | #[p] => p.before 3 | _ => factList ps (inside := true)) ++ text ", then " ++ b'.doc, prec := 2 }

/-- A proposition as a clause in a proof. With `numbers`, its conditions can get numbers, because the text says it. -/
partial def clause (e : Expr) (numbers : Bool := false) : E Clause := do
  let bare {α : Type} (x : E α) : E α := withReader ({ · with used := {} }) x
  let e := (← instantiateMVars e).consumeMData.headBeta
  let key ← keyOf e
  let old ← get
  let get? {α : Type} (x : E α) : E α := if numbers then x else bare x
  let whole ← get? (prop e)
  let new ← get
  -- the text has one of the two forms, so the numbers are the same in both
  set { new with given := old.given, count := old.count }
  let c? ← if !e.isForall then pure none else forallTelescope e fun xs b => do
    let some x := xs[0]? | return none
    if (← roleOf x) == .fact then return none
    if !(← xs.anyM fun x => return (← roleOf x) == .obj) then return none
    withLCtx (← distinct e xs) (← getLocalInstances) do
    let pre ← get? (quantified "every " "all " xs)
    return some { key, whole := whole.doc, pre := text "for " ++ pre, body := ← get? (prop b) : Clause }
  set new
  return c?.getD { key, whole := whole.doc, body := whole }

/-- The negation of a proposition. -/
partial def neg (e : Expr) : E Out := do
  let e := stripFun (← instantiateMVars e).consumeMData.headBeta
  if e.isAppOfArity ``And 2 then
    return { doc := (← prop (e.getArg! 0)).at 7 ++ text " and " ++ (← prop (e.getArg! 1)).at 7 ++ text " are not both true", prec := 5 }
  if e.isAppOfArity ``Not 1 then return ← prop (e.getArg! 0)
  if e.isAppOfArity ``Eq 3 && !(e.getArg! 0).isProp then return ← prop (mkAppN (.const ``Ne e.getAppFn.constLevels!) e.getAppArgs)
  if e.isAppOfArity ``Ne 3 then return ← prop (mkAppN (.const ``Eq e.getAppFn.constLevels!) e.getAppArgs)
  if e.isAppOfArity ``Exists 2 then
    let o ← existsProp e
    if let some (.text, s) := o.doc[0]? then
      for (a, b) in [("there exists ", "there does not exist "), ("there exist ", "there do not exist ")] do
        if s.startsWith a then return { o with doc := #[(Kind.text, b ++ (s.drop a.length).toString)] ++ o.doc.extract 1 o.doc.size }
  if e.isAppOfArity ``Membership.mem 5 then
    let s := (e.getArg! 3).consumeMData
    if (s.isAppOfArity `Set.ofPred 2 || s.isAppOfArity `setOf 2) && !(← hasLetter s) then return ← neg (mkApp (s.getArg! 1) (e.getArg! 4)).headBeta
  let r ← lookup e fun en bs rest => do
    if !rest.isEmpty then return none
    if let some w := en.words then
      -- a formula with words in it cannot use the crossed-out sign
      if let some p := en.main then if p.isMath && (← isWordy p bs) then
        let some w := negated w | return none
        return some (← fill w bs)
    let some p := en.neg <|> en.main.bind negated | return none
    return some (← fill p bs)
  if let some o := r then return { o with prec := 10 }
  if e.getAppFn.isFVar then return { doc := (← prop e).doc ++ text (if e.getAppNumArgs == 0 then " is false" else " does not hold"), prec := 10 }
  return { doc := text "it is not true that " ++ (← prop e).at 6, prec := 2 }
where
  negated (p : Phrase) : Option Phrase := Id.run do
    for i in [0:p.pieces.size] do
      if let some (.lit .text s) := p.pieces[i]? then
        for (a, b) in [(" is ", " is not "), (" are ", " are not "), (" has ", " does not have "), (" have ", " do not have "),
            (" can ", " cannot "), (" does ", " does not ")] do
          let parts := s.splitOn a
          if parts.length > 1 then
            return some { p with pieces := p.pieces.set! i (.lit .text (parts.head! ++ b ++ a.intercalate parts.tail!)) }
    return none

end

end Paclib.English
