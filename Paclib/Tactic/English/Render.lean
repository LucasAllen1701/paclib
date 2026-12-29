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
  /-- the names that a proof uses. A long hypothesis with one of these names gets the name in brackets -/
  used : Std.HashSet String := {}

structure St where
  /-- the definitions without a phrase, and how often they came up -/
  missing : Std.HashMap Name Nat := {}
  /-- the hypotheses that the text has given a name -/
  given : Std.HashSet String := {}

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

def joinWith (sep last : Doc) (ds : Array Doc) : Doc :=
  if h : ds.size = 0 then #[] else Id.run do
    let mut out := ds[0]
    for i in [1:ds.size] do out := out ++ (if i + 1 == ds.size then last else sep) ++ ds[i]!
    return out

/-- "A, B and C" -/
def listOf (ds : Array Doc) : Doc := joinWith ", " " and " ds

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

def cleanName (n : Name) : String :=
  let s := n.eraseMacroScopes.toString (escape := false)
  let s := s.replace "✝" "" |>.replace "inst" "i"
  if s == "" || s == "[anonymous]" then "x" else s

def shortName (n : Name) : String :=
  let s := ((privateToUserName? n).getD n).toString (escape := false)
  if s.startsWith "Paclib." then (s.drop 7).toString else s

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

def isAux (n : Name) : Bool :=
  n.isInternalDetail || (match n with
    | .str _ s => ["rec", "casesOn", "recOn", "brecOn", "below", "ndrec", "mpr_prop", "noConfusion"].contains s || s.startsWith "match_"
    | _ => false)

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
  let mut seen : Std.HashMap String Nat := {}
  let mut out := lctx
  for d in lctx do
    if d.isImplementationDetail then continue
    let s := cleanName d.userName
    if let some k := seen.get? s then
      if (← roleOf d.toExpr) != .obj then continue
      out := out.setUserName d.fvarId (.mkSimple (s ++ "".pushn '\'' k))
      seen := seen.insert s (k + 1)
    else if (← roleOf d.toExpr) == .obj then seen := seen.insert s 1
  return out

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

/-- A long hypothesis has a label, and a proof uses the label. Others are written again. -/
def isLong (d : Doc) : Bool := d.length > (if d.isMath then 60 else 25)

/-- The fact `o`, which is what `x` says, with its name if a proof needs that. -/
def labelled (x : Expr) (o : Out) : E Out := do
  let n ← x.fvarId!.getUserName
  -- `a` is the name that Lean gives to a hypothesis without one
  if isLong o.doc && !n.hasMacroScopes && n != `a && (← read).used.contains (cleanName n) then
    modify fun s => { s with given := s.given.insert (cleanName n) }
    return { o with doc := o.doc ++ text " (" ++ math (cleanName n) ++ text ")" }
  return o

mutual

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
      -- words in the middle of words: "the function (the list of `f` followed by `g`), changed to …"
      d := d ++ (if k == .math then o.at prec else if !isClaim && o.prec == 1 && i + 1 < p.pieces.size then o.at 2 else o.doc)
  return { doc := d, prec := if p.isMath || p.prec != 1000 then p.prec else 1 }
where return_ (o : Out) : E Out := pure o

/-- `e − 1`, worked out when `e` is a number or ends in one: `n + 2` gives `n + 1`. -/
partial def minusOne (e : Expr) : E Out := do
  if let some n := natLit? e then return { doc := math (toString (n - 1)) }
  if e.isAppOf ``HAdd.hAdd && e.getAppNumArgs == 6 then
    if let some n := natLit? (e.getArg! 5) then
      let a ← any (e.getArg! 4)
      if n == 1 then return a
      if n > 1 then return { doc := a.at 65 ++ math s!" + {n - 1}", prec := 65 }
  return { doc := (← any e).at 65 ++ math " − 1", prec := 65 }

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
  let ds ← args.mapM fun a => return (← any a).doc
  return { doc := f.at 1000 ++ math "(" ++ joinWith (math ", ") (math ", ") ds ++ math ")" }

partial def term (e : Expr) : E Out := do
  let e₀ := (← instantiateMVars e).consumeMData.headBeta
  let e := stripFun e₀
  if let some n := natLit? e then return { doc := math (toString n) }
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
      if b.isLambda then
        -- `(x, y) ↦ …`
        let o ← any b
        if let some (.math, s) := (o.doc[0]? : Option (Kind × String)) then
          if o.prec == 10 then
            if let v :: rest := s.splitOn " ↦ " then
              if !rest.isEmpty then
                let v := if v.startsWith "(" && v.endsWith ")" then ((v.drop 1).dropEnd 1).toString else v
                return { o with doc := math "(" ++ (← any x).doc ++ math s!", {v}) ↦ {" ↦ ".intercalate rest}" ++ o.doc.extract 1 o.doc.size }
      return { doc := (← any x).doc ++ math " ↦ " ++ (← any b).at 10, prec := 10 }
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
        return some (← applied o rest)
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
          return { doc := (← any x).doc ++ math " ↦ " ++ (← any b).at 10, prec := 10 }
      miss c
      let (args, _) ← splitArgs e
      applied { doc := lean (shortName c) } args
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
      return { doc := (← symbol a).at 26 ++ math " → " ++ (← symbol b).at 25, prec := 25 }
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
    applied { doc := lean (shortName c) } args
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
        if let some o ← condOrFact (← inferType y) then facts := facts.push (← labelled y o)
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
        let isMem := s.startsWith (names[0]! ++ " ∈ ")
        if n.isSet || isMem then d := text each ++ math s
        else d := text (if each == "" then article n.sing else each) ++ { n with elem := none }.named #[s]
      | none =>
        if n.isSet then d := text (if names.size == 1 then each else all) ++ n.named names
        else d := text (if names.size == 1 then (if each == "" then article n.sing else each) else all) ++ n.named names
      if !facts.isEmpty then
        d := d ++ text (if facts.all (·.doc.isMath) then " with " else " such that ") ++ listOf (facts.map (·.at 7))
      groups := groups.push d
      sep := sep.push !facts.isEmpty
      i := k
    | _ =>
      if let some o ← condOrFact (← inferType x) then
        groups := groups.push (text "whenever " ++ (← labelled x o).doc); sep := sep.push true
      i := i + 1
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

/-- A phrase for a proposition. -/
partial def claim (en : Entry) (bs : Bindings) (rest : Array Expr) : E (Option Out) := do
  let some p := en.main | return none
  let o ← applied (← fill p bs (isClaim := true)) rest
  let o := { o with prec := if p.prec == 1000 || p.isMath then 10 else p.prec }
  if p.isMath && !o.doc.isMath then
    if let some w := en.words then return some { ← fill w bs (isClaim := true) with prec := 10 }
  return some o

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
      return clause (text "there is exactly one " ++ dropArticle (← quantified "" "" #[x]) ++ text " such that " ++ (← prop b).doc) 2
  | some ``Nonempty, 1 =>
    let t := args[0]!
    let isSet := t.isFVar || t.isAppOf `Set.Elem || t.isAppOf ``Subtype || t.getAppFn.isFVar
    if isSet then known e else return clause (text "there is " ++ (← noun t).a)
  | some ``Membership.mem, 5 =>
    -- `x ∈ {y | p y}` is `p x`
    let s := args[3]!.consumeMData
    if s.isAppOfArity `Set.ofPred 2 || s.isAppOfArity `setOf 2 then prop (mkApp (s.getArg! 1) args[4]!).headBeta else known e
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
    if args.isEmpty then return { doc := lean (shortName c) ++ text " holds", prec := 10 }
    return { doc := lean (shortName c) ++ text " holds for " ++ listOf (← args.mapM fun a => return (← any a).doc), prec := 10 }
  iff (a b : Expr) : E Out := do
    let x ← prop a
    let y ← prop b
    return { doc := x.at 3 ++ text " if and only if " ++ y.at (if b.isAppOfArity ``Iff 2 then 3 else 2), prec := 2 }

/-- "there are `x` and `y` such that …" -/
partial def existsProp (e : Expr) : E Out := do
  let rec go (e : Expr) (xs : Array Expr) (facts : Array Expr) : E Out := do
    let e := e.consumeMData.headBeta
    if e.isAppOfArity ``Exists 2 then
      openFun (e.getArg! 1) `x fun x b => do
        if ← isProp (← inferType x) then go b xs (facts.push (← inferType x)) else
        -- facts about the variables so far have to come before a new one
        if facts.isEmpty then go b (xs.push x) facts else finish xs facts (some e)
    else finish xs facts (some e)
  go e #[] #[]
where
  finish (xs : Array Expr) (facts : Array Expr) (rest : Option Expr) : E Out := do
    let ps := facts ++ (match rest with | some r => conj r | none => #[])
    if xs.isEmpty then return { doc := listOf (← ps.mapIdxM fun k p => return (← prop p).at (if k + 1 == ps.size then 2 else 7)), prec := 6 }
    let mut names := #[]
    let mut same := true
    let t0 ← inferType xs[0]!
    for x in xs do
      names := names.push (cleanName (← x.fvarId!.getUserName))
      if (← inferType x) != t0 then same := false
    let mut ps := ps
    let mut head : Doc := #[]
    if xs.size == 1 then
      -- `x ∈ s` in place of the name
      let first ← prop ps[0]!
      let n ← noun t0
      let rel := match first.doc with
        | #[(.math, s)] => if relations.any (fun r => s.startsWith (names[0]! ++ " " ++ r)) then some s else none
        | _ => none
      match rel with
      | some s =>
        if n.isSet || s.startsWith (names[0]! ++ " ∈ ") then head := math s
        else head := text (article n.sing) ++ { n with elem := none }.named #[s]
        ps := ps.extract 1 ps.size
      | none => head := ← quantified "" "" xs
    else head := ← quantified "" "" xs
    let verb := if xs.size > 1 && same then "there are " else "there is "
    ps := ps.filter fun p => !p.isConstOf ``True
    if ps.isEmpty then return { doc := text verb ++ head, prec := 10 }
    let ds ← ps.mapIdxM fun k p => return (← prop p).at (if k + 1 == ps.size then 2 else 7)
    return { doc := text verb ++ head ++ text " such that " ++ listOf ds, prec := 2 }
  conj (e : Expr) : Array Expr :=
    if e.isAppOfArity ``And 2 then conj (e.getArg! 0) ++ conj (e.getArg! 1).consumeMData else #[e]

/-- "for every `x`, …" and "if …, then …" -/
partial def forallProp (e : Expr) : E Out := do
  forallTelescope e fun xs b => do
    -- names that mean something else already are not reused
    let mut objs := false
    for x in xs do if (← roleOf x) == .obj then objs := true
    let b' ← prop b
    if objs then
      return { doc := text "for " ++ (← quantified "every " "all " xs) ++ text ", " ++ b'.doc, prec := 2 }
    let ps ← xs.filterMapM fun x => do (← condOrFact (← inferType x)).mapM (labelled x)
    if ps.isEmpty then return b'
    if b.isFalse then
      if xs.size == 1 then return ← neg (← inferType xs[0]!)
    let ds := ps.map fun p => p.at (if ps.size == 1 then 3 else 7)
    return { doc := text "if " ++ listOf ds ++ text ", then " ++ b'.doc, prec := 2 }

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
      for (a, b) in [("there is an ", "there is no "), ("there is a ", "there is no "), ("there is ", "there is no "), ("there are ", "there are no ")] do
        if s.startsWith a then return { o with doc := #[(Kind.text, b ++ (s.drop a.length).toString)] ++ o.doc.extract 1 o.doc.size }
  let r ← lookup e fun en bs rest => do
    if !rest.isEmpty then return none
    if let some w := en.words then
      -- a formula with words in it cannot use the crossed-out sign
      if let some p := en.main then if p.isMath && !(← fill p bs).doc.isMath then
        let some w := negated w | return none
        return some (← fill w bs)
    let some p := en.neg <|> en.main.bind negated | return none
    return some (← fill p bs)
  if let some o := r then return { o with prec := 10 }
  return { doc := text (if e.getAppFn.isFVar then "not " else "it is not true that ") ++ (← prop e).at 6, prec := if e.getAppFn.isFVar then 6 else 2 }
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
