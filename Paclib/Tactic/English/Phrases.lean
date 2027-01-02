import Lean

/-!
# `paclib english`: the phrases

What a definition is called in English is in `phrases.txt`, one entry for each definition. This file reads them.

An entry is `pattern := phrase`. The pattern is the definition with its explicit arguments, and the phrase says what to write, with `{a}` for
the argument `a`. More phrases can follow on indented lines, each with its use:

```
LE.le a b := ${a:51} ≤ {b:51}$
  not: ${a:51} ≰ {b:51}$
  words: {a} is at most {b}
Finset α := finite subset[s] of {α}
Finset.sum s (i ↦ e) := $∑_{{i} ∈ {s}} {e:67}$ @67
```

**Phrases.** What is between two `$` is a formula, and the rest is text. `\{` is a brace where `{` would start an argument. In a formula, `{a:51}` puts parentheses around `a` when it binds less
tightly than 51, as in Lean, `{n-1}` is `n − 1`, worked out where that is possible, `{α*}` is "elements of `α`" or a better noun, and `_{…}` and `^{…}` go below and above the line. `@67` at the end says how tightly the formula itself binds. The
default is that it never needs parentheses. In a text, `[s]` is where the plural differs: `finite subset[s]`, `famil[y|ies]`. The phrase of a type is a noun, and
the `[s]` also marks where a name goes: "a finite subset `s` of `α`".

**Patterns.** An argument is a name, `_` for one that does not matter, `(i ↦ e)` for a function that is given by a formula, `(foo a b)` for an
argument of that form, `(M := a)` for an implicit argument, or a number. `[LinearOrder a]` at the end asks for an instance for `a`. The first entry that fits is used, so special cases come first. An entry with fewer
arguments than are there is applied to the others, like a function.

**Uses.** `not` is the negation of a statement. `words` is used when a part of the statement is not a formula. `symbol` is how a type is written in a
formula. `letter` is for a function that has words for a phrase. In a formula it is a letter, and the text says once what that stands for:

```
Submodule.mkQ N := the quotient map modulo {N}
  letter: π σ ρ = the quotient map
Algebra.algebraMap R (Module.End _ M) r := multiplication by {r} on {M}
  letter: T_{r} L_{r} = the map $x ↦ {r:71} · x$
```

The first letter that the text does not use is taken, and the domain and the codomain come from the type: "Here `π : M → M / K` is the quotient map". `once` is a sentence about a formula that
the text says after the first one of its kind. The letters that `letter` and `once` have for themselves, such as `x` here, change when there is a variable with that name. A phrase `-` leaves the definition out, which is for conditions that say nothing about the mathematics, such as `DecidableEq α`.

**Several conditions.** `AddCommGroup M & Module R M := {M} is a module[s] over {R}` is for conditions that are said together. One in brackets
has to be there, but is still said by itself.
-/

namespace Paclib.English

open Lean

/-- A piece of a sentence: English text, a formula, or something left in Lean. -/
inductive Kind | text | math | lean
deriving Inhabited, BEq, Repr

/-- A sentence, or a part of one. -/
abbrev Doc := Array (Kind × String)

def Doc.push' (d : Doc) (k : Kind) (s : String) : Doc :=
  if s.isEmpty then d else
  match d.back? with
  | some (k', s') => if k == k' then d.pop.push (k, s' ++ s) else d.push (k, s)
  | none => #[(k, s)]

/-- No comma before another comma or a full stop, and "derive a contradiction" in place of "show that there is a contradiction". -/
def Doc.tidy (d : Doc) : Doc := d.map fun (k, s) => if k == .text then (k, ((s.replace ",," ",").replace ",." ".").replace "show that there is a contradiction" "derive a contradiction") else (k, s)

def Doc.cat (a b : Doc) : Doc := b.foldl (fun d (k, s) => Doc.push' d k s) a

instance : Append Doc := ⟨Doc.cat⟩

def text (s : String) : Doc := Doc.push' #[] .text s
def math (s : String) : Doc := Doc.push' #[] .math s
def lean (s : String) : Doc := Doc.push' #[] .lean s

instance : Coe String Doc := ⟨text⟩

/-- Formulas as `$…$` and Lean as `` `…` ``. -/
def Doc.render (d : Doc) : String := String.join <| d.tidy.toList.map fun (k, s) => match k with
  | .text => s
  | .math => "$" ++ s ++ "$"
  | .lean => "`" ++ s ++ "`"

def Doc.length (d : Doc) : Nat := d.foldl (fun n (_, s) => n + s.length) 0

def Doc.isMath (d : Doc) : Bool := d.all (·.1 == .math)

inductive Piece
  | lit (k : Kind) (s : String)
  /-- an argument, in a formula or in a text -/
  | slot (k : Kind) (name : String) (prec : Nat)
  /-- singular and plural -/
  | num (one many : String)
deriving Inhabited, Repr

structure Phrase where
  pieces : Array Piece
  /-- how tightly a formula binds -/
  prec : Nat := 1000
deriving Inhabited, Repr

/-- Whether the whole phrase is one formula. -/
def Phrase.isMath (p : Phrase) : Bool := p.pieces.all fun
  | .lit k _ | .slot k _ _ => k == .math
  | .num .. => false

inductive Pat
  | var (n : String)
  | wild
  | lit (n : Nat)
  | app (c : Name) (args : Array Pat)
  | fn (xs : Array String) (body : Pat)
deriving Inhabited, Repr

structure Pattern where
  head : Name
  args : Array Pat := #[]
  named : Array (Name × Pat) := #[]
  /-- classes that an argument has to be in -/
  conds : Array (Name × String) := #[]
  /-- in brackets: it has to be there, but this entry does not say it -/
  only : Bool := false
deriving Inhabited, Repr

/-- The letter for a function: the letters to choose from, the argument below them, and what the function is. -/
structure Letter where
  letters : Array String
  sub : Option String := none
  what : Phrase
deriving Inhabited, Repr

structure Entry where
  line : Nat := 0
  pats : Array Pattern
  /-- `none` for an entry that is left out -/
  main : Option Phrase
  neg : Option Phrase := none
  words : Option Phrase := none
  symbol : Option Phrase := none
  letter : Option Letter := none
  once : Option Phrase := none
deriving Inhabited, Repr

/-- The entries for one definition, by its name, and those for several conditions. -/
structure Phrases where
  single : Std.HashMap Name (Array Entry) := {}
  joint : Array Entry := #[]
deriving Inhabited

/-- `{n-1}` is the argument `n`, less one, and `{α*}` the noun for the elements of `α`. -/
def argName (s : String) : String := if s.endsWith "-1" then (s.dropEnd 2).toString else if s.endsWith "*" then (s.dropEnd 1).toString else s

def isIdentChar (c : Char) : Bool := c.isAlphanum || c == '_' || c == '\'' || isLetterLike c || isSubScriptAlnum c || c == '𝕜' || c == '✝'

/-- Read a phrase. -/
def parsePhrase (s : String) : Except String Phrase := do
  let s := s.trimAscii.toString
  -- `@67` at the end
  let (s, prec) := match (s.splitOn " @").reverse with
    | p :: (r :: rs) => match p.toNat? with
      | some n => (" @".intercalate (r :: rs).reverse, n)
      | none => (s, 1000)
    | _ => (s, 1000)
  let cs := s.toList.toArray
  let mut out : Array Piece := #[]
  let mut buf := ""
  let mut k := Kind.text
  let mut i := 0
  while i < cs.size do
    let c := cs[i]!
    if c == '$' || (c == '`' && k != .math) then
      if buf != "" then out := out.push (.lit k buf); buf := ""
      let into := if c == '$' then Kind.math else .lean
      k := if k == into then .text else into
      i := i + 1
      continue
    if c == '\\' && (cs[i + 1]? == some '{' || cs[i + 1]? == some '}') then
      buf := buf.push cs[i + 1]!
      i := i + 2
      continue
    if c == '{' && k != .lean then
      -- `{name}` or `{name:51}`
      let mut j := i + 1
      let mut name := ""
      while j < cs.size && isIdentChar cs[j]! do name := name.push cs[j]!; j := j + 1
      let mut p := 0
      let mut digits := false
      if name != "" && name.front.isDigit then name := ""
      if name != "" && cs[j]? == some '*' then name := name ++ "*"; j := j + 1
      if name != "" && cs[j]? == some '-' && cs[j + 1]? == some '1' then name := name ++ "-1"; j := j + 2
      if name != "" && cs[j]? == some ':' then
        j := j + 1
        while j < cs.size && cs[j]!.isDigit do p := 10 * p + (cs[j]!.toNat - '0'.toNat); j := j + 1; digits := true
        if !digits then name := ""
      if name != "" && cs[j]? == some '}' then
        if buf != "" then out := out.push (.lit k buf); buf := ""
        out := out.push (.slot k name p)
        i := j + 1
        continue
      if k == .text then throw s!"a brace that is not an argument in `{s}`"
    if c == '[' && k == .text then
      let inner := String.ofList ((cs.extract (i + 1) cs.size).toList.takeWhile (· != ']'))
      if buf != "" then out := out.push (.lit k buf); buf := ""
      match inner.splitOn "|" with
      | [a] => out := out.push (.num "" a)
      | [a, b] => out := out.push (.num a b)
      | _ => throw s!"`[{inner}]` is not a plural in `{s}`"
      i := i + inner.length + 2
      continue
    buf := buf.push c
    i := i + 1
  if k != .text then throw s!"a `$` or a backquote is not closed in `{s}`"
  if buf != "" then out := out.push (.lit k buf)
  return { pieces := out, prec }

/-- The parts of a pattern: words, and what is in brackets. -/
def tokens (s : String) : Except String (Array String) := do
  let mut out := #[]
  let mut buf := ""
  let mut depth := 0
  for c in s.toList do
    if c == '(' || c == '[' then depth := depth + 1
    if c == ')' || c == ']' then
      if depth == 0 then throw s!"`)` without `(` in `{s}`"
      depth := depth - 1
    if c == ' ' && depth == 0 then
      if buf != "" then out := out.push buf
      buf := ""
    else buf := buf.push c
  if depth != 0 then throw s!"`(` without `)` in `{s}`"
  return if buf != "" then out.push buf else out

partial def parsePat (t : String) : Except String Pat := do
  if t == "_" then return .wild
  if let some n := t.toNat? then return .lit n
  if !t.startsWith "(" then return .var t
  let inner := ((t.drop 1).dropEnd 1).toString
  if let a :: rest := inner.splitOn " ↦ " then
    if !rest.isEmpty && !a.contains '(' then return .fn (← tokens a) (← parsePat (" ↦ ".intercalate rest))
  let ts ← tokens inner
  let some h := ts[0]? | throw "an empty pattern"
  return .app h.toName (← (ts.extract 1 ts.size).mapM parsePat)

def parsePattern (s : String) : Except String Pattern := do
  let s := s.trimAscii.toString
  let only := s.startsWith "[" && s.endsWith "]"
  let s := if only then ((s.drop 1).dropEnd 1).toString else s
  let ts ← tokens s
  let some h := ts[0]? | throw "an empty pattern"
  let mut p : Pattern := { head := h.toName, only }
  for t in ts.extract 1 ts.size do
    if t.startsWith "[" then
      let [c, a] := ((t.drop 1).dropEnd 1).toString.splitOn " " | throw s!"`{t}` is not a condition on one argument"
      p := { p with conds := p.conds.push (c.toName, a) }
      continue
    match t.splitOn " := " with
    | [a, b] => p := { p with named := p.named.push ((a.drop 1).toString.toName, ← parsePat (b.dropEnd 1).toString) }
    | _ => p := { p with args := p.args.push (← parsePat t) }
  return p

partial def Pat.vars : Pat → Array String
  | .var n => #[n]
  | .wild | .lit _ => #[]
  | .app _ ps => ps.flatMap Pat.vars
  | .fn xs b => xs ++ b.vars

/-- The definitions in a pattern. -/
partial def Pat.heads : Pat → Array Name
  | .app c ps => #[c] ++ ps.flatMap Pat.heads
  | .fn _ b => b.heads
  | _ => #[]

/-- Every argument in the phrases has to be in a pattern. -/
def Entry.check (e : Entry) : Except String Entry := do
  let vars := e.pats.flatMap fun p => p.args.flatMap Pat.vars ++ p.named.flatMap fun (_, q) => q.vars
  for p in #[e.main, e.neg, e.words, e.symbol, e.letter.map (·.what), e.once].filterMap id do
    for q in p.pieces do
      if let .slot _ n _ := q then
        if !vars.contains (argName n) then throw s!"line {e.line}: there is no argument `{n}`"
  if let some n := e.letter.bind (·.sub) then
    if !vars.contains n then throw s!"line {e.line}: there is no argument `{n}`"
  return e

def Phrases.add (ps : Phrases) (e : Entry) : Phrases :=
  match e.pats with
  | #[p] => { ps with single := ps.single.insert p.head ((ps.single.getD p.head #[]).push e) }
  | _ => { ps with joint := ps.joint.push e }

/-- `T_{r} L_{r} = the map $x ↦ {r:71} · x$` -/
def parseLetter (s : String) : Except String Letter := do
  let a :: b :: bs := s.splitOn " = " | throw s!"there is no ` = ` in `{s}`"
  let ls := (a.splitOn " ").filter (!·.isEmpty) |>.toArray
  let parts := ls.map (·.splitOn "_{")
  let subs := parts.map fun p => p[1]?.map fun t => (t.dropEnd 1).toString
  if ls.isEmpty || subs.any (· != subs[0]!) then throw s!"the letters in `{s}` have different arguments below them"
  return { letters := parts.map (·.head!), sub := subs[0]!, what := ← parsePhrase (" = ".intercalate (b :: bs)) }

/-- Split at the first `:=` that is not in brackets. -/
def splitEntry (l : String) : Option (String × String) := Id.run do
  let parts := l.splitOn " := "
  let mut left := ""
  let mut first := true
  let mut rest := parts
  while !rest.isEmpty do
    let p := rest.head!
    left := if first then p else left ++ " := " ++ p
    first := false
    rest := rest.tail!
    if left.toList.count '(' == left.toList.count ')' then
      return if rest.isEmpty then none else some (left, " := ".intercalate rest)
  return none

def Phrases.parse (s : String) : Except String Phrases := do
  let mut ps : Phrases := {}
  let mut cur : Option Entry := none
  let mut n := 0
  for l in s.splitOn "\n" do
    n := n + 1
    let at_ {α : Type} (x : Except String α) : Except String α := x.mapError (s!"line {n}: " ++ ·)
    if l.trimAscii.isEmpty || l.startsWith "#" then continue
    if l.startsWith " " then
      let some e := cur | throw s!"line {n}: no entry before this line"
      let t := l.trimAscii.toString
      let use := (t.splitOn ":").head!
      let rest := (t.drop (use.length + 1)).toString
      if use == "letter" then
        cur := some { e with letter := some (← at_ (parseLetter rest)) }
        continue
      let p ← at_ (parsePhrase rest)
      cur := some (← match use with
        | "not" => pure { e with neg := some p }
        | "words" => pure { e with words := some p }
        | "symbol" => pure { e with symbol := some p }
        | "once" => pure { e with once := some p }
        | _ => throw s!"line {n}: `{use}` is not a use")
      continue
    if let some e := cur then ps := ps.add (← e.check)
    let some (a, b) := splitEntry l | throw s!"line {n}: there is no ` := `"
    let main ← if b.trimAscii == "-" then pure none else some <$> at_ (parsePhrase b)
    cur := some { line := n, pats := ← at_ ((a.splitOn " & ").toArray.mapM parsePattern), main }
  if let some e := cur then ps := ps.add (← e.check)
  return ps

end Paclib.English
