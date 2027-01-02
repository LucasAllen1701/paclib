import Paclib.Tactic.English.Statement

/-!
# `paclib english`: the sentences of a proof

`Ref` is something that a sentence is based on, and `Block` a piece of a proof. The style is the project owner's (docs/english.md): a sentence has the reason
first, "Since F, by theorem T, we have C". A sentence is made late: `Block.why` and the like are its parts, and what comes before them decides the words.
-/

namespace Paclib.English

open Lean Meta

inductive RefKind
  /-- something that is known, with what it says -/
  | fact
  /-- a fact that has a number, or another place in the text -/
  | place
  | lemma
  /-- a definition without a phrase -/
  | defn
  /-- how a tactic works. That is only said if there is nothing else -/
  | method
deriving BEq, Inhabited

/-- What a sentence is based on. -/
structure Ref where
  kind : RefKind
  doc : Doc := #[]
  clause : Clause := default
  /-- the lemmas that give the fact -/
  by_ : Array Doc := #[]
  /-- the variables and facts of the proof that it is about -/
  vars : Array FVarId := #[]
  /-- a fact that another fact here was made from -/
  side : Bool := false
  /-- the facts that `by_` needs -/
  since : Array Doc := #[]
  /-- a hypothesis, and not something that was shown -/
  given : Bool := false
deriving Inhabited

def Ref.id (r : Ref) : String := if r.kind == .fact then r.clause.key else r.doc.render

/-- A line of a calculation: the relation, the new side and the reasons. -/
structure Line where
  op : String
  rhs : Doc
  refs : Array Ref

/-- A piece of a proof in English. -/
inductive Block
  | para (d : Doc)
  /-- what a part of the proof shows, and its proof -/
  | claim (d : Doc) (proof : Array Block)
  /-- cases, or parts to prove -/
  | list (items : Array (Array Block))
  /-- a calculation: what comes before it, the first side, and for each line the relation, the new side and a note -/
  | chain (lead lhs : Doc) (tall : Bool) (lines : Array (String × Doc × Doc))
  /-- The reasons for what is to be shown, and what the text said last. The ones from here on are not in the result. -/
  | why (rs : Array Ref) (last : String)
  /-- the reasons for a fact, and what it contradicts, unless that is clear -/
  | against (rs : Array Ref) (last : String) (c : Clause) (but : Option Doc)
  /-- what is enough to show -/
  | enough (rs : Array Ref) (c : Clause)
  | calc (lhs : Doc) (lines : Array Line)
deriving Inhabited

partial def Block.toJson : Block → Json
  | .para d => Json.mkObj [("p", Lean.toJson d.render)]
  | .claim c bs => Json.mkObj [("claim", Lean.toJson c.render), ("proof", Json.arr (bs.map Block.toJson))]
  | .list is => Json.mkObj [("list", Json.arr (is.map fun bs => Json.arr (bs.map Block.toJson)))]
  | .chain lead lhs tall ls => Json.mkObj [("chain", Json.arr (ls.map fun (a, b, c) => Json.arr #[Json.str a, Json.str b.render, Json.str c.render])), ("lead", Json.str lead.render),
      ("lhs", Json.str lhs.render), ("tall", Lean.toJson tall)]
  | _ => Json.null

def addRefs (a b : Array Ref) : Array Ref := b.foldl (fun a r => if a.any (·.id == r.id) then a else a.push r) a

/-- The hypothesis of an induction. -/
def hypothesis : Ref := { kind := .place, doc := text "the induction hypothesis" }

def method (s : String) : Ref := { kind := .method, doc := text s }

/-! ### Sentences -/

def capitalize (d : Doc) : Doc := capital d

/-- "theorem `a`", "theorems `a` and `b`" -/
def theorems (ds : Array Doc) : Doc := text (if ds.size == 1 then "theorem " else "theorems ") ++ listOf ds

/-- What a sentence is based on, apart from the facts that it says: "(1), theorem `a` and the definition of `b`". -/
def bases (rs : Array Ref) : Array Doc :=
  let of (k : RefKind) := (rs.filter (·.kind == k)).map (·.doc)
  -- the numbers in their order
  let number (d : Doc) : Nat := (((d.render.drop 1).takeWhile Char.isDigit).toString.toNat?).getD 0
  (of .place).insertionSort (number · < number ·) ++ (if (of .lemma).isEmpty then #[] else #[theorems (of .lemma)]) ++ (of .defn).map (text "the definition of " ++ ·)

/-- The facts, as the project owner writes them: "`a < b`, and for all `x ∈ s`, we have `p(x)` or `q(x)`, and `r(x)`". Facts for the same variables go together,
and what has an "or" in it comes first there. The lemmas for a fact are in brackets, but not `atEnd`. -/
def factsOf (rs : Array Ref) (withLemmas : Bool := true) (atEnd : Bool := false) : Option Doc := Id.run do
  let facts := rs.filter fun r => r.kind == .fact && !r.clause.isTrivial
  if facts.isEmpty then return none
  let body (r : Ref) : Out :=
    if withLemmas && !r.by_.isEmpty then { r.clause.body with doc := r.clause.body.doc ++ (
        if !r.since.isEmpty then text " (by " ++ theorems r.by_ ++ text ", since " ++ listOf r.since ++ text ")"
        else if atEnd then text " by " ++ theorems r.by_ else text " (" ++ theorems r.by_ ++ text ")") } else r.clause.body
  let mut out : Array Out := #[]
  let mut done : Array String := #[]
  for r in facts do
    if r.clause.pre.isEmpty then out := out.push (body r); continue
    let pre := r.clause.pre.render
    if done.contains pre then continue
    done := done.push pre
    let same := (facts.filter (·.clause.pre.render == pre)).map body
    let (simple, others) := (same.filter (·.prec ≥ 7), same.filter (·.prec < 7))
    let said := if others.isEmpty then listOf (simple.map (·.doc))
      else joinWith ", and " ", and " (others.map (·.doc) ++ (if simple.isEmpty then #[] else #[listOf (simple.map (·.doc))]))
    out := out.push { doc := r.clause.pre ++ text ", " ++ having said, prec := 2 }
  return some (factList out (inside := true))

/-- What can be said when nothing is named. -/
def howOf (rs : Array Ref) : String :=
  let ms := (rs.filter (·.kind == .method)).map (·.doc.render)
  if ms.any ["checking each case", "checking each value", "looking at each case"].contains then "by checking each case"
  else if ms.any ["algebra", "a calculation", "linear arithmetic", "arithmetic", "arithmetic with products", "clearing denominators", "the signs of the parts"].contains then "by a direct calculation"
  else if ms.all ["the definition", "the definitions"].contains then "directly from the definitions" else "directly"

/-- "since F, by theorem T, " -/
def causes (rs : Array Ref) : Doc :=
  let bs := bases rs
  let since := match factsOf rs with | some d => text "since " ++ d ++ text ", " | none => #[]
  let since := if since.isEmpty && bs.isEmpty && howOf rs == "by checking each case" then text "by checking each case, " else since
  since ++ (if bs.isEmpty then #[] else text "by " ++ listOf bs ++ text ", ")

/-- "since F, by theorem T, we have C". What was said just before is "therefore". -/
def because (last : String) (rs : Array Ref) (c : Doc) (key : String := "") : Doc :=
  -- the claim itself
  if let some r := if key == "" then none else rs.find? (·.id == key) then c ++ text (if r.given then " by assumption" else ", as we have shown") else
  let so := last != "" && rs.any (·.id == last)
  let rs := if so then rs.filter (·.id != last) else rs
  if so && (causes rs).isEmpty then (let d := withoutHaving c; if startsWith d ["this is "] then d else text "it follows that " ++ d) else
  (if so then text "therefore, " else #[]) ++ causes rs ++ c

/-- "follows from theorem T, since F" -/
def follows (rs : Array Ref) : Doc := Id.run do
  let bs := bases rs
  let facts := factsOf rs (atEnd := true)
  if !bs.isEmpty then return text "follows from " ++ listOf bs ++ (match facts with | some d => text ", since " ++ d | none => #[])
  let some d := facts | return text ("follows " ++ howOf rs)
  if rs.all (fun r => r.kind != .fact || (r.clause.pre.isEmpty && r.clause.body.doc.isMath && r.clause.body.prec ≥ 7)) then return text "follows from " ++ d
  return text "holds since " ++ d

/-- Leave out what is not known at a place, such as a hypothesis of the fact that is to be proved. -/
def withinPlace (known : Std.HashMap FVarId FVarId) (isThere : FVarId → Bool) (rs : Array Ref) : Array Ref := Id.run do
  let rec there (n : Nat) (x : FVarId) : Bool := isThere x || match n, known.get? x with
    | n + 1, some y => there n y
    | _, _ => false
  let mut out := #[]
  for r in rs do
    if r.vars.all (there 8) then out := addRefs out #[r]
    else out := addRefs out (r.by_.map ({ kind := .lemma, doc := · }))
  return out

def sentences (ds : Array Doc) : Doc := joinWith (text " ") (text " ") (ds.filter (!·.isEmpty))

/-- The characters of a line. The notes of a calculation are at its end, and never come close to the formulas. -/
def lineWidth : Nat := 76

/-- The reasons for a line of a calculation: "(since `a ≤ b`)". -/
def noteOf (rs : Array Ref) : Doc :=
  if rs.any (·.doc.render == "assumption") then text "(by assumption)" else
  let rs := rs.filter (!·.side)
  -- only the names, since a note has to be short
  let of (k : RefKind) := (rs.filter (·.kind == k)).map (·.doc)
  let bs := joinWith (text ", ") (text ", ") (of .place ++ of .lemma ++ (of .defn).map (text "the definition of " ++ ·))
  match bs.isEmpty, factsOf rs false with
  | true, none => #[]
  | false, none => text "(by " ++ bs ++ text ")"
  | true, some d => text "(since " ++ d ++ text ")"
  | false, some d => text "(by " ++ bs ++ text ", since " ++ d ++ text ")"

/-- A calculation with the relations below each other. The notes are on the right if all of them fit. If not, the reasons come before it. -/
def putChain (pre lhs : Doc) (lines : Array Line) : Block := Id.run do
  let lines := lines.mapIdx fun i l => if i + 1 == lines.size then { l with rhs := l.rhs ++ text "." } else l
  let notes := lines.map (noteOf ·.refs)
  let widest := lines.foldl (fun n l => max n (width l.rhs + l.op.length + 2)) 0
  let fits (start : Nat) : Bool := (lines.zip notes).all fun (l, n) =>
    start + l.op.length + 2 + width l.rhs + (if n.isEmpty then 0 else 4 + width n) ≤ lineWidth
  let out (tall noted : Bool) : Block :=
    let rs := (lines.foldl (fun rs l => addRefs rs l.refs) #[]).filter (·.doc.render != "assumption")
    .chain (capital (pre ++ (if noted then #[] else causes rs) ++ text "we have")) lhs tall ((lines.zip notes).map fun (l, n) => (l.op, l.rhs, if noted then n else #[]))
  if fits (width lhs) then return out false true
  if fits 2 then return out true true
  return out (width lhs + widest > lineWidth) false

/-- The end of a sentence that gives a contradiction. -/
def contradicting (but : Option Doc) : Doc := match but with | some b => text ", which contradicts " ++ b | none => text ", a contradiction"

mutual

/-- Put a sentence in front, in the same paragraph if there is one. -/
partial def before (d : Doc) (bs : Array Block) : Array Block :=
  if d.isEmpty then bs else
  -- the last reason can still become "we have C"
  let isOpen := bs.size > 1 && (bs.back? matches some (.why ..)) && !bs.any (· matches .enough ..)
  let bs := if isOpen then finish bs.pop ++ bs.back?.toArray else finish bs
  match bs[0]? with
  | some (Block.para e) => #[.para (d ++ text " " ++ e)] ++ bs.extract 1 bs.size
  | some (Block.claim e p) => #[.claim (d ++ text " " ++ e) p] ++ bs.extract 1 bs.size
  | some (Block.chain lead l t ls) => #[.chain (d ++ text " " ++ lead) l t ls] ++ bs.extract 1 bs.size
  | _ => #[.para d] ++ bs

/-- `s` says what is to be shown, and `bs` proves it. -/
partial def showing (s : Doc) (bs : Array Block) (link : String := ", which ") : Array Block :=
  match bs[0]? with
  | some (Block.why rs _) => #[.para (capital s ++ text link ++ follows rs ++ text ".")] ++ finish (bs.extract 1 bs.size)
  | _ => before (capital s ++ text ".") bs

/-- Make sentences of the parts that are left. -/
partial def finish (bs : Array Block) : Array Block := Id.run do
  let mut out := #[]
  for h : i in [0:bs.size] do
    match bs[i] with
    | .why rs _ => out := out.push (.para (text (if i == 0 then "This " else "The claim ") ++ follows rs ++ text "."))
    | .against rs last c but =>
      let d := because last rs c.claim
      out := out.push (.para (sentence ((if i > 0 || !(causes rs).isEmpty || last != "" then #[] else text "then ") ++ d ++ contradicting but)))
    | .enough rs c => return out ++ showing (causes rs ++ text "it is enough to show that " ++ c.whole) (bs.extract (i + 1) bs.size)
    | .calc lhs lines => out := out.push (putChain #[] lhs lines)
    | b => out := out.push b
  return out

end

/-- Put `suffix` before the last full stop. -/
def endWith (suffix : String) (bs : Array Block) : Array Block :=
  match bs.back? with
  | some (Block.para d) => match (d.back? : Option (Kind × String)) with
    | some (.text, s) => if suffix != "" && s.endsWith "." then bs.pop.push (.para (d.pop ++ text ((s.dropEnd 1).toString ++ suffix ++ "."))) else bs
    | _ => bs
  | some (Block.chain lead lhs tall ls) =>
    if suffix == "" then bs else
    let ls := ls.mapIdx fun i (op, r, n) => (op, if i + 1 == ls.size then r.pop ++ (match (r.back? : Option (Kind × String)) with | some (k, s) => #[(k, (s.dropEnd 1).toString)] ++ text "," | none => #[]) else r, n)
    bs.pop ++ #[.chain lead lhs tall ls, .para (text ((suffix.dropWhile fun c => c == ',' || c == ' ').toString ++ "."))]
  | _ => bs

/-- The end of a longer proof of `c` says it again: "Therefore, by theorem T, we have C". -/
def conclude (c : Clause) (bs : Array Block) (suffix : String := "") : Array Block :=
  match bs.back? with
  | some (Block.why rs last) =>
    -- the last sentence said it
    if bs.size > 1 && last == c.key && rs.all (·.id == last) then finish bs.pop else
    let isEnough := bs.size > 1 && bs[bs.size - 2]! matches .enough ..
    if isEnough then (if suffix == "" then bs else endWith suffix (finish bs)) else
    if bs.size > 1 || suffix != "" then finish bs.pop ++ #[.para (capital (because last rs c.claim (if last == c.key then "" else c.key)) ++ text (suffix ++ "."))] else bs
  | some (Block.calc ..) => if suffix == "" then bs else endWith suffix (finish bs)
  | _ => bs

/-- `it is enough to show c`, and then `bs`. Two such sentences in a row are one, and so is a calculation that ends the proof. -/
def enoughThen (rs : Array Ref) (c : Clause) (bs : Array Block) : Array Block :=
  match bs[0]? with
  | some (Block.enough rs' c') => #[.enough (addRefs rs rs') c'] ++ bs.extract 1 bs.size
  | some (Block.why rs' last) => if rs'.all (·.kind == .method) then #[.why (addRefs rs rs') last] ++ bs.extract 1 bs.size else #[.enough rs c] ++ bs
  | _ => #[.enough rs c] ++ conclude c bs

/-- The sentences of a paragraph. -/
def sentencesOf (d : Doc) : Array Doc := Id.run do
  let mut out := #[]
  let mut cur : Doc := #[]
  for (k, s) in d.tidy do
    if k != .text then cur := cur.push (k, s); continue
    let ps := (s.splitOn ". ").toArray
    for h : i in [0:ps.size] do
      if i + 1 < ps.size then
        out := out.push (cur ++ text (ps[i] ++ "."))
        cur := #[]
      else cur := cur ++ text ps[i]
  return if cur.isEmpty then out else out.push cur

/-- The texts of a proof in their order. -/
partial def Block.docs : Block → Array Doc
  | .para d => #[d]
  | .claim d p => #[d] ++ p.flatMap docs
  | .chain lead lhs _ ls => #[lead, lhs] ++ ls.flatMap fun (_, a, b) => #[a, b]
  | .list is => is.flatMap (·.flatMap docs)
  | _ => #[]

partial def Block.map (f : Doc → Doc) : Block → Block
  | .para d => .para (f d)
  | .claim d p => .claim (f d) (p.map (·.map f))
  | .chain lead lhs tall ls => .chain (f lead) (f lhs) tall (ls.map fun (op, a, b) => (op, f a, f b))
  | .list is => .list (is.map (·.map (·.map f)))
  | b => b

/-- The text between the numbers of facts, such as "(1)", and those numbers. -/
def numbersIn (s : String) : Array (String × Option Nat) := Id.run do
  let mut out := #[]
  let mut cur := ""
  for h : i in [0:(s.splitOn "(").length] do
    let p := (s.splitOn "(")[i]
    let n? := if i == 0 then none else (p.splitOn ")").head?.bind fun n => if (p.splitOn ")").length > 1 then n.toNat? else none
    if let some n := n? then
      out := out.push (cur, some n)
      cur := (p.drop ((toString n).length + 1)).toString
    else cur := cur ++ (if i == 0 then "" else "(") ++ p
  return out.push (cur, none)

/-- A fact keeps its number only if the text refers to it. The numbers that are left are in order. `ps` is the statement. -/
def onlyUsed (ps : Array Doc) (bs : Array Block) : Array Doc × Array Block :=
  let all := (ps ++ bs.flatMap Block.docs).flatMap fun d => (d.filter (·.1 == .text)).flatMap fun (_, s) => (numbersIn s).filterMap (·.2)
  -- the first time is where the fact gets it
  let used := (all.filter fun k => (all.filter (· == k)).size > 1).foldl (fun ks k => if ks.contains k then ks else ks.push k) #[]
  let change (d : Doc) : Doc := d.map fun (k, s) => if k != .text then (k, s) else
    (k, String.join ((numbersIn s).toList.map fun (s, n?) => match n? with
      | none => s
      | some n => match used.idxOf? n with
        | some i => s ++ s!"({i + 1})"
        | none => (s.dropEnd 1).toString))
  (ps.map change, bs.map (·.map change))

/-- The sentence `d` after "Let `T` be …". -/
def afterLet (d : Doc) : Doc := match (d[0]? : Option (Kind × String)) with
  | some (.text, s) =>
    let s := if s.startsWith "Therefore, since " || s.startsWith "Therefore, by " then "Then " ++ (s.drop 11).toString
      else if s.startsWith "Since " then "Then since " ++ (s.drop 6).toString else if s.startsWith "By " then "Then by " ++ (s.drop 3).toString else s
    (#[(Kind.text, s)] : Doc) ++ d.extract 1 d.size
  | _ => d

/-- Say what the names of Lean in the formulas stand for, in the paragraph where they come up. -/
partial def explained (names : Array Named) (done : NameSet) (bs : Array Block) : Array Block × NameSet := Id.run do
  let mut done := done
  let mut out := #[]
  -- after the sentence, unless something follows it
  let isOpen (d : Doc) : Bool := match (d.back? : Option (Kind × String)) with | some (_, s) => s.endsWith ":" | none => true
  let join (ds : Array Doc) : Doc := joinWith (text " ") (text " ") ds
  -- a variable of the sentence is not there before it
  let put (d : Doc) (e : Said) : Doc :=
    if e.first.isEmpty then join (#[d] ++ e.after) else
    if startsWith d ["Let ", "Suppose "] then join (#[d] ++ e.first ++ e.after) else join (e.first ++ #[afterLet d] ++ e.after)
  -- before the last sentence
  -- "It follows that …" goes on with the paragraph before it
  let bs := bs.foldl (init := #[]) fun out b => match out.back?, b with
    | some (Block.para d), .para e => if startsWith e ["It follows that "] then out.pop.push (.para (d ++ text " " ++ e)) else out.push b
    | _, _ => out.push b
  let first (d : Doc) (e : Said) : Doc := if e.first.isEmpty then d else Id.run do
    let e := join e.first
    for k in [0:d.size] do
      let i := d.size - 1 - k
      if let (.text, s) := d[i]! then
        let ps := s.splitOn ". "
        if ps.length > 1 then
          return d.extract 0 i ++ text (". ".intercalate ps.dropLast ++ ". ") ++ e ++ text (" " ++ ps.getLast!) ++ d.extract (i + 1) d.size
    return e ++ text " " ++ d
  for b in bs do
    match b with
    | .para d =>
      let mut ds := #[]
      for d in sentencesOf d do
        let (e, t) := explain names done #[d] (write := isOpen d)
        done := t
        ds := ds.push (if isOpen d then first d e else put d e)
      out := out.push (.para (joinWith (text " ") (text " ") ds))
    | .claim d p =>
      let (e, t) := explain names done #[d]
      let (p, t) := explained names t p
      done := t
      out := out.push (.claim (put d e) p)
    | .chain lead lhs tall ls =>
      let (e, t) := explain names done (#[lead, lhs] ++ ls.flatMap fun (_, a, b) => #[a, b]) (write := true)
      done := t
      out := out.push (.chain (first lead e) lhs tall ls)
    | .list is =>
      let mut is' := #[]
      for i in is do
        let (i, t) := explained names done i
        done := t
        is' := is'.push i
      out := out.push (.list is')
    | b => out := out.push b
  return (out, done)

/-- Is the letter `l` in a formula of `d`? -/
def mentions (l : String) (d : Doc) : Bool :=
  d.any fun (k, s) => k == .math && ((s.split fun c => !c.isAlphanum && c != '\'').toList.map (·.toString)).contains l

/-- "Let `T` be the set of all `x` that …", before the first sentence with the letter `T`. -/
partial def introduced (sets : Array (String × Doc)) (bs : Array Block) : Array Block := Id.run do
  let mut out := bs
  for (l, long) in sets do
    let lead := text "Let " ++ math l ++ text " be " ++ long ++ text "."
    let inText (d : Doc) : Doc := Id.run do
      let mut out := #[]
      let mut isDone := false
      for s in sentencesOf d do
        if !isDone && mentions l s then
          out := out.push lead |>.push (afterLet s)
          isDone := true
        else out := out.push s
      return joinWith (text " ") (text " ") out
    out := (go l lead inText out).1
  return out
where
  go (l : String) (lead : Doc) (inText : Doc → Doc) (bs : Array Block) : Array Block × Bool := Id.run do
    let mut out := #[]
    let mut isDone := false
    for b in bs do
      if isDone then out := out.push b; continue
      match b with
      | .para d =>
        isDone := mentions l d
        out := out.push (.para (if isDone then inText d else d))
      | .claim d p =>
        if mentions l d then out := out.push (.claim (inText d) p); isDone := true else
        let (p, x) := go l lead inText p
        out := out.push (.claim d p); isDone := x
      | .chain a b c ls =>
        isDone := mentions l (a ++ b) || ls.any fun (_, x, y) => mentions l (x ++ y)
        out := out.push (.chain (if isDone then lead ++ text " " ++ a else a) b c ls)
      | .list is =>
        let mut is' := #[]
        -- each case has its own variables
        for i in is do
          let (i, x) := go l lead inText i
          is' := is'.push i
          isDone := isDone || x
        out := out.push (.list is')
      | b => out := out.push b
    return (out, isDone)

/-- What a case starts with. -/
structure Opening where
  /-- "let `x ∈ s`" -/
  lets : Array Doc := #[]
  facts : Array Out := #[]
  keys : Array String := #[]
deriving Inhabited

def Opening.doc (o : Opening) (first : Doc := #[]) : Doc :=
  let a := joinWith (text ", ") (text ", and ") o.lets
  let b := if o.facts.isEmpty then #[] else text "suppose that " ++ factList o.facts
  if a.isEmpty && b.isEmpty then #[]
  else if a.isEmpty then sentence (first ++ b)
  else sentences #[sentence (first ++ a), if b.isEmpty then b else sentence b]

/-- A case or a part, with what it starts with, what it shows, and the proof of that. `first` is for the first sentence, such as "for the other direction, ".
`again` is whether to say `c`. -/
def caseOf (o : Opening) (c : Option Clause) (bs : Array Block) (first : Doc := #[]) (again : Bool := true) (suffix : String := "") : Array Block := Id.run do
  -- the case has just said it
  let drop (rs : Array Ref) : Array Ref := rs.filter fun r => !((r.kind == .fact || r.kind == .place) && o.keys.contains r.clause.key)
  let bs := if o.keys.isEmpty then bs else bs.map fun
    | .calc l ls => .calc l (ls.map fun l => { l with refs := l.refs.filter fun r => !(r.kind == .fact && o.keys.contains r.id) })
    | .against rs l c b => .against (drop rs) l c b
    | b => b
  let end_ := text (suffix ++ ".")
  if o.lets.isEmpty && o.facts.isEmpty then
    let some c := c | return before (sentence first) bs
    match bs with
    | #[.why rs _] => return #[.para (capital (first ++ because "" rs c.claim c.key) ++ end_)]
    | _ => return if again then showing (first ++ text "we show that " ++ c.whole) (conclude c bs suffix) else before (if first.isEmpty then #[] else sentence first) (conclude c bs suffix)
  if o.lets.isEmpty then
    let if_ := first ++ text "if " ++ factList o.facts ++ text ", then "
    match bs with
    | #[.why rs _] =>
      let rs := drop rs
      if let some c := c then if again || width c.whole ≤ 50 then return #[.para (capital (if_ ++ because "" rs (if (causes rs).isEmpty then c.whole else c.claim) c.key) ++ end_)]
      return #[.para (capital (if_ ++ text "the claim " ++ follows rs) ++ end_)]
    | #[.calc lhs ls] => return endWith suffix #[putChain if_ lhs ls]
    | #[.para _] => if let some c := c then if again then return before (sentence (if_ ++ c.whole)) bs
    | #[.against rs _ c but] => return #[.para (capital (if_ ++ because "" rs c.claim ++ contradicting but ++ text "."))]
    | _ => pure ()
  let head := o.doc first
  if let #[.against rs _ c but] := bs then return #[.para (head ++ text " " ++ capital (text "then " ++ because "" rs c.claim ++ contradicting but ++ text "."))]
  if let #[.calc lhs ls] := bs then return before head (endWith suffix #[putChain (text "then ") lhs ls])
  match c, bs with
  | some c, #[.why rs _] => return #[.para (head ++ text " " ++ capital (text "then " ++ because "" (drop rs) (if (causes (drop rs)).isEmpty then c.whole else c.claim)) ++ end_)]
  | some c, _ => return if again then before head (showing (text "we show that " ++ c.whole) (conclude c bs suffix)) else before head (conclude c bs suffix)
  | none, _ => return before head bs

end Paclib.English
