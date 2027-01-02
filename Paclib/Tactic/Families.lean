import Paclib.Tactic.Bundles
import Mathlib.Order.Monotone.Defs
import Mathlib.Tactic.CategoryTheory.Reassoc

/-!
# From a bundle to a family of any size (docs/families.md)

A bundle often spells out one idea for two, three or four objects: three rings `R₁ R₂ R₃` with a homomorphism between any two, or
`i₁ ≠ i₂`, `i₁ ≠ i₃`, `i₂ ≠ i₃`. This tool finds the variables that play the same role and turns them into a family, in two steps.

**Symmetry.** Variables of the same type are taken as the *indices*. Every other variable is indexed by those in its type: `σ₁₂ : R₁ →+* R₂`
gets the index `(1, 2)`. Variables with the same type up to the index become one function, so `R₁ R₂ R₃` becomes `R : I → Type` and the
homomorphisms become `σ i j : R i →+* R j`. Hypotheses that are the same up to the index become one *law*.

**Any size.** The indices `1, 2, 3` are replaced by any type `I`. For this a law has to hold for *all* indices, and not only for those that the
bundle lists. What is missing is proved from the bundle, for example `σ₃₂ ∘ σ₁₃ = σ₁₂` from the hypotheses for `σ₁₂`, `σ₂₃` and `σ₃₂`. What cannot be
proved says which pairs `i, j` the family is about. The tool takes the first of these that works:

1. all pairs, where `σ i i` is the identity;
2. all pairs with `i ≠ j`;
3. the pairs with `i ≤ j`, or `i < j`, in a preorder on `I`;
4. the pairs with `r i j`, for a relation `r` on `I`. This always works, so it says less than the others.

**The check.** Lean proves that the bundle is a case of the family: the hypotheses of the bundle hold *exactly when* the laws hold for the
family with two, three, … members. The theorem goes through the kernel. Whether the family is worth a name is for a person to say.

The variables have to fit in one universe, because a family is one function.
-/

namespace Paclib.Families

open Lean Meta Elab Bundles

/-! ### Index types -/

/-- The indices of a bundle with two of them. -/
inductive Ix2 | one | two deriving DecidableEq
@[inherit_doc Ix2] inductive Ix3 | one | two | three deriving DecidableEq
@[inherit_doc Ix2] inductive Ix4 | one | two | three | four deriving DecidableEq
@[inherit_doc Ix2] inductive Ix5 | one | two | three | four | five deriving DecidableEq
@[inherit_doc Ix2] inductive Ix6 | one | two | three | four | five | six deriving DecidableEq

def ixName : Nat → Option Name
  | 2 => some ``Ix2 | 3 => some ``Ix3 | 4 => some ``Ix4 | 5 => some ``Ix5 | 6 => some ``Ix6 | _ => none

def ixCtors (env : Environment) (ix : Name) : Array Name :=
  match env.find? ix with
  | some (.inductInfo v) => v.ctors.toArray
  | _ => #[]

/-- The preorder of a table. -/
@[reducible] def tablePreorder {I : Type} (t : I → I → Bool) (hr : ∀ i, t i i = true)
    (ht : ∀ i j k, t i j = true → t j k = true → t i k = true) : Preorder I where
  le i j := t i j = true
  le_refl := hr
  le_trans := ht

/-! ### The bundle -/

/-- A tuple of indices. -/
abbrev Tuple := Array Nat

/-- Which pairs of indices a family of homomorphisms, or a law, is about. -/
inductive Cond | all | ne | le | lt | rel
deriving BEq, Inhabited, Repr

/-- Variables that are one function of the index. -/
structure Role where
  /-- the name of the function -/
  name : Name
  arity : Nat
  /-- its members: the variable for each tuple -/
  at_ : Array (Tuple × Expr)
  /-- the pairs that a role with two indices is about -/
  cond : Cond := .all
  inst : Bool := false
deriving Inhabited

/-- Hypotheses that are one statement about the indices. -/
structure Law where
  arity : Nat
  /-- the tuples that the bundle lists, with the hypothesis for each -/
  at_ : Array (Tuple × Nat)
deriving Inhabited

structure Result where
  /-- the number of indices in the bundle -/
  size : Nat
  cond : Cond
  /-- the index variables of the bundle -/
  indices : Array String
  binders : Array String
  laws : Array String
  /-- laws of the bundle that the others imply -/
  implied : Array String
  /-- equal for two bundles that give the same family -/
  key : UInt64
  hyps : Nat
  /-- `∀ (variables), (the hypotheses) ↔ (the laws of the family with `size` members)` -/
  thm : Expr
  proof : Expr

def Cond.text : Cond → String
  | .all | .ne => "all pairs"
  | .le | .lt => "a preorder"
  | .rel => "a relation"

/-! ### Proving what the bundle does not list -/

/-- The parts of a hypothesis that is a structure of propositions, such as the equation in `RingHomCompTriple σ₁₂ σ₂₃ σ₁₃`, and equations of
maps at each point. -/
partial def parts (h : Expr) (depth := 2) : MetaM (Array (Expr × Expr)) := do
  let ty ← whnfR (← instantiateMVars (← inferType h))
  if ty.isForall then
    return ← forallTelescopeReducing ty fun xs _ => do
      (← parts (mkAppN h xs) depth).mapM fun (t, p) => return (← mkForallFVars xs t, ← mkLambdaFVars xs p)
  let env ← getEnv
  let mut out := #[(ty, h)]
  if let some (_, _, _) := ty.eq? then
    try
      let p ← mkAppM ``DFunLike.congr_fun #[h]
      let t ← instantiateMVars (← inferType p)
      -- `(g.comp f) x` is `g (f x)`. Only what holds by definition is used: `simp` could prove the fact and lose it
      let (t', _) ← dsimp t (← simpCtx)
      unless t'.isTrue do out := out.push (t', ← mkExpectedTypeHint p t')
    catch _ => pure ()
  if depth > 0 then
    if let some n := ty.getAppFn.constName? then
      if isStructure env n && !(n == ``And || n == ``Iff || n == ``Nonempty) then
        for f in getStructureFields env n do
          try
            let p ← mkProjection h f
            if ← isProof p then out := out ++ (← parts p (depth - 1))
          catch _ => pure ()
  return out
where
  simpCtx : MetaM Simp.Context := do
    Simp.mkContext {} (simpTheorems := #[← getSimpTheorems]) (congrTheorems := ← getSimpCongrTheorems)

/-- Prove `goal` from `facts`, a list of statements with their proofs. -/
def prove (facts : Array (Expr × Expr)) (goal : Expr) : MetaM (Option Expr) := do
  for (t, p) in facts do
    if t == goal then return some p
  for (t, p) in facts do
    if ← withReducible (isDefEq t goal) then return some p
  if let some goal' := swap? goal then
    for (t, p) in facts do
      if t == goal' then
        if let some q ← observing? (mkAppM ``Eq.symm #[p] <|> mkAppM ``Ne.symm #[p]) then return some q
  let facts' ← facts.filterM fun (t, _) => return !t.isTrue
  let decls := facts'.mapIdx fun i (t, _) => (Name.mkSimple s!"fact{i}", fun _ => pure t)
  withLocalDeclsD decls fun hs => do
    let tac ← `(tactic| first
      | assumption
      | infer_instance
      | (intros; first
          | grind
          | (constructor <;> (try refine DFunLike.ext _ _ fun x => ?_) <;> (try dsimp) <;> grind)
          | (refine DFunLike.ext _ _ fun x => ?_; (try dsimp); grind)
          | (simp_all; done)))
    let msgs ← Core.getMessageLog
    -- running out of time counts as not proved
    let r ← tryCatchRuntimeEx (withHeartbeats' do
        let m ← mkFreshExprSyntheticOpaqueMVar goal
        let (gs, _) ← Term.TermElabM.run <| Term.withSynthesize <| Tactic.run m.mvarId! (Tactic.withoutRecover (Tactic.evalTactic tac))
        unless gs.isEmpty do return none
        let p ← instantiateMVars m
        if p.hasSorry || p.hasExprMVar then return none
        return some p) (fun _ => return none)
    Core.setMessageLog msgs
    let some p := r | return none
    return some ((← mkLambdaFVars hs p).beta (facts'.map (·.2)))
where
  withHeartbeats' (x : MetaM (Option Expr)) : MetaM (Option Expr) :=
    withCurrHeartbeats <| withTheReader Core.Context (fun c => { c with maxHeartbeats := 20000 * 1000 }) x

/-! ### Finding the roles -/

/-- The classes of variables that look alike: first by type, and then finer and finer, by what the types and hypotheses say about
them. A class has at least two members. Large classes come first. -/
def candidates (xs : Array Expr) (types hyps : Array Expr) : Array (Array Nat) := Id.run do
  let n := xs.size
  let idx : Std.HashMap Expr Nat := .ofList (xs.toList.zipIdx)
  -- a statement with the colours of the variables in place of the variables, and `x` marked
  let look (col : Array UInt64) (e : Expr) (x : Nat) : UInt64 :=
    (e.replace fun s => (idx[s]?).map fun i => if i == x then mkConst `me else mkNatLit col[i]!.toNat).hash
  let mut col : Array UInt64 := types.map fun t => (t.replace fun s => if s.isFVar then some (mkConst `v) else none).hash
  let mut out : Array (Array Nat) := #[]
  for _ in [0:4] do
    let mut cls : Std.HashMap UInt64 (Array Nat) := {}
    for i in [0:n] do
      -- the indices have no other index in their type
      cls := cls.alter (mixHash col[i]! types[i]!.hash) fun o => some ((o.getD #[]).push i)
    for (_, c) in cls.toList do
      if c.size ≥ 2 && c.size ≤ 6 && !out.contains c then out := out.push c
    col := Array.ofFn (n := n) fun i => Id.run do
      let mut hs : Array UInt64 := #[]
      for e in types ++ hyps do
        if e.containsFVar xs[i]!.fvarId! then hs := hs.push (look col e i)
      return hs.qsort (· < ·) |>.foldl mixHash (mixHash col[i]! types[i]!.hash)
  return out.insertionSort fun a b => a.size > b.size || (a.size == b.size && a[0]! < b[0]!)

/-- The free variables of `e` from left to right. -/
partial def fvarsOf (e : Expr) (acc : Array Expr := #[]) : Array Expr :=
  match e with
  | .fvar _ => if acc.contains e then acc else acc.push e
  | .app f a => fvarsOf a (fvarsOf f acc)
  | .lam _ t b _ | .forallE _ t b _ => fvarsOf b (fvarsOf t acc)
  | .letE _ t v b _ => fvarsOf b (fvarsOf v (fvarsOf t acc))
  | .mdata _ b | .proj _ _ b => fvarsOf b acc
  | _ => acc

/-- `R₁` ↦ `R`, `σ₁₂` ↦ `σ`, `i'` ↦ `i`. -/
def stem (s : String) : String :=
  let r := (s.trimAsciiEnd.toString.toList.reverse.dropWhile fun c => c.isDigit || "₀₁₂₃₄₅₆₇₈₉'′_ₗᵣ✝".toList.contains c).reverse
  if r.isEmpty then s else String.ofList r

structure Shape where
  size : Nat
  /-- variables and hypotheses that are not about an index -/
  fixed : Array Expr
  fixedHyps : Array Nat
  /-- the indices first, then the others, each after those in its type -/
  roles : Array Role
  laws : Array Law

/-- The members of a role by variable. -/
def Shape.find (s : Shape) (x : Expr) : Option (Nat × Tuple) := Id.run do
  for r in s.roles, i in [0:s.roles.size] do
    for (t, y) in r.at_ do if y == x then return some (i, t)
  return none

/-- Take the variables `cls` as the indices, and find the roles of the other variables and the laws. -/
def shapeOf (xs types hyps : Array Expr) (isInst : Array Bool) (cls : Array Nat) : MetaM (Option Shape) := do
  let mut tuple : Std.HashMap Expr Tuple := {}
  for c in cls, i in [0:cls.size] do tuple := tuple.insert xs[c]! #[i]
  let tupleOf (tuple : Std.HashMap Expr Tuple) (e : Expr) : Tuple := Id.run do
    let mut t : Tuple := #[]
    for x in fvarsOf e do for i in tuple.getD x #[] do unless t.contains i do t := t.push i
    return t
  -- by type
  for x in xs, i in [0:xs.size] do
    if cls.contains i then
      unless (tupleOf tuple types[i]!).isEmpty do return none
    else tuple := tuple.insert x (tupleOf tuple types[i]!)
  -- families that only a hypothesis ties to the indices: `f a₁ = b₁`, `f a₂ = b₂`
  for x in xs, i in [0:xs.size] do
    unless (tuple.getD x #[]).isEmpty && !cls.contains i && !isInst[i]! do continue
    let same := (List.range xs.size).toArray.filter fun j => (tuple.getD xs[j]! #[]).isEmpty && !cls.contains j && types[j]! == types[i]!
    unless same.size == cls.size do continue
    let blank (e y : Expr) : Expr := e.replace fun s =>
      if s == y then some (mkConst `me) else if s.isFVar && !(tuple.getD s #[]).isEmpty then some (mkConst `ix) else none
    for h in hyps do
      if !h.containsFVar x.fvarId! then continue
      let ts := same.map fun j => (hyps.filter fun h' => blank h' xs[j]! == blank h x).map (tupleOf tuple)
      if ts.all fun t => t.size == 1 && t[0]!.size == 1 then
        let is := ts.map (·[0]![0]!)
        if (List.range cls.size).all is.contains then
          for j in same, k in is do tuple := tuple.insert xs[j]! #[k]
          break
  let fixed := xs.filter fun x => (tuple.getD x #[]).isEmpty
  -- roles
  let mut s : Shape := { size := cls.size, fixed, fixedHyps := #[], roles := #[], laws := #[] }
  let mut keys : Array Expr := #[]
  let pattern (s : Shape) (t : Tuple) (e : Expr) : Expr := e.replace fun x =>
    if x.isFVar then (s.find x).map fun (r, u) =>
      mkAppN (mkConst (.num `role r)) (u.map fun i => mkNatLit ((t.idxOf? i).getD 99))
    else none
  let order := cls ++ (List.range xs.size).toArray.filter (!cls.contains ·)
  for i in order do
    let t := tuple.getD xs[i]! #[]
    if t.isEmpty then continue
    if t.size > 3 then return none
    let p := mkApp2 (mkConst `type) (pattern s t types[i]!) (mkNatLit (if cls.contains i then 0 else t.size))
    let name := (← xs[i]!.fvarId!.getUserName).eraseMacroScopes.toString
    let mut done := false
    for k in keys, j in [0:keys.size] do
      if k == p && !(s.roles[j]!.at_.any (·.1 == t)) then
        s := { s with roles := s.roles.modify j fun r => { r with at_ := r.at_.push (t, xs[i]!) } }
        done := true
        break
    unless done do
      keys := keys.push p
      s := { s with roles := s.roles.push { name := .mkSimple name, arity := t.size, at_ := #[(t, xs[i]!)], inst := isInst[i]! } }
  for r in s.roles do
    if r.arity == 1 && r.at_.size != s.size then return none
    if r.arity == 3 && r.at_.size != s.size * (s.size - 1) * (s.size - 2) then return none
  -- a function has the name that its members share
  let mut used : Array Name := (← fixed.mapM (·.fvarId!.getUserName)) ++ #[`I, `i, `j, `k, `l]
  let mut roles := #[]
  for r in s.roles do
    let ns ← r.at_.mapM fun (_, x) => return (← x.fvarId!.getUserName).eraseMacroScopes.toString
    let st := stem ns[0]!
    let mut n := Name.mkSimple (if ns.all (stem · == st) then st else ns[0]!)
    if used.contains n then n := if [`I, `i, `j, `k, `l].contains n then `x else r.name
    while used.contains n do n := .mkSimple s!"{n}'"
    used := used.push n
    roles := roles.push { r with name := n }
  s := { s with roles }
  -- laws
  let mut lkeys : Array Expr := #[]
  for h in hyps, k in [0:hyps.size] do
    let t := tupleOf tuple h
    if t.isEmpty then s := { s with fixedHyps := s.fixedHyps.push k }; continue
    if t.size > 4 then return none
    let p := pattern s t h
    match lkeys.idxOf? p with
    | some j =>
      -- the same hypothesis twice
      if s.laws[j]!.at_.any (·.1 == t) then return none
      s := { s with laws := s.laws.modify j fun l => { l with at_ := l.at_.push (t, k) } }
    | none =>
      lkeys := lkeys.push p
      s := { s with laws := s.laws.push { arity := t.size, at_ := #[(t, k)] } }
  return some s

/-! ### Which pairs -/

abbrev Rel := Array (Array Bool)

def Rel.has (r : Rel) (i j : Nat) : Bool := r[i]![j]!

def tuples (n : Nat) : Nat → Array Tuple
  | 0 => #[#[]]
  | k + 1 => (tuples n k).flatMap fun t => (Array.range n).map t.push

def distinct (t : Tuple) : Bool := (List.range t.size).all fun i => (List.range i).all fun j => t[i]! != t[j]!

def Rel.transitive (r : Rel) : Bool :=
  (tuples r.size 3).all fun t => !(r.has t[0]! t[1]! && r.has t[1]! t[2]!) || r.has t[0]! t[2]!

def Rel.antisymm (r : Rel) : Bool :=
  (tuples r.size 2).all fun t => t[0]! == t[1]! || !(r.has t[0]! t[1]! && r.has t[1]! t[0]!)

/-- Is the family with this condition about the pair? `r` is reflexive when it is a preorder. -/
def Cond.holds (c : Cond) (r : Rel) (i j : Nat) : Bool :=
  match c with
  | .all => true
  | .ne => i != j
  | .le | .rel => r.has i j
  | .lt => r.has i j && !r.has j i

/-- What a law needs besides the pairs that its homomorphisms are about. -/
inductive Extra | none | distinct | chain (c : Cond)
deriving BEq, Inhabited

/-! ### Building the family -/

/-- Everything that is fixed while one bundle is generalized. -/
structure Setting where
  hyps : Array Expr
  /-- proofs of the hypotheses -/
  proofs : Array Expr
  facts : Array (Expr × Expr)
  shape : Shape
  rel : Rel
  /-- is there a relation on the index type -/
  kind : Cond
  /-- the identity maps for `σ i i`, for each role with two indices, if they are used -/
  diag : Std.HashMap (Nat × Nat) Expr

/-- The positions in a law of the pairs that its homomorphisms are about, with the condition of each. -/
def pairsIn (s : Shape) (t : Tuple) (e : Expr) : Array (Nat × Nat × Cond) := Id.run do
  let mut out := #[]
  for x in fvarsOf e do
    if let some (r, u) := s.find x then
      if u.size == 2 then
        let p := ((t.idxOf? u[0]!).getD 0, (t.idxOf? u[1]!).getD 0, s.roles[r]!.cond)
        unless out.contains p do out := out.push p
  return out

/-- The member of a role at a tuple, in the variables of the bundle. -/
def Setting.member (c : Setting) (r : Nat) (t : Tuple) : Option Expr :=
  match c.shape.roles[r]!.at_.find? (·.1 == t) with
  | some (_, x) => some x
  | none => if t.size == 2 && t[0]! == t[1]! then c.diag[(r, t[0]!)]? else none

/-- The hypothesis `e`, which is about the tuple `t`, for the tuple `u`. -/
def Setting.move (c : Setting) (t u : Tuple) (e : Expr) : Option Expr := Id.run do
  let mut ok := true
  for x in fvarsOf e do
    if let some (r, v) := c.shape.find x then
      if (c.member r (v.map fun i => u[(t.idxOf? i).getD 0]!)).isNone then ok := false
  unless ok do return none
  return some <| e.replace fun x => if x.isFVar then (c.shape.find x).bind fun (r, v) =>
    c.member r (v.map fun i => u[(t.idxOf? i).getD 0]!) else none

/-- The identity on a type of maps `M X X`. -/
def identity? (ty : Expr) : MetaM (Option Expr) := do
  let env ← getEnv
  let ty ← instantiateMVars ty
  let some n := ty.getAppFn.constName? | return none
  let cands := #[n ++ `id, n ++ `refl, `CategoryTheory.CategoryStruct.id]
  for c in cands do
    unless env.contains c do continue
    let r ← try
        let f ← mkConstWithFreshMVarLevels c
        let (ms, bis, t) ← forallMetaTelescopeReducing (← inferType f)
        if ← isDefEq t ty then
          for m in ms, bi in bis do
            if bi.isInstImplicit then
              let m' ← instantiateMVars m
              if m'.isMVar then m.mvarId!.assign (← synthInstance (← inferType m'))
          let e ← instantiateMVars (mkAppN f ms)
          pure (if e.hasExprMVar then none else some e)
        else pure none
      catch _ => pure none
    if r.isSome then return r
  return none

/-- One way to read the law `l`: for which tuples it is stated. -/
def valid (c : Setting) (l : Law) (e : Expr) (x : Extra) (u : Tuple) : Bool := Id.run do
  let t := l.at_[0]!.1
  for (a, b, cd) in pairsIn c.shape t e do
    unless cd.holds c.rel u[a]! u[b]! do return false
  match x with
  | .none => return true
  | .distinct => return distinct u
  | .chain cd => return (List.range (u.size - 1)).all fun a => cd.holds c.rel u[a]! u[a + 1]!

/-- A law read for all the tuples it is stated for, with a proof for each. -/
structure Read where
  law : Law
  extra : Extra
  proofs : Array (Tuple × Expr)
deriving Inhabited

/-- Prove the law for every tuple, or fail. The proofs are remembered. -/
def readLaw (c : Setting) (l : Law) (x : Extra) : StateRefT (Std.HashMap Expr (Option Expr)) MetaM (Option Read) := do
  let (t, k) := l.at_[0]!
  let e := c.hyps[k]!
  let us := (tuples c.shape.size l.arity).filter (valid c l e x)
  -- what the bundle lists has to be covered
  unless l.at_.all fun (u, _) => us.contains u do return none
  let mut out := #[]
  for u in us do
    match l.at_.find? (·.1 == u) with
    | some (_, k) => out := out.push (u, c.proofs[k]!)
    | none =>
      let some g := c.move t u e | return none
      let p ← match (← get)[g]? with
        | some p => pure p
        | none =>
          let p ← prove c.facts g
          modify (·.insert g p)
          pure p
      let some p := p | trace[debug] "not proved: {g}"; return none
      out := out.push (u, p)
  return some { law := l, extra := x, proofs := out }

/-! ### The statement -/

/-- `Ix3.rec (motive := m) a b c i`. -/
def cases (ix : Name) (motive : Expr) (leaves : Array Expr) (i : Expr) : MetaM Expr := do
  let lvl ← getLevel (motive.beta #[i])
  return mkApp (mkAppN (mkApp (mkConst (ix ++ `rec) [lvl]) motive) leaves) i

/-- `fun i₁ … iₖ => _`, given by its value at each tuple. `type` is its type at `i₁ … iₖ`. -/
partial def byCases (ix : Name) (k : Nat) (type : Array Expr → MetaM Expr) (leaf : Tuple → MetaM Expr) : MetaM Expr := do
  let ctors := (ixCtors (← getEnv) ix).map (mkConst ·)
  -- the types of what is left after `done`
  let rec restType (done : Array Expr) : MetaM Expr := do
    if done.size == k then type done else
      withLocalDeclD `i (mkConst ix) fun i => do mkForallFVars #[i] (← restType (done.push i))
  let rec go (done : Tuple) : MetaM Expr := do
    if done.size == k then leaf done else
      let pre := done.map (ctors[·]!)
      withLocalDeclD `i (mkConst ix) fun i => do
        let motive ← mkLambdaFVars #[i] (← restType (pre.push i))
        let leaves ← (Array.range ctors.size).mapM fun a => go (done.push a)
        mkLambdaFVars #[i] (← cases ix motive leaves i)
  go #[]

/-- A relation as a function to `Bool` on the index type. -/
def tableOf (ix : Name) (r : Rel) : MetaM Expr :=
  byCases ix 2 (fun _ => pure (mkConst ``Bool)) fun t => pure (toExpr (r.has t[0]! t[1]!))

/-- `goal` from `h : false = true`. -/
def absurdB (h goal : Expr) : MetaM Expr := mkAppOptM ``Bool.noConfusion #[goal, mkConst ``Bool.false, mkConst ``Bool.true, h]

/-- A reflexive and transitive relation as a preorder on the index type. -/
def preorderOf (ix : Name) (r : Rel) : MetaM Expr := do
  let table ← tableOf ix r
  let tab (i j : Expr) : Expr := mkApp2 table i j
  let isT (b : Expr) : MetaM Expr := mkEq b (mkConst ``Bool.true)
  let rfl' ← mkEqRefl (mkConst ``Bool.true)
  let hr ← byCases ix 1 (fun is => isT (tab is[0]! is[0]!)) fun _ => pure rfl'
  let ht ← byCases ix 3 (fun is => do mkArrow (← isT (tab is[0]! is[1]!)) (← mkArrow (← isT (tab is[1]! is[2]!)) (← isT (tab is[0]! is[2]!)))) fun t => do
    let b (i j : Nat) := toExpr (r.has i j)
    let T ← isT (b t[0]! t[2]!)
    withLocalDeclsDND #[(`h, ← isT (b t[0]! t[1]!)), (`h', ← isT (b t[1]! t[2]!))] fun hs => do
      let p ← if r.has t[0]! t[2]! then pure rfl' else if r.has t[0]! t[1]! then absurdB hs[1]! T else absurdB hs[0]! T
      mkLambdaFVars hs p
  mkAppM ``tablePreorder #[table, hr, ht]

/-- The index type and what is on it: `I`, and a preorder or a relation. -/
structure Index where
  type : Expr
  /-- the instance or the relation -/
  extra : Option Expr

def condProp (ix : Index) (c : Cond) (i j : Expr) : MetaM Expr :=
  match c with
  | .all => pure (mkConst ``True)
  | .ne => mkAppM ``Ne #[i, j]
  | .le => do mkAppOptM ``LE.le #[ix.type, some (← mkAppOptM ``Preorder.toLE #[ix.type, ix.extra]), i, j]
  | .lt => do mkAppOptM ``LT.lt #[ix.type, some (← mkAppOptM ``Preorder.toLT #[ix.type, ix.extra]), i, j]
  | .rel => pure (mkApp2 (ix.extra.getD default) i j)

/-- The functions of a family. -/
structure Funs where
  ix : Index
  roles : Array Expr

/-- Write `e`, which is about the tuple `t`, for the indices `is`. `h a b c` proves the condition `c` for the positions `a` and `b`. -/
def Shape.general (s : Shape) (f : Funs) (t : Tuple) (is : Array Expr) (h : Nat → Nat → Cond → MetaM Expr) (e : Expr) : MetaM Expr := do
  let mut m : Std.HashMap Expr Expr := {}
  for x in fvarsOf e do
    if let some (r, u) := s.find x then
      let pos := u.map fun i => (t.idxOf? i).getD 0
      let mut v := mkAppN f.roles[r]! (pos.map (is[·]!))
      let cd := s.roles[r]!.cond
      if u.size == 2 && cd != .all then v := .app v (← h pos[0]! pos[1]! cd)
      m := m.insert x v
  return e.replace fun x => if x.isFVar then m[x]? else none

/-- The type of a role, as a function on indices. -/
def Shape.roleType (s : Shape) (f : Funs) (r : Nat) : MetaM Expr := do
  let role := s.roles[r]!
  let (t, x) := role.at_[0]!
  let ty ← inferType x
  let names := #[`i, `j, `k, `l]
  let decls := (Array.range role.arity).map fun a => (names[a]!, fun _ => pure f.ix.type)
  withLocalDeclsD decls fun is => do
    if role.arity == 2 && role.cond != .all then
      withLocalDeclD `h (← condProp f.ix role.cond is[0]! is[1]!) fun h => do
        mkForallFVars (is.push h) (← s.general f t is (fun _ _ _ => pure h) ty)
    else mkForallFVars is (← s.general f t is (fun _ _ _ => throwError "no condition") ty)

/-- Introduce the functions of the family, each after those in its type. -/
partial def Shape.withRoles {α} (s : Shape) (ix : Index) (fs : Array Expr) (k : Array Expr → MetaM α) : MetaM α := do
  if fs.size == s.roles.size then k fs else
    let r := s.roles[fs.size]!
    withLocalDecl r.name (if r.inst then .instImplicit else .default) (← s.roleType ⟨ix, fs⟩ fs.size) fun f => s.withRoles ix (fs.push f) k

/-- The conditions of a law, as pairs of positions. Those that follow by transitivity are left out. -/
def conditions (s : Shape) (l : Law) (e : Expr) (x : Extra) : Array (Nat × Nat × Cond) := Id.run do
  let t := l.at_[0]!.1
  let mut cs := (pairsIn s t e).filter (·.2.2 != .all)
  match x with
  | .none => pure ()
  | .distinct => for a in [0:t.size] do for b in [a + 1:t.size] do
      unless cs.contains (a, b, .ne) || cs.contains (b, a, .ne) do cs := cs.push (a, b, .ne)
  | .chain c => for a in [0:t.size - 1] do unless cs.contains (a, a + 1, c) do cs := cs.push (a, a + 1, c)
  for (a, b, c) in cs do
    if (c == .le || c == .lt) && a != b then
      let rest := cs.filter (· != (a, b, c))
      if (List.range t.size).any fun m => rest.contains (a, m, c) && rest.contains (m, b, c) then cs := rest
  return cs

/-- A proof of the condition `c` for the positions `a` and `b`, from those in the context. -/
def condProof (ix : Index) (cs : Array (Nat × Nat × Cond)) (hs is : Array Expr) (a b : Nat) (c : Cond) : MetaM Expr := do
  if let some k := cs.idxOf? (a, b, c) then return hs[k]!
  if c == .ne then if let some k := cs.idxOf? (b, a, c) then return ← mkAppM ``Ne.symm #[hs[k]!]
  for m in [0:is.size] do
    if let (some k, some k') := (cs.idxOf? (a, m, c), cs.idxOf? (m, b, c)) then
      let n := if c == .le then ``Preorder.le_trans else ``lt_trans
      if c == .le then return ← mkAppOptM n #[ix.type, ix.extra, is[a]!, is[m]!, is[b]!, hs[k]!, hs[k']!]
      return ← mkAppOptM n #[ix.type, ix.extra, is[a]!, is[m]!, is[b]!, hs[k]!, hs[k']!]
  throwError "a condition is missing"

/-- A law of the family. -/
def Shape.lawType (s : Shape) (f : Funs) (l : Law) (e : Expr) (x : Extra) : MetaM Expr := do
  let t := l.at_[0]!.1
  let names := #[`i, `j, `k, `l]
  let cs := conditions s l e x
  withLocalDeclsD ((Array.range t.size).map fun a => (names[a]!, fun _ => pure f.ix.type)) fun is => do
    withLocalDeclsDND (← cs.mapIdxM fun k (a, b, c) => return (.mkSimple s!"h{k + 1}", ← condProp f.ix c is[a]! is[b]!)) fun hs => do
      mkForallFVars (is ++ hs) (← s.general f t is (condProof f.ix cs hs is) e)

/-- `σ i i` is the identity. -/
def Shape.diagType (s : Shape) (f : Funs) (r : Nat) (refl : Expr → MetaM Expr) : MetaM (Option Expr) :=
  withLocalDeclD `i f.ix.type fun i => do
    let c := s.roles[r]!.cond
    let e := mkAppN f.roles[r]! #[i, i]
    let e ← if c == .all then pure e else pure (Expr.app e (← refl i))
    let some d ← identity? (← inferType e).headBeta | return none
    return some (← mkForallFVars #[i] (← mkEq e d))

/-- Laws with a name in Mathlib. `f` is the family that the law is about. -/
def named? (law : Expr) (f : Expr) : MetaM (Option Expr) := do
  for n in [``Monotone, ``Antitone, ``StrictMono, ``StrictAnti] do
    if let some e ← observing? (mkAppM n #[f]) then
      if ← withNewMCtxDepth (isDefEq e law) then return some e
  forallTelescope law fun xs b => do
    unless xs.size == 3 && b.isAppOfArity ``Ne 3 do return none
    let h ← inferType xs[2]!
    if h.isAppOfArity ``Ne 3 && h.getArg! 1 == xs[0]! && b.getArg! 1 == .app f xs[0]! && b.getArg! 2 == .app f xs[1]! then
      return ← observing? (mkAppM ``Function.Injective #[f])
    return none

def andAll (ps : Array Expr) : Expr :=
  if ps.isEmpty then mkConst ``True else ps.pop.foldr (fun p q => mkAnd p q) ps.back!

partial def andIntro (ps : List (Expr × Expr)) : Expr :=
  match ps with
  | [] => mkConst ``True.intro
  | [(_, p)] => p
  | (t, p) :: tl => mkApp4 (mkConst ``And.intro) t (andAll (tl.map (·.1)).toArray) p (andIntro tl)

partial def andElim (ps : List Expr) (h : Expr) : Array Expr :=
  match ps with
  | [] => #[]
  | [_] => #[h]
  | t :: tl => let r := andAll tl.toArray
    #[mkApp3 (mkConst ``And.left) t r h] ++ andElim tl (mkApp3 (mkConst ``And.right) t r h)

/-! ### Putting it together -/

def line (e : Expr) : MetaM String := do
  let o := (← getOptions).setBool `pp.proofs false |>.setBool `pp.sorrySource false
  let s := toString (← withOptions (fun _ => o) (ppExpr e))
  return " ".intercalate ((s.splitOn "\n").map (·.trimAscii.toString))

/-- The family that the readings `rs` describe, with the theorem that the bundle is a case of it. -/
def build (xs : Array Expr) (c : Setting) (rs : Array Read) : MetaM (Option Result) := do
  let s := c.shape
  let n := s.size
  let some ix := ixName n | return none
  let names := (ixCtors (← getEnv) ix).map (mkConst ·)
  let diagRoles := (Array.range s.roles.size).filter fun r => c.diag.contains (r, 0)
  let fixedTypes := s.fixedHyps.map (c.hyps[·]!)
  -- the general family
  let exTy (I : Expr) : MetaM Expr := if c.kind == .rel then do mkArrow I (← mkArrow I (mkSort .zero)) else mkAppM ``Preorder #[I]
  let hasRel := c.kind matches .le | .lt | .rel
  let withIndex {α} (k : Index → Array Expr → MetaM α) : MetaM α :=
    withLocalDecl `I .implicit (mkSort (.succ .zero)) fun I => do
      if hasRel then
        withLocalDecl (if c.kind == .rel then `r else `inst) (if c.kind == .rel then .default else .instImplicit) (← exTy I) fun e => k ⟨I, some e⟩ #[I, e]
      else k ⟨I, none⟩ #[I]
  let refl (ix : Index) (i : Expr) : MetaM Expr := mkAppOptM ``Preorder.le_refl #[ix.type, ix.extra, i]
  let some (diags, lawFn, implied, impliedProofs, binders, laws, impliedText, key) ← withIndex fun I IE => s.withRoles I #[] fun fs => do
      let f : Funs := ⟨I, fs⟩
      let mut ds : Array Expr := #[]
      for r in diagRoles do
        let some d ← s.diagType f r (refl I) | return none
        ds := ds.push d
      let ls ← rs.mapM fun r => s.lawType f r.law c.hyps[r.law.at_[0]!.2]! r.extra
      for l in ds ++ ls do check l
      -- laws that the others imply
      let mut implied : Array Nat := #[]
      let mut proofs : Array Expr := #[]
      let order := (Array.range ls.size).insertionSort fun a b => rs[a]!.law.arity < rs[b]!.law.arity
      if ls.size + ds.size ≥ 2 then
        for a in order do
          if implied.size + 1 == ls.size && ds.isEmpty then continue
          let others := ds ++ ((Array.range ls.size).filter fun b => b != a && !implied.contains b).map (ls[·]!)
          let p ← withLocalDeclsD (others.mapIdx fun i t => (Name.mkSimple s!"law{i}", fun _ => pure t)) fun hs => do
            let facts ← hs.flatMapM fun h => parts h
            forallTelescope ls[a]! fun ys b => do
              let own ← ys.filterMapM fun y => do let t ← inferType y; return if ← isProp t then some (t, y) else none
              let some p ← prove (facts ++ own) b | return none
              return some (← mkLambdaFVars (hs ++ ys) p)
          -- proofs are about the laws that are kept, so one implied law must not use another
          if let some p := p then
            implied := implied.push a
            proofs := proofs.push p
      let kept := (Array.range ls.size).filter (!implied.contains ·)
      -- the proof of an implied law may use laws that are dropped later
      for a in implied, i in [0:implied.size] do
        let hsT := ds ++ kept.map (ls[·]!)
        let p ← withLocalDeclsD (hsT.mapIdx fun i t => (Name.mkSimple s!"law{i}", fun _ => pure t)) fun hs => do
          let facts ← hs.flatMapM fun h => parts h
          forallTelescope ls[a]! fun ys b => do
            let own ← ys.filterMapM fun y => do let t ← inferType y; return if ← isProp t then some (t, y) else none
            let some p ← prove (facts ++ own) b | return none
            return some (← mkLambdaFVars (hs ++ ys) p)
        let some p := p | return none
        proofs := proofs.set! i p
      let all := IE ++ s.fixed ++ fs
      let close (e : Expr) : MetaM Expr := mkLambdaFVars (IE ++ fs) e
      -- text
      let mut binders := #[]
      for x in all, i in [0:all.size] do
        let d ← x.fvarId!.getDecl
        let t ← line d.type
        binders := binders.push (if d.binderInfo.isInstImplicit || ((← isClass? d.type).isSome) then s!"[{t}]" else if i == 0 then "{I : Type}" else s!"({d.userName.eraseMacroScopes} : {t})")
      let mut laws := #[]
      for l in fixedTypes do laws := laws.push (← line l)
      for d in ds do laws := laws.push (← line d)
      for a in kept do
        let e := ls[a]!
        let e' ← match s.roles.findIdx? (·.arity == 1) with
          | some _ => (Array.range s.roles.size).findSomeM? fun r => if s.roles[r]!.arity == 1 then named? e fs[r]! else pure none
          | none => pure none
        laws := laws.push (← line (e'.getD e))
      let impliedText ← implied.mapM fun a => line ls[a]!
      let body := andAll (fixedTypes ++ ds ++ kept.map (ls[·]!))
      let key := (norm (← getEnv) (← mkForallFVars all body)).hash
      return some (← ds.mapM close, ← ls.mapM close, implied, ← proofs.mapM close, binders, laws, impliedText, key)
    | return none
  -- the case with `n` members
  let I := mkConst ix
  let table ← tableOf ix c.rel
  let isT (b : Expr) : MetaM Expr := mkEq b (mkConst ``Bool.true)
  let rfl' ← mkEqRefl (mkConst ``Bool.true)
  let tab (i j : Expr) : Expr := mkApp2 table i j
  let ex : Option Expr ← if c.kind == .rel then
      withLocalDeclsD #[(`i, fun _ => pure I), (`j, fun _ => pure I)] fun is => do return some (← mkLambdaFVars is (← isT (tab is[0]! is[1]!)))
    else if hasRel then some <$> preorderOf ix c.rel
    else pure none
  let Ic : Index := ⟨I, ex⟩
  -- a condition that holds, and one that does not
  let condTrue (cd : Cond) (i j : Nat) : MetaM Expr := do
    match cd with
    | .all => return mkConst ``True.intro
    | .ne => mkDecideProof (← mkAppM ``Ne #[names[i]!, names[j]!])
    | .le | .rel => return rfl'
    | .lt => do
      let P ← isT (mkConst ``Bool.true)
      let Q ← isT (mkConst ``Bool.false)
      let q ← withLocalDeclD `h Q fun h => do mkLambdaFVars #[h] (← absurdB h (mkConst ``False))
      return mkApp4 (mkConst ``And.intro) P (mkNot Q) rfl' q
  let condFalse (cd : Cond) (i j : Nat) (h goal : Expr) : MetaM Expr := do
    match cd with
    | .all => throwError "no condition"
    | .ne => mkFalseElim goal (.app h (← mkEqRefl names[i]!))
    | .le | .rel => absurdB h goal
    | .lt => do
      let P ← isT (toExpr (c.rel.has i j))
      let Q ← isT (toExpr (c.rel.has j i))
      if c.rel.has i j then mkFalseElim goal (.app (mkApp3 (mkConst ``And.right) P (mkNot Q) h) rfl')
      else absurdB (mkApp3 (mkConst ``And.left) P (mkNot Q) h) goal
  let mut fs : Array Expr := #[]
  for r in s.roles, a in [0:s.roles.size] do
    let ty ← s.roleType ⟨Ic, fs⟩ a
    let v ← byCases ix r.arity (fun is => instantiateForall ty is) fun t => do
      let T ← instantiateForall ty (t.map (names[·]!))
      if r.arity == 2 && r.cond != .all then
        let .forallE _ d b _ := T | throwError "a condition is missing"
        withLocalDeclD `h d fun h => do
          let goal := b.instantiate1 h
          let v ← if r.cond.holds c.rel t[0]! t[1]! then
              match c.member a t with
              | some v => pure v
              | none => throwError "a member is missing"
            else condFalse r.cond t[0]! t[1]! h goal
          mkLambdaFVars #[h] v
      else match c.member a t with
        | some v => pure v
        | none =>
          -- a role with three indices has no members with a repeated index
          throwError "a member is missing"
    fs := fs.push v
  let args := #[I] ++ ex.toArray ++ fs
  let at' (e : Expr) : Expr := e.beta args
  let diagTs := diags.map at'
  let lawTs := lawFn.map at'
  let kept := (Array.range rs.size).filter (!implied.contains ·)
  -- the laws for the case
  let mut lawPs : Array (Expr × Expr) := s.fixedHyps.map fun k => (c.hyps[k]!, c.proofs[k]!)
  for r in diagRoles, T in diagTs do
    let p ← byCases ix 1 (fun is => instantiateForall T is) fun t => mkEqRefl (c.diag.getD (r, t[0]!) default)
    lawPs := lawPs.push (T, p)
  for a in kept do
    let r := rs[a]!
    let T := lawTs[a]!
    let cs := conditions s r.law c.hyps[r.law.at_[0]!.2]! r.extra
    let p ← byCases ix r.law.arity (fun is => instantiateForall T is) fun t => do
      let T ← instantiateForall T (t.map (names[·]!))
      forallBoundedTelescope T (some cs.size) fun hs goal => do
        let bad := (Array.range cs.size).find? fun k => let (a, b, cd) := cs[k]!; !cd.holds c.rel t[a]! t[b]!
        let p ← match bad with
          | some k => let (a, b, cd) := cs[k]!; condFalse cd t[a]! t[b]! hs[k]! goal
          | none => match r.proofs.find? (·.1 == t) with
            | some (_, p) => pure p
            | none => throwError "a proof is missing"
        mkLambdaFVars hs p
    lawPs := lawPs.push (T, p)
  let H := andAll c.hyps
  let G := andAll (lawPs.map (·.1))
  let mp ← mkLambdaFVars c.proofs (andIntro lawPs.toList)
  let mp ← withLocalDeclD `h H fun h => do mkLambdaFVars #[h] (mp.beta (andElim c.hyps.toList h))
  let mpr ← withLocalDeclD `h G fun h => do
    let ps := andElim (lawPs.map (·.1)).toList h
    let nf := s.fixedHyps.size
    let gen := ps.extract nf ps.size
    let lawOf (a : Nat) : Expr :=
      match kept.idxOf? a with
      | some i => ps[nf + diagRoles.size + i]!
      | none => (at' impliedProofs[(implied.idxOf? a).getD 0]!).beta gen
    let mut out : Array (Expr × Expr) := #[]
    for hy in c.hyps, k in [0:c.hyps.size] do
      if let some i := s.fixedHyps.idxOf? k then out := out.push (hy, ps[i]!); continue
      let some a := (Array.range rs.size).find? fun a => rs[a]!.law.at_.any (·.2 == k) | throwError "a law is missing"
      let some (t, _) := rs[a]!.law.at_.find? (·.2 == k) | throwError "a tuple is missing"
      let cs := conditions s rs[a]!.law c.hyps[rs[a]!.law.at_[0]!.2]! rs[a]!.extra
      let hs ← cs.mapM fun (a, b, cd) => condTrue cd t[a]! t[b]!
      out := out.push (hy, mkAppN (lawOf a) (t.map (names[·]!) ++ hs))
    mkLambdaFVars #[h] (andIntro out.toList)
  let thm ← mkForallFVars xs (mkIff H G)
  let proof ← mkLambdaFVars xs (mkApp4 (mkConst ``Iff.intro) H G mp mpr)
  let indices ← s.roles[0]!.at_.mapM fun (_, x) => return (← x.fvarId!.getUserName).eraseMacroScopes.toString
  return some { size := n, cond := c.kind, indices, binders, laws, implied := impliedText, key, hyps := c.hyps.size, thm, proof }

/-- Has the kernel accepted the theorem? -/
def kernelCheck (r : Result) : MetaM Bool := do
  let thm ← instantiateMVars r.thm
  let proof ← instantiateMVars r.proof
  let ps := (collectLevelParams (collectLevelParams {} thm) proof).params.toList
  try
    let env ← ofExceptKernelException <| (← getEnv).toKernelEnv.addDecl {} (.thmDecl { name := `Paclib.Families.case, levelParams := ps, type := thm, value := proof })
    let _ := env
    return true
  catch e => trace[debug] "{e.toMessageData}"; return false
where
  ofExceptKernelException {α} (e : Except Kernel.Exception α) : MetaM α :=
    match e with
    | .ok a => pure a
    | .error e => throwError (e.toMessageData {})

/-- Try to read a bundle with the variables `cls` as its indices. -/
def attempt (xs types hyps proofs : Array Expr) (facts : Array (Expr × Expr)) (isInst : Array Bool) (cls : Array Nat) :
    StateRefT (Std.HashMap Expr (Option Expr)) MetaM (Option Result) := do
  let some s ← shapeOf xs types hyps isInst cls | return none
  -- a map between two objects is not a family: something has to be said more than once
  unless s.laws.any (·.at_.size ≥ 2) do return none
  trace[debug] "indices {cls.map (xs[·]!)}: {s.roles.map fun r => (r.name, r.at_.map (·.1))}"
  let n := s.size
  let two := (Array.range s.roles.size).filter (s.roles[·]!.arity == 2)
  let full : Rel := Array.replicate n (Array.replicate n true)
  let ofPairs (ps : Array Tuple) (diag : Bool) : Rel :=
    Array.ofFn (n := n) fun i => Array.ofFn (n := n) fun j => ps.contains #[i.1, j.1] || (diag && i.1 == j.1)
  let complete (ps : Array Tuple) : Bool := (tuples n 2).all fun t => t[0]! == t[1]! || ps.contains t
  let base : Setting := { hyps, proofs, facts, shape := s, rel := full, kind := .all, diag := {} }
  -- the identity maps
  let mut diag : Std.HashMap (Nat × Nat) Expr := {}
  for r in two do
    let (t, x) := s.roles[r]!.at_[0]!
    for i in [0:n] do
      let some ty := base.move t #[i, i] (← inferType x) | continue
      if let some d ← identity? ty then diag := diag.insert (r, i) d
  let hasDiag := !two.isEmpty && two.all fun r => (List.range n).all fun i => diag.contains (r, i)
  -- the pairs that the homomorphisms are about
  let doms := two.map fun r => s.roles[r]!.at_.map (·.1)
  let mut pairs : Option (Array Tuple) := doms.find? (!complete ·)
  -- otherwise, the pairs for which a law with two indices can be proved
  if pairs.isNone then
    for l in s.laws do
      if l.arity == 2 && (pairsIn s l.at_[0]!.1 hyps[l.at_[0]!.2]!).isEmpty then
        let mut ps := #[]
        for t in tuples n 2 do
          if t[0]! == t[1]! then continue
          if l.at_.any (·.1 == t) then ps := ps.push t; continue
          let some g := base.move l.at_[0]!.1 t hyps[l.at_[0]!.2]! | continue
          let p ← match (← get)[g]? with
            | some p => pure p
            | none => let p ← prove facts g; modify (·.insert g p); pure p
          if p.isSome then ps := ps.push t
        unless complete ps do pairs := some ps; break
  -- the kinds of family to try, best first
  let mut tries : Array Setting := #[]
  let set (kind cd : Cond) (rel : Rel) (d : Bool) : Setting :=
    { base with kind, rel, diag := if d then diag else {}, shape := { s with roles := s.roles.map fun r => if r.arity == 2 then { r with cond := cd } else r } }
  match pairs with
  | none =>
    if two.isEmpty then tries := #[set .all .all full false]
    else
      if hasDiag then tries := tries.push (set .all .all full true)
      tries := tries.push (set .all .ne full false)
  | some ps =>
    let r := ofPairs ps true
    if doms.all fun d => complete d || (d.all ps.contains && ps.all d.contains) then
      if r.transitive then
        if two.isEmpty || hasDiag then tries := tries.push (set .le .le r true)
        if r.antisymm then tries := tries.push (set .lt .lt r false)
      tries := tries.push (set .rel .rel (ofPairs ps false) false)
  for c in tries do
    let mut rs : Array Read := #[]
    for l in s.laws do
      let mut xsTry : Array Extra := #[.none]
      if l.arity ≥ 2 then
        xsTry := xsTry.push .distinct
        if pairs.isSome then xsTry := xsTry ++ (if c.kind == .rel then #[.chain .rel] else if c.rel.antisymm then #[.chain .le, .chain .lt] else #[.chain .le])
      for x in xsTry do
        if let some r ← readLaw c l x then rs := rs.push r; break
    unless rs.size == s.laws.size do continue
    -- a relation that nothing uses
    let uses := rs.any (fun r => r.extra matches .chain _) || c.shape.roles.any fun r => r.arity == 2 && r.cond matches .le | .lt | .rel
    let c := if uses then c else { c with kind := .all }
    let r ← try build xs c rs catch e => trace[debug] "{e.toMessageData}"; pure none
    if let some r := r then
      if ← kernelCheck r then return some r
  return none

/-- The number for how much a family says: the kinds of `Cond` in order, and then the number of indices. -/
def Result.rank (r : Result) : Nat :=
  (if r.cond == .rel then 10 else 0) + (6 - r.size)

/-- The best family for a bundle, given as `∀ (variables), H₁ → … → Hₙ → True`. -/
def familyOf (closed : Expr) (vars : Nat) : MetaM (Option Result) := do
  forallBoundedTelescope closed (some vars) fun xs rest => do
    forallTelescope rest fun hs _ => do
      let types ← xs.mapM fun x => do instantiateMVars (← inferType x)
      let hyps ← hs.mapM fun h => do instantiateMVars (← inferType h)
      let isInst ← types.mapM fun t => return (← isClass? t).isSome
      let isP ← types.mapM isProp
      let cands := (candidates xs types hyps).filter fun c => c.all fun i => !isInst[i]! && !isP[i]!
      let facts ← hs.flatMapM fun h => parts h
      let mut best : Option Result := none
      let mut memo := {}
      for c in cands do
        let (r, memo') ← (attempt xs types hyps hs facts isInst c).run memo
        memo := memo'
        if let some r := r then
          if best.all (r.rank < ·.rank) then best := some r
          if r.rank < 10 then break
      return best

/-- The bundle that some hypotheses of a declaration form. `items` are positions in the list of `Bundles.itemsOf`. -/
def bundleOf (decl : Name) (items : Option (Array Nat)) : MetaM (Expr × Nat) := do
  let ci ← getConstInfo decl
  let u := Level.param `u
  let type := ci.instantiateTypeLevelParams (ci.levelParams.map fun _ => u)
  let type := type.replaceLevel fun l => match l with | .max .. | .imax .. => some l.normalize | _ => none
  forallTelescope type fun xs _ => do
    let hyps ← hypotheses xs
    let hyps := match items with
      | some is => is.filterMap (hyps[·]?)
      | none => hyps.filter (!·.2)
    let hyps := hyps.map (·.1)
    let vs ← closureOf hyps
    let decls ← hyps.mapIdxM fun i t => do
      let bi := if (← isClass? t).isSome then BinderInfo.instImplicit else .default
      return (Name.mkSimple s!"hyp{i}", bi, fun _ => pure t)
    withLocalDecls decls fun hs => do
      return (← mkForallFVars (vs ++ hs) (mkConst ``True), vs.size)

def Result.text (r : Result) : String :=
  s!"{", ".intercalate r.indices.toList} ↦ any number, {r.cond.text}\n{" ".intercalate r.binders.toList}\n" ++
    "\n".intercalate (r.laws.toList.map ("  " ++ ·)) ++
    (if r.implied.isEmpty then "" else "\nfollows:\n" ++ "\n".intercalate (r.implied.toList.map ("  " ++ ·)))

/-- Read each bundle in `inp` as a family. A line of `inp` is `{"id": 3, "decl": "RingHomInvPair.…", "items": [0, 2, 3]}`: some hypotheses of
a theorem, counted as in `Bundles.itemsOf`. A line of `out` has the family, or only the `id` when there is none. -/
def runFamilies (roots : Array Name) (inp out : System.FilePath) (jobs : Nat) : IO Unit := do
  let roots := #[`Mathlib, `Paclib.Tactic.Families] ++ roots
  let env ← importModules (roots.map fun m => { module := m }) {} (trustLevel := 1024) (loadExts := true)
  let opts : Options := ({} : Options).setBool `pp.proofs false |>.setBool `pp.sorrySource false
  let ctx : Core.Context := { fileName := "<families>", fileMap := default, maxHeartbeats := 400000 * 1000, maxRecDepth := 10000, options := opts }
  let spaces := printSpaces env
  let (_, st) ← (spaces.forM fun n => activateScoped n : CoreM Unit).toIO ctx { env }
  let env := st.env
  let ctx := { ctx with openDecls := spaces.map (.simple · []) }
  let mut todo : Array (Nat × Name × Array Nat) := #[]
  for l in ← IO.FS.lines inp do
    let j ← IO.ofExcept (Json.parse l)
    let decl := (← IO.ofExcept (j.getObjValAs? String "decl"))
    todo := todo.push (← IO.ofExcept (j.getObjValAs? Nat "id"), decl.toName, ← IO.ofExcept (j.getObjValAs? (Array Nat) "items"))
  let bundles := todo
  let next ← IO.mkRef 0
  let h ← IO.FS.Handle.mk out .write
  let tasks ← (List.range jobs).mapM fun _ => IO.asTask (prio := .dedicated) do
    repeat
      let i ← next.modifyGet fun i => (i, i + 1)
      let some (id, decl, items) := bundles[i]? | break
      let t₀ ← IO.monoMsNow
      let fields ← try
          let ctx := { ctx with initHeartbeats := ← IO.getNumHeartbeats }
          let act : MetaM (Option Result) := do
            let (e, k) ← bundleOf decl (some items)
            familyOf e k
          let ((r, _), _) ← (act.run {} {}).toIO ctx { env }
          pure <| match r with
            | none => []
            | some r => [("size", toJson r.size), ("cond", toJson r.cond.text), ("indices", toJson r.indices), ("binders", toJson r.binders),
                ("laws", toJson r.laws), ("implied", toJson r.implied), ("hyps", toJson r.hyps), ("key", toJson (toString r.key))]
        catch e => pure [("error", toJson (toString e))]
      h.putStrLn <| Json.compress <| Json.mkObj <| [("id", toJson id), ("ms", toJson ((← IO.monoMsNow) - t₀))] ++ fields
  for t in tasks do IO.ofExcept t.get

/-- `#family thm` reads the hypotheses of a theorem as a family of any size. -/
elab "#family " n:ident : command => Command.liftTermElabM do
  let n ← realizeGlobalConstNoOverloadWithInfo n
  let (e, k) ← bundleOf n none
  match ← familyOf e k with
  | some r => logInfo r.text
  | none => logInfo "no family"

end Paclib.Families
