import Paclib.Tactic.Gen
import Paclib.Tactic.Families
import Paclib.Tactic.StepText

/-!
# Theorems about several rings, for a system of rings (docs/ring-systems.md)

```
generalize_decl range_comp := LinearMap.range_comp over RingSystem
```

Mathlib states its theorems about semilinear maps for two, three or four rings, with a hypothesis `RingHomCompTriple` or `RingHomInvPair` for each way in
which the homomorphisms between them fit together. This tool writes such a theorem for a `RingSystem` with any number of rings. It works in three steps.

1. **The order.** Ring `i` is below ring `j` if the hypotheses give a homomorphism from `i` to `j`.
2. **The general theorem.** The rings `R₁ R₂ R₃` become `R i`, `R j`, `R k`, and the homomorphism `σ₁₂` becomes `S.map hij`. The hypotheses that say how
   the homomorphisms fit together go, because the laws of the system say that. A hypothesis about a composition, such as `RingHomSurjective σ₁₃`, goes if it
   follows from those about its parts. The proof is the proof of the original with the same replacements, so it does not use the original.
3. **The way back.** The rings and homomorphisms of the original are made into a system on an index type with two to six elements, and the general theorem is
   applied to it. This is the theorem `range_comp.original`. For it the rings have to be in one universe, because a family is one function.

The kernel checks both theorems. If the hypotheses of the original are too weak for a system, step 3 fails, and there is no general theorem.
-/

namespace Paclib.Gen.System

open Lean Meta Elab Families

/-- How a theorem uses its rings. -/
structure Setup where
  rings : Array Expr
  /-- for each ring, the instance that its homomorphisms are about -/
  insts : Array Expr
  /-- the homomorphisms, each with its two rings -/
  maps : Array (Nat × Nat × Expr)
  /-- the hypotheses `RingHomCompTriple` and `RingHomInvPair`, each with its rings -/
  laws : Array (Array Nat × Expr)

/-- The rings, the homomorphisms and the laws among the parameters of a theorem. -/
def readSetup (xs : Array Expr) : MetaM Setup := do
  let types ← xs.mapM fun x => do whnfR (← instantiateMVars (← inferType x))
  let mut rings : Array Expr := #[]
  let mut lawVars : Array (Array Expr × Expr) := #[]
  for x in xs, t in types do
    let k := if t.isAppOf `RingHomCompTriple then 3 else if t.isAppOf `RingHomInvPair then 2 else 0
    if k == 0 then continue
    let σs := t.getAppArgs.extract (t.getAppNumArgs - k) t.getAppNumArgs
    unless σs.all (·.isFVar) do throwError "a homomorphism is not a variable:{indentExpr t}"
    lawVars := lawVars.push (σs, x)
    for σ in σs do
      for r in (← whnfR (← inferType σ)).getAppArgs.extract 0 2 do unless rings.contains r do rings := rings.push r
  if lawVars.isEmpty then throwError "no hypothesis `RingHomCompTriple` or `RingHomInvPair`"
  -- homomorphisms that no law is about, and rings that only they reach
  let homs := (xs.zip types).filter fun (_, t) => t.isAppOfArity `RingHom 4
  for _ in homs do
    for (_, t) in homs do
      let r := t.getArg! 0
      let r' := t.getArg! 1
      if rings.contains r && !rings.contains r' then rings := rings.push r'
      if rings.contains r' && !rings.contains r then rings := rings.push r
  unless rings.all (·.isFVar) do throwError "a ring is not a variable"
  -- in the order of the theorem
  rings := xs.filter rings.contains
  let mut maps := #[]
  let mut insts : Array (Option Expr) := rings.map fun _ => none
  for (σ, t) in homs do
    let some a := rings.idxOf? (t.getArg! 0) | continue
    let some b := rings.idxOf? (t.getArg! 1) | continue
    if a == b then throwError "{σ} is a homomorphism from a ring to itself"
    if maps.any fun (a', b', _) => a == a' && b == b' then throwError "there are two homomorphisms between the same rings"
    maps := maps.push (a, b, σ)
    for (c, e) in [(a, t.getArg! 2), (b, t.getArg! 3)] do
      let is := (fvarsOf e).filter fun y => !rings.contains y
      unless is.size == 1 do throwError "the ring structure of {rings[c]!} is not one instance"
      insts := insts.set! c is[0]!
  let some insts' := insts.mapM id | throwError "a ring has no homomorphism"
  let ofMap (σ : Expr) : MetaM (Nat × Nat) := do
    let some (a, b, _) := maps.find? fun (_, _, τ) => τ == σ | throwError "{σ} is not a homomorphism of rings"
    return (a, b)
  let laws ← lawVars.mapM fun (σs, h) => do
    let (a, b) ← ofMap σs[0]!
    let (_, c) ← ofMap σs[1]!
    return (if σs.size == 3 then #[a, b, c] else #[a, b], h)
  return { rings, insts := insts', maps, laws }

/-- The pairs of rings with a homomorphism, or with a composition of homomorphisms. -/
def Setup.rel (s : Setup) : Rel := Id.run do
  let n := s.rings.size
  let mut r : Rel := Array.ofFn (n := n) fun i => Array.ofFn (n := n) fun j => i == j || s.maps.any fun (a, b, _) => a == i.1 && b == j.1
  for _ in [0:n] do
    r := Array.ofFn (n := n) fun i => Array.ofFn (n := n) fun j => r.has i j || (List.range n).any fun k => r.has i k && r.has k j
  return r

/-- A shortest way from `a` to `b` along the given pairs, as the list of the places on it. -/
def path (n : Nat) (pairs : Array (Nat × Nat)) (a b : Nat) : Option (List Nat) := Id.run do
  let mut ways : Array (List Nat) := #[[a]]
  for _ in [0:n] do
    if let some w := ways.find? (·.head? == some b) then return some w.reverse
    ways := ways.flatMap fun w => pairs.filterMap fun (c, d) => if w.head? == some c && !w.contains d then some (d :: w) else none
  return none

/-- The pairs `i ≤ j` that the general theorem asks for. The others follow from them. -/
def Setup.basis (s : Setup) : Array (Nat × Nat) := Id.run do
  let mut ps := s.maps.map fun (a, b, _) => (a, b)
  for (t, _) in s.laws do
    if h : t.size = 3 then
      if t[0] != t[2] then
        let ps' := ps.filter (· != (t[0], t[2]))
        if (path s.rings.size ps' t[0] t[2]).isSome then ps := ps'
  return ps

structure Result where
  source : Name
  name : Name
  levelParams : List Name
  type : Expr
  value : Expr
  originalLevels : List Name
  originalType : Expr
  /-- the original, from the general theorem. `none` when the rings are of different kinds: a family makes all of them the same kind -/
  original : Option Expr
  /-- the number of rings -/
  rings : Nat
  /-- the names of the classes that follow from the others in a system, with the proofs, over the variables of the general theorem -/
  derived : Array Expr
  /-- what the variables of the original that went are now, for its proof -/
  renamed : Array (String × Expr) := #[]
deriving Inhabited

/-- The names that a statement binds, with those of its parameters. -/
partial def boundNames (e : Expr) (acc : NameSet := {}) : NameSet :=
  match e with
  | .forallE n t b _ | .lam n t b _ => boundNames b (boundNames t (acc.insert n.eraseMacroScopes))
  | .letE n t v b _ => boundNames b (boundNames v (boundNames t (acc.insert n.eraseMacroScopes)))
  | .app f a => boundNames a (boundNames f acc)
  | .mdata _ b | .proj _ _ b => boundNames b acc
  | _ => acc

/-- A name that is not taken. -/
def pick (used : Array Name) (names : List String) : Name :=
  let free (s : String) := !used.contains (.mkSimple s)
  .mkSimple ((names.find? free).getD ((names.map (· ++ "'")).find? free |>.getD (names.headD "x" ++ "''")))

/-- An instance of the class `goal`, which is about the homomorphism from `a` to `c`, from the instances for `a → b → c`. -/
def viaComposition (goal : Expr) (triples : Array Expr) : MetaM (Option Expr) := do
  if let some i ← (try synthInstance? goal catch _ => pure none) then return some i
  let some lem := goal.getAppFn.constName?.map (· ++ `comp) | return none
  unless (← getEnv).contains lem do return none
  for t in triples do
    let r ← observing? do
      let f ← mkConstWithFreshMVarLevels lem
      let (ms, bis, c) ← forallMetaTelescope (← inferType f)
      unless ← isDefEq c goal do throwError "no"
      let tT ← inferType t
      for m in ms do
        if (← instantiateMVars (← inferType m)).isAppOf `RingHomCompTriple then
          unless ← isDefEq (← inferType m) tT do throwError "no"
          m.mvarId!.assign t
      for m in ms, bi in bis do
        if bi.isInstImplicit && !(← m.mvarId!.isAssigned) then m.mvarId!.assign (← synthInstance (← instantiateMVars (← inferType m)))
      let e ← instantiateMVars (mkAppN f ms)
      if e.hasExprMVar then throwError "no"
      return e
    if r.isSome then return r
  return none

/-- The rings and homomorphisms of the original as a system. `cls` is the family of instances. Returns the values of `I`, its order, `R`, the instances and `S`. -/
def Setup.toSystem (s : Setup) (ix : Name) (ofInst : Expr → Expr → MetaM Expr) : MetaM (Array Expr) := do
  let n := s.rings.size
  let r := s.rel
  let I := mkConst ix
  let P ← preorderOf ix r
  let ringTy ← inferType s.rings[0]!
  let R ← byCases ix 1 (fun _ => pure ringTy) fun t => pure s.rings[t[0]!]!
  let instTy (i : Expr) : MetaM Expr := do return (← inferType s.insts[0]!).replaceFVar s.rings[0]! (.app R i)
  let inst ← byCases ix 1 (fun is => instTy is[0]!) fun t => pure s.insts[t[0]!]!
  let semi ← withLocalDeclD `i I fun i => do mkLambdaFVars #[i] (← ofInst (.app inst i) (.app R i))
  let mk ← mkAppOptM `Paclib.RingSystem.mk #[I, P, R, semi]
  -- the homomorphisms
  let id' (a : Nat) : MetaM Expr := do mkAppOptM `RingHom.id #[s.rings[a]!, ← toNonAssoc a]
  let given := s.maps.map fun (a, b, _) => (a, b)
  let member (a b : Nat) : MetaM Expr := do
    if a == b then return ← id' a
    let some (c :: d :: w) := path n given a b | throwError "no way from {a} to {b}"
    let hom (c d : Nat) : Expr := ((s.maps.find? fun (c', d', _) => c == c' && d == d').map (·.2.2)).getD default
    let mut f := hom c d
    let mut last := d
    for e in w do
      f ← mkAppM `RingHom.comp #[hom last e, f]
      last := e
    return f
  let .forallE _ mapTy rest _ ← whnf (← inferType mk) | throwError "RingSystem has changed"
  let map ← byCases ix 2 (fun is => instantiateForall mapTy is) fun t => do
    let .forallE _ d b _ ← instantiateForall mapTy (← ctors t) | throwError "RingSystem has changed"
    withLocalDeclD `h d fun h => do
      mkLambdaFVars #[h] (← if r.has t[0]! t[1]! then member t[0]! t[1]! else absurdB h (b.instantiate1 h))
  let .forallE _ selfTy rest _ := rest.instantiate1 map | throwError "RingSystem has changed"
  let self ← byCases ix 1 (fun is => instantiateForall selfTy is) fun t => do mkEqRefl (← id' t[0]!)
  let .forallE _ compTy _ _ := rest.instantiate1 self | throwError "RingSystem has changed"
  let facts ← s.laws.flatMapM fun (_, h) => parts h
  let comp ← byCases ix 3 (fun is => instantiateForall compTy is) fun t => do
    let T ← instantiateForall compTy (← ctors t)
    forallBoundedTelescope T (some 2) fun hs goal => do
      let (a, b, c) := (t[0]!, t[1]!, t[2]!)
      let p ← if !r.has a b then absurdB hs[0]! goal
        else if !r.has b c then absurdB hs[1]! goal
        else if a == b then mkAppM `RingHom.comp_id #[← member b c]
        else if b == c then mkAppM `RingHom.id_comp #[← member a b]
        else do
          let eq ← mkEq (← mkAppM `RingHom.comp #[← member b c, ← member a b]) (← member a c)
          if let some p ← observing? do
              let p ← mkEqRefl (eq.getArg! 2)
              unless ← isDefEq (eq.getArg! 1) (eq.getArg! 2) do throwError "no"
              return p then pure p
          else match ← prove facts eq with
            | some p => pure p
            | none => throwError "the homomorphisms need not form a system:{indentExpr eq}\ndoes not follow from the hypotheses"
      mkLambdaFVars hs p
  return #[I, P, R, inst, mkAppN mk #[map, self, comp]]
where
  ctors (t : Tuple) : MetaM (Array Expr) := do
    let cs := ixCtors (← getEnv) ix
    return t.map fun i => mkConst cs[i]!
  toNonAssoc (a : Nat) : MetaM Expr := do
    let some (_, _, σ, k) := s.maps.findSome? fun (c, d, σ) => if c == a then some (c, d, σ, 2) else if d == a then some (c, d, σ, 3) else none
      | throwError "a ring has no homomorphism"
    return (← whnfR (← inferType σ)).getArg! k

/-- State `n` for a system of rings, and get `n` back. With `facts`, the theorem asks for `Fact (i ≤ j)` and `Fact (j ≤ i)` when a homomorphism has an
inverse. A theorem written as text needs them, because Lean looks for `RingHomInvPair` while it reads the statement. -/
def generalize (n newName : Name) (facts : Bool := false) : MetaM Result := do
  unless (← getEnv).contains `Paclib.RingSystem do throwError "import Paclib.Algebra.Ring.CompTypeclasses first"
  let ci ← getConstInfo n
  unless ← isProp ci.type do throwError "{n} is not a theorem"
  -- the rings go into one universe
  let ringLevels ← forallTelescope ci.type fun xs _ => do
    (← readSetup xs).rings.mapM fun r => do
      let .sort (.succ (.param p)) ← whnfR (← inferType r) | throwError "the universe of {r} is not a variable"
      return p
  let lvls := ci.levelParams.map fun p => if ringLevels.contains p then .param ringLevels[0]! else .param p
  let origLevels := ci.levelParams.filter fun p => p == ringLevels[0]! || !ringLevels.contains p
  let uI := freshName ci.levelParams
  let origType := ci.instantiateTypeLevelParams lvls
  let some value := (ci.value? (allowOpaque := true)).map (·.instantiateLevelParams ci.levelParams lvls) | throwError "{n} has no proof to start from"
  forallTelescope origType fun xs body => do
    let s ← readSetup xs
    let nr := s.rings.size
    let some ix := ixName nr | throwError "{nr} rings"
    let val := value.beta xs
    let used ← xs.mapM fun x => return (← x.fvarId!.getUserName).eraseMacroScopes
    let absorbed := s.rings ++ s.insts ++ s.maps.map (·.2.2) ++ s.laws.map (·.2)
    -- the names
    let stems ← s.rings.mapM fun r => return stem (← r.fvarId!.getUserName).eraseMacroScopes.toString
    let rest := (xs.zip used).filterMap fun (x, m) => if absorbed.contains x then none else some m
    let nI := pick rest ["I", "J", "ι"]
    let nR := pick (rest.push nI) [if stems.all (· == stems[0]!) then stems[0]! else "R", "R", "A"]
    let nS := pick (rest ++ #[nI, nR]) ["S", "T", "𝓢"]
    -- names that are bound inside the statement count too, because they would hide the indices
    let bound := boundNames origType
    let free (cs : List String) : Bool := cs.all fun c => !bound.contains (.mkSimple c)
    let sets : List (List String) := [["i", "j", "k", "l", "m", "n"], ["a", "b", "c", "d", "e", "f"], ["p", "q", "r", "s", "t", "u"]]
    let letters := ((sets.map (·.take nr)).find? free).getD ((sets.headD []).map (· ++ "'"))
    let letter (a : Nat) := letters.getD a "i"
    -- the class of the rings: one from which all of them follow
    let clsOf ← (s.insts.zip s.rings).mapM fun (i, r) => do
      let t ← instantiateMVars (← inferType i)
      let args := t.getAppArgs
      unless args.size == 1 && args[0]! == r do throwError "the class of {r} has other arguments:{indentExpr t}"
      return t
    let same := clsOf.all fun t => t.getAppFn == clsOf[0]!.getAppFn
    let fits (t : Expr) : MetaM Bool := do
      withLocalDeclD `A (← inferType s.rings[0]!) fun A => withLocalDecl `i .instImplicit (.app t.getAppFn A) fun _ => do
        (clsOf.map (·.getAppFn) |>.push (mkConst `Semiring t.getAppFn.constLevels!)).allM fun c => do
          try return (← synthInstance? (.app c A)).isSome catch _ => return false
    let some cls ← clsOf.findM? fits | throwError "the rings are of different kinds"
    let cls := cls.getAppFn
    withLocalDecl nI .implicit (mkSort (.succ (.param uI))) fun I => do
    withLocalDecl `inst .instImplicit (← mkAppM ``Preorder #[I]) fun P => do
    withLocalDecl nR .implicit (← mkArrow I (← inferType s.rings[0]!)) fun R => do
    withLocalDecl `inst .instImplicit (← withLocalDeclD `i I fun i => do mkForallFVars #[i] (.app cls (.app R i))) fun inst => do
    withLocalDecl nS .implicit (← mkAppOptM `Paclib.RingSystem #[I, P, R, none]) fun S => do
    withLocalDecls ((Array.range nr).map fun a => (.mkSimple (letter a), .implicit, fun _ => pure I)) fun is => do
    let le (a b : Nat) : MetaM Expr := mkAppM ``LE.le #[is[a]!, is[b]!]
    let basis := s.basis
    withLocalDecls (← basis.mapM fun (a, b) => do let t ← le a b; return (Name.mkSimple s!"h{letter a}{letter b}", .implicit, fun _ => pure t)) fun hs => do
    -- both directions as instances, for the pairs that are inverse to each other
    let inverse := (s.laws.filterMap fun (t, _) => if t.size == 2 then some #[(t[0]!, t[1]!), (t[1]!, t[0]!)] else none).flatten
    let inverse := inverse.foldl (fun ps p => if ps.contains p then ps else ps.push p) #[]
    let every := nr ≥ 3 && inverse.size == nr * (nr - 1)
    let factTys ← if every then
        withLocalDeclsD #[(`i, fun _ => pure I), (`j, fun _ => pure I)] fun ij => do
          return #[← mkForallFVars ij (← mkAppM `Fact #[← mkAppM ``LE.le ij])]
      else inverse.mapM fun (a, b) => do mkAppM `Fact #[← le a b]
    withLocalDecls (factTys.map fun t => (`inst, .instImplicit, fun _ => pure t)) fun fs => do
    let lt (a b : Nat) : MetaM Expr := do
      let some w := path nr basis a b | throwError "{letter a} ≤ {letter b} is missing"
      let steps := w.zip (w.drop 1)
      let hyps := steps.map fun p => hs[(basis.idxOf? p).getD 0]!
      let h :: hyps := hyps | mkAppM ``le_refl #[is[a]!]
      hyps.foldlM (fun p q => mkAppM ``LE.le.trans #[p, q]) h
    -- what the variables of the original become
    let mut old := s.rings ++ s.insts ++ s.maps.map (·.2.2) ++ s.laws.map (·.2)
    let mut new := s.rings.mapIdx fun a _ => .app R is[a]!
    for t in clsOf, a in [0:nr] do
      new := new.push (← if t.getAppFn == cls then pure (.app inst is[a]!) else synthInstance (.app t.getAppFn (.app R is[a]!)))
    for (a, b, _) in s.maps do new := new.push (← mkAppOptM `Paclib.RingSystem.map #[none, none, none, none, S, none, none, ← lt a b])
    let mut triples := #[]
    for (t, _) in s.laws do
      if t.size == 3 then
        let p ← mkAppM `Paclib.RingSystem.ringHomCompTriple #[S, ← lt t[0]! t[1]!, ← lt t[1]! t[2]!, ← lt t[0]! t[2]!]
        triples := triples.push p
        new := new.push p
      else if facts then
        let ty ← mkAppM `RingHomInvPair (← #[(t[0]!, t[1]!), (t[1]!, t[0]!)].mapM fun (a, b) => do
          mkAppOptM `Paclib.RingSystem.map #[none, none, none, none, S, none, none, ← lt a b])
        new := new.push (← synthInstance ty)
      else new := new.push (← mkAppM `Paclib.RingSystem.ringHomInvPair #[S, ← lt t[0]! t[1]!, ← lt t[1]! t[0]!])
    -- the other variables. Hypotheses about the homomorphisms alone come first, and the composed ones after the others
    let others := xs.filter (!absorbed.contains ·)
    let composed := s.maps.filterMap fun (a, b, σ) => if basis.contains (a, b) then none else some σ
    let about ← others.filterM fun x => do
      let t ← inferType x
      return (← isClass? t).isSome && (← isProp t) && (fvarsOf t).all absorbed.contains
    let isComposed (x : Expr) : MetaM Bool := do let t ← inferType x; return composed.any fun σ => t.containsFVar σ.fvarId!
    let first := (← about.filterM fun x => return !(← isComposed x)) ++ (← about.filterM isComposed)
    let others := first ++ others.filter (!first.contains ·)
    let head := #[I, P, R, inst, S] ++ is ++ hs ++ fs
    let rec go (k : Nat) (old new vars origs derived : Array Expr) : MetaM Result := do
      if h : k < others.size then
        let x := others[k]
        let d ← x.fvarId!.getDecl
        let t ← instantiateMVars (d.type.replaceFVars old new)
        if ← isComposed x <&&> pure (first.contains x) then
          if let some p ← viaComposition t triples then
            return ← go (k + 1) (old.push x) (new.push p) vars origs (derived.push p)
        -- `a✝` cannot be written
        let name ← if !d.userName.hasMacroScopes || d.binderInfo.isInstImplicit then pure d.userName else do
          let taken ← (head ++ vars ++ others.filter (· != x)).mapM (·.fvarId!.getUserName)
          let n := d.userName.eraseMacroScopes
          pure (pick taken (n.toString :: ((List.range 9).map fun i => s!"{n}{i + 1}")))
        withLocalDecl name d.binderInfo t fun y => go (k + 1) (old.push x) (new.push y) (vars.push y) (origs.push x) derived
      else
        let body' ← instantiateMVars (body.replaceFVars old new)
        let val' ← instantiateMVars (val.replaceFVars old new)
        -- the way back
        let ctors := (ixCtors (← getEnv) ix).map (mkConst ·)
        let origs ← if !same then pure #[] else do
          let sys ← s.toSystem ix fun i ring => do
            let r ← withLocalDeclD `A (← inferType ring) fun A => withLocalDecl `i .instImplicit (.app cls A) fun j => do
              mkLambdaFVars #[A, j] (← synthInstance (.app (mkConst `Semiring cls.constLevels!) A))
            return r.beta #[ring, i]
          let holds ← mkEqRefl (mkConst ``Bool.true)
          let leIx (i j : Expr) : MetaM Expr := do mkAppOptM ``LE.le #[sys[0]!, ← mkAppOptM ``Preorder.toLE #[none, sys[1]!], i, j]
          let fact (i j : Expr) : MetaM Expr := do mkAppOptM `Fact.mk #[← leIx i j, holds]
          let facts ← if every then
              pure #[← byCases ix 2 (fun is => do mkAppM `Fact #[← leIx is[0]! is[1]!]) fun t => fact ctors[t[0]!]! ctors[t[1]!]!]
            else inverse.mapM fun (a, b) => fact ctors[a]! ctors[b]!
          pure (sys ++ ctors ++ hs.map (fun _ => holds) ++ facts ++ origs)
        -- what the proof and the statement do not use goes
        let vars := head ++ vars
        let mut keep : Array Nat := #[]
        for i in (List.range vars.size).reverse do
          let f := vars[i]!.fvarId!
          if body'.containsFVar f || val'.containsFVar f || (← keep.anyM fun j => return (← instantiateMVars (← inferType vars[j]!)).containsFVar f) then
            keep := keep.push i
        let kept := keep.reverse
        let vs := kept.map (vars[·]!)
        let type ← instantiateMVars (← mkForallFVars vs body')
        let value ← instantiateMVars (← mkLambdaFVars vs val')
        let ps := (collectLevelParams (collectLevelParams {} type) value).params
        let levelParams := (uI :: origLevels).filter ps.contains
        let original ← if !same then pure none else do
          let f := mkConst newName (levelParams.map fun p => if p == uI then .zero else .param p)
          some <$> (do instantiateMVars (← mkLambdaFVars xs (mkAppN f (kept.map (origs[·]!)))))
        let derived ← derived.mapM fun p => mkLambdaFVars vs p
        let renamed ← (s.rings ++ s.maps.map (·.2.2)).mapM fun x => do
          return ((← x.fvarId!.getUserName).eraseMacroScopes.toString, ← mkLambdaFVars vs (x.replaceFVars old new))
        return { source := n, name := newName, levelParams, type, value, originalLevels := origLevels, originalType := origType
                 original, rings := nr, derived, renamed }
    go 0 old new #[] #[] #[]

/-- The kernel checks the general theorem, and the original from it. Both stay in the environment. -/
def Result.add (r : Result) : MetaM Unit := withOptions (Elab.async.set · false) do
  addDecl (.thmDecl { name := r.name, levelParams := r.levelParams, type := r.type, value := r.value })
  if let some p := r.original then
    addDecl (.thmDecl { name := r.name ++ `original, levelParams := r.originalLevels, type := r.originalType, value := p })

/-! ### The theorem as text -/

open StepText in
/-- The binders of a statement as text, and its conclusion. `names` are the variables that the text may leave out if nothing names them. -/
def signature (r : Result) (ascribe : Bool := false) : MetaM (Array String × String × Array (String × String)) :=
  forallTelescope r.type fun xs body => do
    let text (e : Expr) : MetaM String := do
      let mut t := " ".intercalate (((toString (← ppExpr e)).splitOn "\n").map (·.trimAscii.toString))
      -- `LE.le.trans hij hjk` as `hij.trans hjk`
      let ns ← xs.mapM fun x => return toString (← x.fvarId!.getUserName)
      for a in ns do
        if a.startsWith "h" then
          t := t.replace s!"LE.le.trans {a} " s!"{a}.trans "
          for b in ns do t := t.replace s!"LE.le.trans ({a}.trans {b}) " s!"({a}.trans {b}).trans "
      return t
    let nI := (← xs[0]!.fvarId!.getUserName).toString
    let mut bs : Array Binder := #[]
    for x in xs do
      let d ← x.fvarId!.getDecl
      let t ← whnfR d.type
      let ty ← if t.getForallBody.isSort && !t.getForallBody.isProp then
          forallTelescope t fun ys _ => do
            return " → ".intercalate ((← ys.mapM fun y => do text (← inferType y)).toList ++ ["Type*"])
        else if d.binderInfo.isInstImplicit && t.isForall then
          forallTelescope t fun ys b => do
            return s!"∀ {" ".intercalate (← ys.mapM fun y => return toString (← y.fvarId!.getUserName)).toList}{if ys.size > 1 then " : " ++ nI else ""}, {← text b}"
        else text d.type
      let auto := d.userName.hasMacroScopes || d.userName.eraseMacroScopes.toString.startsWith "inst"
      bs := bs.push { fvar := x.fvarId!, name := if d.binderInfo.isInstImplicit && auto then "" else d.userName.eraseMacroScopes.toString,
                      info := d.binderInfo, type := ty, isProp := false }
    -- the type of an equation, if Lean cannot find it from its sides
    let mut concl ← match ascribe, body.eq? with
      | true, some (t, a, b) => pure s!"({← text a} : {← text t}) = {← text b}"
      | _, _ => text body
    -- an instance that Lean does not find by itself
    for p in r.derived do
      let p := p.beta xs
      if (body.find? (· == p)).isSome then
        let f := p.getAppFn
        let goal ← inferType p
        let mut named := ""
        for a in p.getAppArgs, n in (← forallTelescope (← inferType f) fun ys _ => ys.mapM (·.fvarId!.getUserName)) do
          if a.isAppOf `Paclib.RingSystem.map && (goal.find? (· == a)).isNone then named := named ++ s!" ({n} := {← text a})"
        concl := s!"have : {← text goal} := .{f.constName!.getString!}{named}; {concl}"
    let all := bs.map (·.type) |>.push concl
    let shown := bs.filter fun b => !(b.info == .implicit && b.name.startsWith "h" && !all.any (names · b.name))
    let renamed ← r.renamed.mapM fun (n, e) => return (n, s!"({← text (e.beta xs)})")
    return (binderTexts shown, concl, renamed)

/-- The namespaces that are open where the theorem is, and the text of its proof after `:=`. -/
def sourceProof (n : Name) : MetaM (Array String × Option String) := do
  let env ← getEnv
  let mut opens : Array String := #[]
  let mut ns := n.getPrefix
  while !ns.isAnonymous do
    opens := opens.push ns.toString
    ns := ns.getPrefix
  let some m := env.getModuleIdxFor? n | return (opens, none)
  let some file ← (← getSrcSearchPath).findModuleWithExt "lean" env.header.moduleNames[m.toNat]! | return (opens, none)
  let some rs ← findDeclarationRanges? n | return (opens, none)
  let lines := ((← IO.FS.readFile file).splitOn "\n").toArray
  for l in lines.extract 0 rs.range.pos.line do
    if l.startsWith "open " && !l.endsWith " in" then
      for w in (l.splitOn " ").drop 1 do
        if w != "scoped" && !w.isEmpty && !opens.contains w && env.isNamespace w.toName then opens := opens.push w
  let decl := "\n".intercalate (lines.extract (rs.range.pos.line - 1) rs.range.endPos.line).toList
  -- the parser needs the notation, but not the variables
  let ctx := opens.toList.map fun o => OpenDecl.simple o.toName []
  let ictx := Parser.mkInputContext decl "<source>"
  let (stx, _, msgs) := Parser.parseCommand ictx { env, options := ← getOptions, openDecls := ctx } {} {}
  if msgs.hasErrors then return (opens, none)
  let some v := stx.find? (·.isOfKind ``Parser.Command.declValSimple) | return (opens, none)
  let some a := v[1].getPos? | return (opens, none)
  let some b := v[1].getTailPos? | return (opens, none)
  return (opens, some (String.Pos.Raw.extract decl a b))

/-- A theorem as text that Lean accepts. -/
structure Text where
  text : String
  /-- the proof is that of the original, and does not only call the original -/
  ownProof : Bool

/-- Does the theorem `n` follow from the general one, with the same variables? -/
def sameAs (general n : Name) : MetaM Bool := do
  forallTelescope (← getConstInfo n).type fun ys body => do
    let f ← mkConstWithFreshMVarLevels general
    let (ms, bis, c) ← forallMetaTelescope (← inferType f)
    -- the variables with the same names, as far as they fit
    let names ← forallTelescope (← inferType f) fun zs _ => zs.mapM (·.fvarId!.getUserName)
    for m in ms, bi in bis, z in names do
      if !bi.isInstImplicit && !z.hasMacroScopes then
        if let some y ← ys.findM? fun y => return (← y.fvarId!.getUserName) == z then discard <| isDefEq m y
    unless ← isDefEq c body do return false
    for m in ms, bi in bis do
      if ← m.mvarId!.isAssigned then continue
      let t ← instantiateMVars (← inferType m)
      if bi.isInstImplicit then
        let some i ← synthInstance? t | return false
        unless ← isDefEq m i do return false
      else if ← isProp t then
        let some i ← synthInstance? (← mkAppM `Fact #[t]) | return false
        m.mvarId!.assign (← mkAppOptM `Fact.out #[none, some i])
      else return false
    return true

open Command in
/-- Does Lean accept the text, and does it say what the general theorem says? If not, why. The environment is left as it was. -/
def refusal (text : String) (n general : Name) : CommandElabM (Option String) := do
  let st ← get
  try
    modify fun s => { s with messages := {} }
    let scope := st.scopes.head!
    let (stx, _, msgs) := Parser.parseCommand (Parser.mkInputContext text "<general>")
      { env := st.env, options := scope.opts, currNamespace := scope.currNamespace, openDecls := scope.openDecls } {} {}
    if msgs.hasErrors then return some "it does not parse"
    withScope (fun s => { s with opts := Elab.async.set s.opts false }) (elabCommand stx)
    for m in (← get).messages.toList do
      if m.severity == .error then return some (← m.data.toString)
    return if ← liftTermElabM (sameAs general n) then none else some "it says something else"
  catch e => return some (← e.toMessageData.toString)
  finally set st

open Command StepText in
/-- Write the general theorem as text. It is in the environment as `general`. Tries a few ways to print the statement, and the proof of the original before a call of it. -/
def write (n general : Name) (short : String) : CommandElabM (Except (Array String) Text) := do
  let (opens, src) ← liftTermElabM (sourceProof n)
  let r ← liftTermElabM (System.generalize n `written (facts := true))
  let on (n : Name) (o : Options) : Options := o.setBool n true
  let off (n : Name) (o : Options) : Options := o.setBool n false
  -- ways to print the statement, the shortest first, each with or without the type of the equation
  let dots := off `pp.fieldNotation.generalized
  let short' : List (Options → Options) := [id, off `pp.coercions, on `pp.coercions.types, dots, dots ∘ off `pp.coercions, dots ∘ on `pp.coercions.types]
  let opts := short'.map (·, false) ++ (short'.map fun o => (on `pp.numericTypes ∘ o, true)) ++
    [(off `pp.universes ∘ on `pp.analyze, false), (off `pp.universes ∘ on `pp.analyze, true)]
  let call ← liftTermElabM do
    forallTelescope (← getConstInfo n).type fun xs _ => do
      let args ← xs.filterM fun x => return (← x.fvarId!.getDecl).binderInfo.isExplicit
      return " ".intercalate (n.toString :: (← args.mapM fun x => return toString (← x.fvarId!.getUserName).eraseMacroScopes).toList)
  let line (os : List String) : String := if os.isEmpty then "" else s!"open {" ".intercalate os} in\n"
  let openLine := line opens.toList
  -- a name that nothing has, because the theorem itself may be there already
  let trial := "theGeneralForm"
  let full := (← getCurrNamespace) ++ trial.toName
  let mut why := #[]
  let mut tried : Array String := #[]
  for (o, ascribe) in opts do
    let (bs, concl, renamed) ← liftTermElabM <| withOptions (fun o' => (o o').setBool `pp.proofs true |>.setBool `pp.funBinderTypes true) (signature r ascribe)
    let theorem' (proof : String) (openLine : String) (name : String := trial) : String :=
      let ls := header s!"theorem {name}" bs concl " :=" 0
      let one := ls.pop.push s!"{ls.back!} {proof}"
      openLine ++ "\n".intercalate (if proof.contains '\n' then (if proof.startsWith "by" then one else ls.push ("  " ++ proof)) else if one.back!.length ≤ width then one else ls.push s!"  {proof}").toList
    let own := match src with | some p => [substAll p renamed.toList.reverse] | none => []
    for l in (if openLine.isEmpty then [""] else ["", openLine]) do
      let t := theorem' "sorry" l
      if tried.contains t then continue
      tried := tried.push t
      if let some e ← refusal t full general then why := why.push s!"{t}\n{e}"; continue
      -- the statement is right
      for (p, isOwn) in own.map (·, true) ++ [(call, false)] do
        for l in (if openLine.isEmpty then [""] else ["", openLine]) do
          let t := theorem' p l
          match ← refusal t full general with
          | none =>
            -- only the namespaces that it needs
            let mut os := if l.isEmpty then [] else opens.toList
            for o in os do
              let os' := os.erase o
              if (← refusal (theorem' p (line os')) full general).isNone then os := os'
            return .ok { text := theorem' p (line os) short, ownProof := isOwn }
          | some e => why := why.push s!"{t}\n{e}"
      return .error why
  return .error why

/-! ### The commands -/

open Command in
/-- `#generalize d over RingSystem` and `generalize_decl d' := d over RingSystem`. -/
def run (d : Ident) (new? : Option Ident) : CommandElabM Unit := do
  let n ← liftTermElabM (realizeGlobalConstNoOverloadWithInfo d)
  let name ← match new? with
    | some i => pure ((← getCurrNamespace) ++ i.getId)
    | none => pure (n.appendAfter "_gen")
  let env ← getEnv
  liftTermElabM do (← System.generalize n name).add
  match new? with
  | none =>
    let m ← match ← write n name n.getString! with
      | .ok t => pure m!"{t.text}"
      | .error why => trace[paclib.gen] m!"{"\n\n".intercalate why.toList}"; liftTermElabM (addMessageContextFull m!"{.signature name}")
    let back := (← getEnv).contains (name ++ `original)
    logInfo m!"{m}\n\n{n} is {if back then "a case of it" else "more general in one way: its rings need not all be of the same kind"}."
    setEnv env
  | some i => liftTermElabM do
    addDeclarationRangesFromSyntax name (← getRef) i
    Term.addTermInfo' i (← mkConstWithLevelParams name) (isBinder := true)

/-- Is the target the structure `RingSystem`? -/
def isSystem (t : TSyntax ``genTarget) : Bool :=
  t.raw[0].isIdent && t.raw[0].getId.components.getLast? == some `RingSystem

elab_rules : command
  | `(#generalize $d:ident over $t:genTarget) => if isSystem t then run d none else throwUnsupportedSyntax
  | `(generalize_decl $i:ident := $d:ident over $t:genTarget) => if isSystem t then run d (some i) else throwUnsupportedSyntax

end Paclib.Gen.System
