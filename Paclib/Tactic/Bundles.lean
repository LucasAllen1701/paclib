import Paclib.Tactic.AU.Stmts

/-!
# `paclib bundles`: the hypotheses of every statement, ready to be compared (docs/bundles.md)

A *bundle* is a set of variables and hypotheses that several statements share. This command reads a build and
writes, for every theorem and for every step `have s : T := p` of its proof, which hypotheses it has and
which variables each one is about. `scripts/bundles/run.py` then counts the sets that come up most. Nothing here
writes a `structure`.

**Hypotheses.** Each hypothesis gets a *label*: the hypothesis closed over the variables in it, and over the variables
in their types, in the order in which they first occur. Two hypotheses have the same label when they are the same up to
renaming variables. Before that

* instances and universes are erased, so `0 < a` in a field and `0 < a` in an ordered ring agree;
* `a > b` is read as `b < a`, `¬ a = b` as `a ≠ b`, and a hypothesis `P ∧ Q` as the two hypotheses `P` and `Q`;
* the two sides of a symmetric relation such as `a ≠ b` may be swapped.

No constant becomes a variable: `0 < a` and `1 < a` are different.

**Classes.** An instance argument `[C α]` is listed as a class. One that says something about a term, such as
`[IsProbabilityMeasure μ]` or `[Fact p.Prime]`, is a hypothesis.

**Steps** are read from the proof term, where a `have` is still visible, so nothing has to be elaborated again. A step has
the hypotheses that its statement and its proof use. An earlier step that it uses is not a hypothesis, but what that
step needed is (SPEC §6.3).

**Names that exist.** The fields of each structure, and the parts of each definition that is a conjunction, are written in the
same form, so that a bundle that already has a name can be recognized.
-/

namespace Paclib.Bundles

open Lean Meta

/-- What a variable stands for. Only a `term` ties two hypotheses together. -/
inductive Kind | term | type | inst | proof
deriving BEq, Inhabited

def Kind.letter : Kind → String
  | .term => "x" | .type => "t" | .inst => "i" | .proof => "p"

/-- One representative of a label, kept for printing: the hypothesis closed over everything it needs, and for each slot
of the label the position of its variable among those binders. -/
structure Sample where
  closed : Expr
  /-- how many binders were added in front -/
  binders : Nat
  slots : Array Nat
  kinds : Array Kind
  /-- a class assumption, and not a hypothesis -/
  isClass : Bool
  /-- a hypothesis that is an instance of a class, such as `IsProbabilityMeasure μ` -/
  isInst : Bool
deriving Inhabited

structure Label where
  sample : Sample
  /-- the number of declarations it occurs in, and the last one seen -/
  count : Nat := 0
  last : Name := .anonymous
deriving Inhabited

/-- A hypothesis of a statement: its label and variables, and the variables with the two sides swapped if the label is
then the same. -/
structure Item where
  label : Expr
  vars : Array Nat
  swapped : Option (Array Nat) := none
deriving Inhabited

structure Row where
  decl : Name
  module : Name
  /-- `theorem`, `step`, `structure` or `def` -/
  kind : String
  /-- the name of the step -/
  step : String := ""
  names : Array String
  items : Array Item
  /-- the fields of a structure that are data, as positions in `names` -/
  data : Array Nat := #[]
deriving Inhabited

structure State where
  labels : Std.HashMap Expr Label := {}
  rows : Array Row := #[]
  theorems : Nat := 0
  steps : Nat := 0
  failed : Nat := 0

abbrev BM := StateRefT State MetaM

/-! ### Labels -/

/-- Which arguments of a constant are instances. -/
def instArgs (env : Environment) (n : Name) : Array Bool := Id.run do
  let some ci := env.find? n | return #[]
  let mut ty := ci.type
  let mut out := #[]
  repeat
    match ty with
    | .forallE _ _ b bi => out := out.push bi.isInstImplicit; ty := b
    | .mdata _ b => ty := b
    | _ => break
  return out

/-- A hypothesis without what does not count: instances, universes, and the ways to write `<`, `≤` and `≠`. -/
partial def norm (env : Environment) (e : Expr) : Expr :=
  match e with
  | .mdata _ b => norm env b
  | .sort u => if u.isZero then .sort 0 else .sort 1
  | .const n _ => .const n []
  | .lam n t b _ => (Expr.lam n (norm env t) (norm env b) .default).eta
  | .forallE n t b _ => .forallE n (norm env t) (norm env b) .default
  | .letE _ _ v b _ => norm env (b.instantiate1 v)
  | .proj s i b => .proj s i (norm env b)
  | .app .. =>
    let e := e.headBeta
    if !e.isApp then norm env e else
    let f := e.getAppFn
    let args := e.getAppArgs
    match f with
    | .const n _ =>
      let is := instArgs env n
      let args := args.mapIdx fun i a => if is.getD i false then mkConst `_inst else norm env a
      if n == ``GT.gt && args.size == 4 then mkAppN (mkConst ``LT.lt) #[args[0]!, args[1]!, args[3]!, args[2]!]
      else if n == ``GE.ge && args.size == 4 then mkAppN (mkConst ``LE.le) #[args[0]!, args[1]!, args[3]!, args[2]!]
      else if n == ``Not && args.size == 1 && args[0]!.isAppOfArity ``Eq 3 then mkAppN (mkConst ``Ne) args[0]!.getAppArgs
      else mkAppN (mkConst n) args
    | _ => mkAppN (norm env f) (args.map (norm env))
  | e => e

/-- Relations whose two sides, the last two arguments, may be swapped. -/
def symmetric : List Name :=
  [``Eq, ``Ne, ``Iff, `Disjoint, `Codisjoint, `IsCompl, `Commute, `IsCoprime, `Nat.Coprime, `IsRelPrime,
   `AddCommute, `IsConj, `Associated, `Equiv.Perm.Disjoint]

def swap? (e : Expr) : Option Expr := do
  let .const n _ := e.getAppFn | none
  let k := e.getAppNumArgs
  guard (symmetric.contains n && k ≥ 2)
  let args := e.getAppArgs
  return mkAppN e.getAppFn ((args.set! (k - 1) args[k - 2]!).set! (k - 2) args[k - 1]!)

/-- What is known about the variables of the statement at hand. -/
structure Var where
  fvar : FVarId
  name : String
  kind : Kind
  /-- its type, normalized -/
  type : Expr
deriving Inhabited

abbrev Vars := Std.HashMap FVarId (Nat × Var)

/-- The variables of `e` and of their types, each after those its type mentions, in order of first occurrence. -/
partial def ordered (vs : Vars) (e : Expr) (acc : Array FVarId := #[]) : Array FVarId := Id.run do
  let mut acc := acc
  for x in (collectFVars {} e).fvarIds do
    unless acc.contains x do
      if let some (_, v) := vs[x]? then acc := ordered vs v.type acc
      unless acc.contains x do acc := acc.push x
  return acc

/-- The label of a normalized hypothesis, and the variables that fill its slots. -/
def labelOf (vs : Vars) (e : Expr) : Expr × Array FVarId := Id.run do
  let xs := ordered vs e
  -- the mark keeps `P x`, with a variable `x`, apart from `∀ x, P x`
  let mut r := mkApp (mkConst `_hyp) e
  for x in xs.reverse do
    let ty := (vs[x]?.map (·.2.type)).getD (.sort 0)
    r := .forallE `x ty (r.abstract #[.fvar x]) .default
  return (r, xs)

/-- The variables that `es` needs, with those in the types of others, in the order of the context. -/
def closureOf (es : Array Expr) : MetaM (Array Expr) := do
  let lctx ← getLCtx
  let mut seen : FVarIdSet := {}
  let mut todo := es
  while !todo.isEmpty do
    let e := todo.back!
    todo := todo.pop
    for x in (collectFVars {} e).fvarIds do
      unless seen.contains x do
        seen := seen.insert x
        if let some d := lctx.find? x then todo := todo.push d.type
  let ds := seen.toList.filterMap (lctx.find? ·)
  return (ds.toArray.qsort fun a b => a.index < b.index).map (·.toExpr)

/-- The parts of a conjunction. -/
partial def conjuncts (e : Expr) : Array Expr :=
  match e.consumeMData.and? with
  | some (p, q) => conjuncts p ++ conjuncts q
  | none => #[e]

/-- The hypotheses among the binders `xs`, in order, with the parts of a conjunction one by one. The mark says that it is a class
assumption, and not a hypothesis. -/
def hypotheses (xs : Array Expr) : MetaM (Array (Expr × Bool)) := do
  let env ← getEnv
  let mut terms : FVarIdSet := {}
  let mut hyps : Array (Expr × Bool) := #[]
  for x in xs do
    let d ← x.fvarId!.getDecl
    let ty ← instantiateMVars d.type
    let isInst := (← isClass? ty).isSome
    let isP ← isProp ty
    unless isInst || isP || ty.getForallBody.isSort do terms := terms.insert x.fvarId!
    if d.binderInfo.isInstImplicit && isInst then
      -- a class that says something about a term is a hypothesis
      let aboutTerm := isP && (collectFVars {} (norm env ty)).fvarIds.any terms.contains
      hyps := hyps.push (ty, !aboutTerm)
    else if isP then
      for c in conjuncts ty do hyps := hyps.push (c, false)
  return hyps

/-- The items of a statement with the binders `xs`, and the names of the variables. For a structure or a definition, `parts`
are its parts, and only these count: what it assumes of its parameters is not something that it states. -/
def itemsOf (decl : Name) (xs : Array Expr) (parts : Option (Array Expr)) : BM (Array String × Array Item) := do
  let env ← getEnv
  let mut vs : Vars := {}
  for x in xs do
    let d ← x.fvarId!.getDecl
    let ty ← instantiateMVars d.type
    let nty := norm env ty
    let isInst := (← isClass? ty).isSome
    let isP ← isProp ty
    let kind : Kind := if isInst then .inst else if isP then .proof else
      if ty.getForallBody.isSort then .type else .term
    vs := vs.insert x.fvarId! (vs.size, { fvar := x.fvarId!, name := d.userName.eraseMacroScopes.toString, kind, type := nty })
  let hyps ← match parts with
    | some ps => pure (ps.map (·, false))
    | none => hypotheses xs
  let mut items : Array Item := #[]
  for (ty, isCls) in hyps do
    let e := norm env ty
    let (l, ys) := labelOf vs e
    let idx (ys : Array FVarId) : Array Nat := ys.map fun y => (vs[y]?.map (·.1)).getD 0
    let mut item : Item := { label := l, vars := idx ys }
    let mut slots := ys
    if let some e' := swap? e then
      let (l', ys') := labelOf vs e'
      if l' == l then
        if ys' != ys then item := { item with swapped := some (idx ys') }
      else if Expr.quickLt l' l then
        item := { label := l', vars := idx ys' }
        slots := ys'
    items := items.push item
    let known := (← get).labels[item.label]?
    match known with
    | some k =>
      if k.last != decl then
        modify fun s => { s with labels := s.labels.modify item.label fun k => { k with count := k.count + 1, last := decl } }
    | none =>
      let cs ← closureOf #[ty]
      let closed ← mkForallFVars cs ty
      let sample : Sample := {
        closed, binders := cs.size, isClass := isCls, isInst := (← isClass? ty).isSome
        slots := slots.map fun y => (cs.findIdx? (·.fvarId! == y)).getD 0
        kinds := slots.map fun y => (vs[y]?.map (·.2.kind)).getD .term }
      modify fun s => { s with labels := s.labels.insert item.label { sample, count := 1, last := decl } }
  let names := (vs.toArray.qsort fun a b => a.2.1 < b.2.1).map (·.2.2.name)
  return (names, items)

def addRow (decl module : Name) (kind step : String) (xs : Array Expr) (parts : Option (Array Expr) := none)
    (data : Array Nat := #[]) : BM Unit := do
  let (names, items) ← itemsOf decl xs parts
  if items.size ≥ 2 then
    modify fun s => { s with rows := s.rows.push { decl, module, kind, step, names, items, data } }

/-! ### Steps -/

structure Walk where
  /-- the steps in scope, with the variables and hypotheses they need -/
  steps : FVarIdMap (Array FVarId) := {}

/-- A name that a person gave, or `this`. -/
def written (n : Name) : Bool := !n.hasMacroScopes && !n.isInternal && !n.isAnonymous && !(n.toString.contains '✝')

/-- Is there a `have` or `let` in `e`? The answers are remembered. -/
partial def hasLet (e : Expr) : StateM (Std.HashMap Expr Bool) Bool := do
  match e with
  | .letE .. => return true
  | .app .. | .lam .. | .forallE .. | .mdata .. | .proj .. =>
    if let some b := (← get)[e]? then return b
    let b ← match e with
      | .app f a => hasLet f <||> hasLet a
      | .lam _ t b _ | .forallE _ t b _ => hasLet t <||> hasLet b
      | .mdata _ b | .proj _ _ b => hasLet b
      | _ => pure false
    modify (·.insert e b)
    return b
  | _ => return false

/-- Everything `es` needs, where a step stands for what it needed itself. -/
def needs (w : Walk) (es : Array Expr) : MetaM (Array Expr) := do
  let mut out : Array Expr := #[]
  for x in ← closureOf es do
    match w.steps.get? x.fvarId! with
    | some ys => for y in ys do unless out.contains (.fvar y) do out := out.push (.fvar y)
    | none => unless out.contains x do out := out.push x
  -- what a step needed can come after a variable that was found directly
  let ds ← out.mapM (·.fvarId!.getDecl)
  return (ds.qsort fun a b => a.index < b.index).map (·.toExpr)

/-- Visit a proof term and add a row for each step in it. -/
partial def walk (decl module : Name) (w : Walk) (e : Expr) :
    StateRefT (Std.HashMap Expr Bool × Std.HashSet Expr) BM Unit := do
  let (b, memo) := (hasLet e).run (← get).1
  modify fun s => (memo, s.2)
  unless b do return
  if (← get).2.contains e then return
  modify fun s => (s.1, s.2.insert e)
  match e with
  | .mdata _ b | .proj _ _ b => walk decl module w b
  | .app .. =>
    walk decl module w e.getAppFn
    for a in e.getAppArgs do walk decl module w a
  | .lam n t b bi => withLocalDecl n bi t fun x => walk decl module w (b.instantiate1 x)
  | .letE n t v b _ =>
    walk decl module w v
    if ← isProp t then
      let ys ← needs w #[t, v]
      if written n then
        modifyThe State fun s => { s with steps := s.steps + 1 }
        forallTelescope t fun xs _ => addRow decl module "step" n.toString (ys ++ xs)
      withLocalDeclD n t fun x =>
        walk decl module { w with steps := w.steps.insert x.fvarId! (ys.map (·.fvarId!)) } (b.instantiate1 x)
    else
      withLocalDeclD n t fun x => walk decl module w (b.instantiate1 x)
  | _ => return

/-! ### Structures and definitions -/

/-- The fields of a structure as hypotheses about its parameters and its data. A parent that is a proposition counts as
one hypothesis, and a parent with data as its own fields. -/
def structureRow (n module : Name) (ci : ConstantInfo) : BM Unit := do
  let env ← getEnv
  let fields := getStructureFieldsFlattened env n
  -- the fields that come with a parent that is a proposition
  let mut cov : NameSet := {}
  for p in ← getAllParentStructures n do
    if (← getConstInfo p).type.getForallBody.isProp then
      for f in getStructureFieldsFlattened env p do cov := cov.insert f
  let covered := cov
  forallTelescope ci.type fun ps _ => do
    let s := mkAppN (mkConst n (ci.levelParams.map .param)) ps
    withLocalDeclD `self s fun self => do
      let rec go (fs : List Name) (xs vals : Array Expr) (props : Array Expr) : BM Unit := do
        match fs with
        | [] => addRow n module "structure" "" (ps ++ xs) props ((List.range xs.size).toArray.map (· + ps.size))
        | f :: fs =>
          if covered.contains f then return ← go fs xs vals props
          let some val ← try some <$> mkProjection self f catch _ => pure none | go fs xs vals props
          let ty ← instantiateMVars (← inferType val)
          let ty := ty.replace fun e => (vals.idxOf? e).map (xs[·]!)
          let isP ← isProp ty
          -- a parent with data is taken apart
          if !isP && ty.getAppFn.constName?.any (isStructure env ·) && f.getString!.startsWith "to" &&
              fs.any (fun g => ((ty.getAppFn.constName?.map (getStructureFieldsFlattened env ·)).getD #[]).contains g) then
            go fs xs vals props
          else if ty.containsFVar self.fvarId! then go fs xs vals props
          else if isP then go fs xs vals (props ++ conjuncts ty)
          else withLocalDeclD f ty fun x => go fs (xs.push x) (vals.push val) props
      go fields.toList #[] #[] #[]

/-- A definition that is a conjunction, or the set of the `x` that satisfy one. -/
def defRow (n module : Name) (v : DefinitionVal) : BM Unit :=
  lambdaTelescope v.value fun xs b => do
    let add (xs : Array Expr) (b : Expr) : BM Unit := do
      let ps := conjuncts b
      if ps.size ≥ 2 then addRow n module "def" "" xs ps
    if b.isAppOfArity `setOf 2 then lambdaTelescope b.appArg! fun ys b => add (xs ++ ys) b
    else add xs b

/-! ### The command -/

/-- One declaration. -/
def visit (steps : Bool) (n module : Name) (ci : ConstantInfo) : BM Unit := do
  match ci with
  | .thmInfo v =>
    modify fun s => { s with theorems := s.theorems + 1 }
    forallTelescope v.type fun xs _ => addRow n module "theorem" "" xs
    if steps then (walk n module {} v.value).run' ({}, {})
  | .defnInfo v => defRow n module v
  | .inductInfo _ => if isStructure (← getEnv) n then structureRow n module ci
  | _ => return

/-- A declaration that a person wrote. -/
def isWritten (env : Environment) (n : Name) (ci : ConstantInfo) : Bool :=
  let u := (privateToUserName? n).getD n
  !u.isInternalDetail && !u.hasMacroScopes && !env.isProjectionFn n && (declRangeExt.find? env n).isSome &&
  match ci with
  | .thmInfo _ => !AU.auxTheorem env n
  | .defnInfo v => (v.type.getForallBody.isProp || v.type.getForallBody.isAppOf `Set) && !isAuxRecursor env n && !isNoConfusion env n && !isMatcherCore env n
  | .inductInfo _ => isStructure env n
  | _ => false

/-- A label as text, with `‹i›` for the variable in slot `i`, and the type of each slot. -/
def printLabel (s : Sample) : MetaM (String × Array String) := do
  let rec rename (e : Expr) (i : Nat) : Expr :=
    match e with
    | .forallE n t b bi =>
      .forallE (match s.slots.idxOf? i with | some k => Name.mkSimple s!"xq{k}qx" | none => n) t (rename b (i + 1)) bi
    | e => e
  let line (t : String) : String := " ".intercalate ((t.splitOn "\n").map (·.trimAscii.toString))
  forallBoundedTelescope (rename s.closed 0) (some s.binders) fun xs body => do
    let text := line (toString (← ppExpr body))
    let types ← s.slots.mapM fun i => do return line (toString (← ppExpr (← inferType xs[i]!)))
    return (text, types)

/-- The namespaces that are open when a hypothesis is printed, for short names and for their notations. -/
def printSpaces (env : Environment) : List Name :=
  [`CategoryTheory, `CategoryTheory.Limits, `MeasureTheory, `ENNReal, `NNReal, `Topology, `BigOperators].filter env.isNamespace

/-- Write the hypotheses of the theorems in the modules with the given prefixes, and with `steps` those of their proof steps,
one JSON object per line: first the labels, then the statements. `skip` holds declarations
to leave out, such as those that `to_additive` made. -/
def runBundles (roots prefixes : Array Name) (out : System.FilePath) (steps : Bool) (skip : Std.HashSet Name) (jobs : Nat) :
    IO Unit := do
  let env ← importModules (roots.map fun m => { module := m }) {} (trustLevel := 1024) (loadExts := true)
  let mods := env.allImportedModuleNames
  let opts : Options := ({} : Options).setBool `pp.proofs false |>.setBool `pp.sorrySource false
  let ctx : Core.Context := { fileName := "<bundles>", fileMap := default, maxHeartbeats := 0, maxRecDepth := 100000, options := opts }
  let spaces := printSpaces env
  let (_, st) ← (spaces.forM fun n => activateScoped n : CoreM Unit).toIO ctx { env }
  let printEnv := st.env
  let printCtx := { ctx with openDecls := spaces.map (.simple · []) }
  let noMath : List Name := [`Lean, `Lake, `Aesop, `Qq, `Plausible, `ProofWidgets, `ImportGraph, `Cli, `LeanSearchClient]
  let mut ds : Array (Name × Name × ConstantInfo) := #[]
  for (n, ci) in env.constants.map₁.toList do
    let some i := env.getModuleIdxFor? n | continue
    let m := mods[i.toNat]!
    -- theorems from the modules asked for, names from everywhere
    if (ci matches .thmInfo _) && !prefixes.any (·.isPrefixOf m) then continue
    if !(ci matches .thmInfo _) && ([`Init, `Std, `Batteries].contains m.getRoot || isPrivateName n) then continue
    if noMath.contains m.getRoot || skip.contains n || !isWritten env n ci then continue
    ds := ds.push (n, m, ci)
  ds := ds.qsort fun a b => a.1.toString < b.1.toString
  let next ← IO.mkRef 0
  let tasks ← (List.range jobs).mapM fun _ => IO.asTask (prio := .dedicated) do
    let mut st : State := {}
    repeat
      let i ← next.modifyGet fun i => (i, i + 1)
      let some (n, m, ci) := ds[i]? | break
      try
        let ((_, st'), _) ← (((visit steps n m ci).run st).run' {} {}).toIO ctx { env }
        st := st'
      catch _ => st := { st with failed := st.failed + 1 }
    return st
  let sts := (← tasks.mapM fun t => IO.ofExcept t.get).toArray
  -- one table of labels
  let mut labels : Std.HashMap Expr (Sample × Nat) := {}
  for st in sts do
    for (l, k) in st.labels.toArray do
      labels := labels.alter l fun
        | some (s, c) => some (s, c + k.count)
        | none => some (k.sample, k.count)
  let table := labels.toArray
  let mut ids : Std.HashMap Expr Nat := {}
  for (l, _) in table do ids := ids.insert l ids.size
  let next ← IO.mkRef 0
  let printers ← (List.range jobs).mapM fun _ => IO.asTask (prio := .dedicated) do
    let mut res : Array String := #[]
    repeat
      let i ← next.modifyGet fun i => (i, i + 1)
      let some (l, s, c) := table[i]? | break
      let (text, types) ← try
          let (r, _) ← ((printLabel s).run' {} {}).toIO printCtx { env := printEnv }
          pure r
        catch _ => pure ("?", s.slots.map fun _ => "?")
      res := res.push <| Json.compress <| Json.mkObj [("label", toJson i), ("key", toJson (AU.stmtKey l)), ("text", toJson text),
        ("types", toJson types), ("kinds", toJson ("".intercalate (s.kinds.map (·.letter)).toList)),
        ("class", toJson s.isClass), ("inst", toJson s.isInst), ("count", toJson c)]
    return res
  let h ← IO.FS.Handle.mk out .write
  for t in printers do for l in ← IO.ofExcept t.get do h.putStrLn l
  let mut rows := 0
  for st in sts do
    for r in st.rows do
      let items := r.items.filterMap fun it => (ids[it.label]?).map fun k =>
        toJson (#[toJson k, toJson it.vars] ++ (it.swapped.map (toJson ·)).toArray)
      if items.size < 2 then continue
      rows := rows + 1
      h.putStrLn <| Json.compress <| Json.mkObj [("decl", toJson r.decl.toString), ("module", toJson r.module.toString),
        ("kind", toJson r.kind), ("step", toJson r.step), ("names", toJson r.names), ("items", toJson items), ("data", toJson r.data)]
  let sum (f : State → Nat) : Nat := sts.foldl (fun n s => n + f s) 0
  h.putStrLn <| Json.compress <| Json.mkObj [("theorems", toJson (sum (·.theorems))), ("steps", toJson (sum (·.steps))),
    ("failed", toJson (sum (·.failed)))]
  IO.println s!"{sum (·.theorems)} theorems, {sum (·.steps)} steps, {sum (·.failed)} failed; \
    {labels.size} different hypotheses, {(table.filter (·.2.2 ≥ 2)).size} of them in two or more declarations; {rows} statements written"

end Paclib.Bundles
