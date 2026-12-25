import Paclib.Tactic.Extract

/-!
# Compression: library learning over the normal forms (M1b, SPEC §5.4)

Input: the extraction records (`MODULE.jsonl`) of a corpus, each with its normal form as a
lossless s-expression (`Paclib.Sx`). Steps:

1. **Baseline.** Every normal form is decoded, printed and round-tripped again in an environment that
   imports the corpus modules. Proofs that do not survive this are left out of compression.
2. **Search.** Stitch proposes abstractions over the proof bodies (the parameters are stripped, so
   abstractions never span a theorem's header).
3. **Check, in Stitch's order.** For each abstraction:
   * its body is decoded to IR with the arguments as binders `x₁ … xₖ`, printed, and elaborated
     without an expected type; remaining metavariables become implicit (or instance) parameters
     (`abstractMVars`); it must be a proof (its conclusion a `Prop`) — data abstractions would turn
     terms in statements into definitions that elaboration has to unfold;
   * it is added to the environment as a theorem (kernel check), and its printed text must
     round-trip as well;
   * every proof that uses it is rewritten (`Sx.rewrite`) and round-tripped; a proof that fails
     keeps its previous form;
   * it is kept only if at least two proofs still use it and the characters it saves in them
     exceed the size of its own declaration (a description-length criterion).
4. **Output.** The learned library as a Lean file (`deprecated/Learned/*.lean`), the rewritten proofs
   (`MODULE.m1b.lean`), and `compress.json` with sizes, abstractions and examples.
-/

namespace Paclib

open Lean Elab Meta Term

instance : Inhabited PrintOptions := ⟨{}⟩

/-- A theorem in the compression corpus. -/
structure CThm where
  name : Name
  module : Name
  ns : Name
  opens : List OpenDecl
  step : Nat
  opts : PrintOptions
  /-- Parameter binders, outermost first. -/
  params : Array (Name × BinderInfo × IR)
  body : Sx
  /-- Size of the normal form as extracted (M1a), and as currently printed. -/
  nfSize : Nat
  size : Nat
  decl : String
  baseDecl : String
  /-- Did the baseline round trip succeed (else the theorem is left out)? -/
  active : Bool
  /-- Was the proof written in the source file (as opposed to generated, e.g. by `to_additive`)? -/
  hasSource : Bool := false
  deriving Inhabited

structure Abstraction where
  stitchName : String
  name : Name
  arity : Nat
  pattern : Sx
  decl : String
  declSize : Nat
  type : Expr
  /-- Proofs rewritten with it when it was accepted, and characters saved in them. -/
  sites : Nat
  saved : Nat
  utility : Int
  deriving Inhabited

structure CompressConfig where
  stitch : System.FilePath
  iterations : Nat := 100
  arity : Nat := 3
  namespace_ : Name := `Paclib.Learned
  /-- Require the saving to exceed the size of the declaration. -/
  mdl : Bool := true

def learnedOpen (ns : Name) : OpenDecl := .simple ns []

/-- Run a term elaborator in `env` with the given namespace and `open`s (scoped extensions of
opened namespaces are activated). Returns the resulting environment as well. -/
def runTermIn {α : Type} (env : Environment) (ns : Name) (opens : List OpenDecl) (x : TermElabM α) :
    IO (α × Environment) := do
  let coreCtx : Core.Context := {
    fileName := "<paclib compress>", fileMap := default, currNamespace := ns, openDecls := opens,
    maxHeartbeats := 400000 * 1000 }
  let x' : CoreM (α × Environment) := do
    for o in opens do
      if let .simple n _ := o then activateScoped n
    let a ← (x.run' {} {}).run' {} {}
    return (a, ← getEnv)
  let ((a, env'), _) ← x'.toIO coreCtx { env }
  return (a, env')

private def wrapParams (params : Array (Name × BinderInfo × IR)) (body : IR) : IR :=
  params.foldr (fun (n, bi, t) b => .lam n bi t b) body

/-- Print and round-trip a theorem whose proof body is `body`. Returns the body's source size and
the declaration text. -/
def checkTheorem (env : Environment) (t : CThm) (body : IR) (extraOpens : List OpenDecl := []) :
    IO (Except String (Nat × String)) := do
  let full := wrapParams t.params body
  let (r, _) ← runTermIn env t.ns (t.opens ++ extraOpens) do
    try
      let some (.thmInfo ti) := (← getEnv).find? t.name | return .error "not a theorem"
      let typeIR ← exprToIR ti.type
      let (_, rTxt, _) ← roundTrip full ti.type ti.levelParams ti.value t.opts
      if !rTxt.ok then return .error s!"{rTxt.stage}: {rTxt.error}"
      let (hdr, b) ← full.toDeclText typeIR t.name t.params.size t.opts
      return .ok (sourceSize b, hdr ++ "\n" ++ "\n".intercalate ((b.splitOn "\n").map ("  " ++ ·)))
    catch ex => return .error (← ex.toMessageData.toString)
  return r

private def subscript (n : Nat) : String :=
  String.ofList ((toString n).toList.map fun c => Char.ofNat (c.toNat - '0'.toNat + 0x2080))

/-- A word for a constant in a lemma name: `HAdd.hAdd` ↦ `add`, `List.length` ↦ `length`. -/
private def word (n : Name) : String :=
  let s := match n with | .str _ s => s | _ => ""
  let s := if s.length > 1 && s.startsWith "h" && ((s.drop 1).toString.front).isUpper then (s.drop 1).toString else s
  let s := match s.toList with
    | c :: cs => String.ofList (c.toLower :: cs)
    | [] => s
  String.ofList (s.toList.filter fun c => c.isAlphanum || c == '_')

/-- Constants of `e` in pre-order, without instances, types and numerals. -/
private partial def heads (e : Expr) : MetaM (Array Name) := do
  let skip : NameSet := NameSet.empty |>.insert ``OfNat.ofNat |>.insert ``outParam
    |>.insert ``Eq.mpr |>.insert ``id
  let rec go (e : Expr) (acc : Array Name) : MetaM (Array Name) := do
    match e with
    | .app .. =>
      let f := e.getAppFn
      let mut acc := acc
      if let .const n _ := f then
        if !skip.contains n && !(isClassName (← getEnv) n) && !acc.contains n then
          acc := acc.push n
      for a in e.getAppArgs do
        if !(← isType a) && !(← isClassApp a) then acc ← go a acc
      return acc
    | .const n _ => return if skip.contains n || acc.contains n then acc else acc.push n
    | .forallE _ _ b _ | .lam _ _ b _ => if b.hasLooseBVars then return acc else go b acc
    | .mdata _ b => go b acc
    | _ => return acc
  go e #[]
where
  isClassApp (a : Expr) : MetaM Bool := do
    try return (← isClass? (← inferType a)).isSome catch _ => return false
  isClassName (env : Environment) (n : Name) : Bool := Lean.isClass env n

/-- A Mathlib-style name built from the statement's head constants (SPEC §5.4):
`conclusion_words_of_hypothesis_word…`. -/
def lemmaBaseName (type : Expr) : MetaM String := do
  forallTelescope type fun xs concl => do
    let ws := ((← heads concl).map word).filter (!·.isEmpty)
    let mut name := "_".intercalate (ws.toList.take 3)
    for x in xs do
      let d ← x.fvarId!.getDecl
      if d.binderInfo.isExplicit && (← isProp d.type) then
        if let some w := ((← heads d.type).map word).find? (!·.isEmpty) then
          name := name ++ "_of_" ++ w
    return if name.isEmpty then "lemma" else name

/-- Elaborate an abstraction body (with arguments `x₁ … xₖ`) to a closed proof, generalizing what
is left open. Returns the value, its type, universe parameters and the number of implicit
parameters before `x₁`. -/
def elabAbstraction (body : IR) (arity : Nat) (opts : PrintOptions) (funArity : Nat → Nat)
    (postpone : PostponeBehavior := .partial) :
    TermElabM (Except String (Expr × Expr × List Name × Nat)) := do
  let xs : Array Name := (Array.range arity).map fun i => Name.mkSimple ("x" ++ subscript (i + 1))
  let msgsBefore ← Core.getMessageLog
  Core.resetMessageLog
  let r ← try
      let bodyStx ← ((irToSyntax xs body).run opts).run' {}
      -- the arguments as local variables; one that stands for the body of `r` binders is a
      -- function `(x : (_ : _) → … → _)`
      let rec withArgs (i : Nat) (fvs : Array Expr) : TermElabM Expr := do
        if h : i < arity then
          let r := funArity i
          let mut tyStx ← `(_)
          for _ in [0:r] do tyStx ← `((_ : _) → $tyStx)
          let ty ← elabType tyStx
          withLocalDeclD xs[i]! ty fun x => withArgs (i + 1) (fvs.push x)
        else
          let e ← withoutErrToSorry do
            let e ← elabTerm bodyStx none
            synthesizeSyntheticMVars (postpone := postpone)
            instantiateMVars e
          -- with everything postponed, what is left open may only be instances (they become
          -- instance parameters), not unrun tactic blocks
          for m in (e.collectMVars {}).result do
            if !(← m.isAssigned) then
              if let some d ← getSyntheticMVarDecl? m then
                if d.kind matches .tactic .. then throwError "an unelaborated tactic block"
          let msgs ← Core.getMessageLog
          if msgs.hasErrors then
            let errs ← msgs.toList.filter (·.severity == .error) |>.mapM (·.toString)
            throwError (String.intercalate "\n" errs)
          if e.hasSorry then throwError "elaborated to sorry"
          -- we want proofs: a conclusion in `Sort ?u` is taken to be in `Prop`
          if let .sort (.mvar m) ← whnf (← inferType (← inferType e)) then
            assignLevelMVar m Level.zero
          -- move what is left open out of the arguments' scope when its type allows it, so that
          -- it becomes a plain implicit parameter rather than a function of the arguments
          let mut changed := true
          while changed do
            changed := false
            let e' ← instantiateMVars e
            let mut ms := (e'.collectMVars {}).result
            for x in fvs do ms := ((← instantiateMVars (← inferType x)).collectMVars {}).result ++ ms
            for m in ms do
              if ← m.isAssigned then continue
              if (← m.getDecl).lctx.isEmpty then continue
              let ty ← instantiateMVars (← m.getType)
              if ty.hasFVar then continue
              let tyMVars := (ty.collectMVars {}).result
              if ← tyMVars.anyM fun t => return !(← t.getDecl).lctx.isEmpty then continue
              let m' ← mkFreshExprMVarAt {} {} ty (kind := .natural) (userName := (← m.getDecl).userName)
              m.assign m'
              changed := true
          mkLambdaFVars fvs (← instantiateMVars e)
      let e ← withArgs 0 #[]
      let e ← instantiateMVars e
      let res ← abstractMVars e
      let n := res.numMVars
      -- implicit parameters: instance-implicit for classes; readable names
      let infos ← lambdaBoundedTelescope res.expr n fun ys _ => ys.mapM fun y => do
        let ty ← inferType y
        return ((← isClass? ty).isSome, (← whnfR ty).isSort)
      let greek := #["α", "β", "γ", "δ", "ε", "ζ", "η", "θ"]
      let latin := #["a", "b", "c", "d", "e", "f", "g", "k", "m", "n", "p", "q", "r", "s", "t"]
      let mut ng := 0
      let mut nl := 0
      let mut names : Array (Name × BinderInfo) := #[]
      for (cls, srt) in infos do
        if cls then names := names.push (`inst, .instImplicit)
        else if srt then
          names := names.push (Name.mkSimple (greek[ng]?.getD s!"α{subscript ng}"), .implicit)
          ng := ng + 1
        else
          names := names.push (Name.mkSimple (latin[nl]?.getD s!"a{subscript nl}"), .implicit)
          nl := nl + 1
      let rec relabel (e : Expr) (i : Nat) : Expr :=
        if h : i < names.size then
          match e with
          | .lam _ t b _ => .lam names[i].1 t (relabel b (i + 1)) names[i].2
          | e => e
        else e
      let us := #["u", "v", "w", "u₁", "u₂", "u₃", "u₄"]
      let lps := (Array.range res.paramNames.size).map fun i => Name.mkSimple (us[i]?.getD s!"u{i}")
      let v := (relabel res.expr 0).instantiateLevelParams res.paramNames.toList
        (lps.toList.map Level.param)
      let ty ← instantiateMVars (← inferType v)
      -- an implicit proof parameter means elaboration generalized something it should not have
      let implicitProof ← lambdaBoundedTelescope v n fun ys _ => ys.anyM fun y => do
        isProp (← inferType y)
      if implicitProof then throwError "an implicit parameter is a proof"
      if v.hasMVar || ty.hasMVar || v.hasLevelMVar || ty.hasLevelMVar then
        throwError "metavariables left"
      unless ← forallTelescope ty fun _ c => isProp c do throwError "not a proof (data abstraction)"
      pure (.ok (v, ty, lps.toList, n))
    catch ex => pure (.error (← ex.toMessageData.toString))
  Core.setMessageLog msgsBefore
  return r

/-- Binders around nothing but an abstraction argument (`fun x => x₁ x`). -/
partial def onlyBinders (x : Sx) : Bool :=
  match Sx.spine x with
  | (.atom tok, #[_, b]) => (tok.startsWith "L:" || tok.startsWith "P:") && onlyBinders b
  | (.lam b, #[]) => onlyBinders b
  | (.hole _, #[]) => true
  | _ => false

/-- Run Stitch on the proof bodies; returns its abstractions (name, body, arity, utility). -/
def runStitch (cfg : CompressConfig) (dir : System.FilePath) (programs : Array Sx) :
    IO (Array (String × String × Nat × Int)) := do
  let input := dir / "stitch-input.json"
  let output := dir / "stitch-output.json"
  IO.FS.writeFile input (Json.arr (programs.map (Json.str ∘ toString))).compress
  -- cost model: 100 per printed character of a primitive, 100 per application (a space)
  let counts := programs.foldl (fun acc p => Sx.atoms p acc) {}
  let byFreq := counts.toArray.qsort (fun a b => a.2 > b.2)
  let mut costs : Array (String × Json) := #[]
  let mut len := 0
  for (tok, _) in byFreq do
    let c := 100 * Sx.tokenChars tok
    if c == 300 then continue  -- the default below
    -- a command-line argument is limited to 128 KiB
    len := len + tok.length + 10
    if len > 100000 then break
    costs := costs.push (tok, Json.num c)
  let out ← IO.Process.output { cmd := cfg.stitch.toString, args := #[input.toString,
    "-i", toString cfg.iterations, "-a", toString cfg.arity, "--no-curried-bodies",
    "--no-curried-metavars", "--cost-prim-default", "300", "--cost-app", "100",
    "--cost-var", "200", "--cost-lam", "1", "--cost-prim", (Json.mkObj costs.toList).compress,
    "-o", output.toString, "--silent"] }
  if out.exitCode != 0 then
    throw (IO.userError s!"stitch failed ({out.exitCode}):\n{out.stderr}\n{out.stdout}")
  let j ← IO.ofExcept (Json.parse (← IO.FS.readFile output))
  let .ok (.arr abs) := j.getObjVal? "abstractions" | throw (IO.userError "stitch: no abstractions")
  abs.mapM fun a => do
    let name ← IO.ofExcept (a.getObjValAs? String "name")
    let body ← IO.ofExcept (a.getObjValAs? String "body")
    let arity ← IO.ofExcept (a.getObjValAs? Nat "arity")
    let utility := (a.getObjValAs? Int "utility").toOption.getD 0
    return (name, body, arity, utility)

/-- Load the theorems with a normal form from `DIR/MODULE.jsonl`. -/
def loadCorpus (dir : System.FilePath) (mods : Array Name) : IO (Array CThm) := do
  let mut out := #[]
  for m in mods do
    for line in (← IO.FS.lines (dir / s!"{m}.jsonl")) do
      if line.all Char.isWhitespace then continue
      let j ← IO.ofExcept (Json.parse line)
      let .ok nf := j.getObjVal? "nf" | continue
      unless (nf.getObjValAs? Bool "ok").toOption.getD false do continue
      let sexp := (nf.getObjValAs? String "sexp").toOption.getD ""
      if sexp.isEmpty then continue
      let step := (nf.getObjValAs? Nat "step").toOption.getD 0
      let some (_, opts) := nfLadder[step]? | continue
      let nParams := (nf.getObjValAs? Nat "nParams").toOption.getD 0
      let size := (nf.getObjValAs? Nat "size").toOption.getD 0
      let decl := (nf.getObjValAs? String "decl").toOption.getD ""
      let name := ((j.getObjValAs? String "name").toOption.getD "").toName
      let hasSource := (j.getObjValAs? Bool "bodyFound").toOption.getD false
      let (ns, opens) := scopeOfJson ((j.getObjVal? "scope").toOption.getD .null)
      let some ir := (Sx.parse sexp).toOption.bind (fun s => (Sx.toIR (fun _ => none) (fun _ => none) 0 s).toOption)
        | IO.eprintln s!"{name}: cannot decode the normal form"; continue
      let mut params := #[]
      let mut b := ir
      for _ in [0:nParams] do
        match b with
        | .lam n bi t body => params := params.push (n, bi, t); b := body
        | _ => pure ()
      let t : CThm := {
        name := name, module := m, ns := ns, opens := opens, step := step, opts := opts
        params := params, body := Sx.ofIR (.ofOpts opts) b, nfSize := size, size := size
        decl := decl, baseDecl := decl, active := false, hasSource := hasSource }
      out := out.push t
  return out

structure CompressResult where
  theorems : Array CThm
  accepted : Array Abstraction
  rejected : Array (String × String)
  /-- For each accepted abstraction: (theorem, before, after) of its largest saving. -/
  examples : Array (Name × String × String)

def compress (env : Environment) (cfg : CompressConfig) (dir : System.FilePath) (thms : Array CThm) :
    IO (CompressResult × Environment) := do
  let mut thms := thms
  let mut env := env
  -- 1. baseline
  for i in [0:thms.size] do
    let t := thms[i]!
    match (Sx.toIR (fun _ => none) (fun _ => none) 0 t.body) with
    | .error e => IO.eprintln s!"{t.name}: decode: {e}"
    | .ok b =>
      match ← checkTheorem env t b with
      | .ok (size, decl) => thms := thms.set! i { t with active := true, size, decl, baseDecl := decl }
      | .error e => IO.eprintln s!"{t.name}: baseline round trip failed: {e.take 300}"
  let active := thms.filter (·.active)
  IO.println s!"compress: {active.size}/{thms.size} normal forms round-trip in the corpus environment"
  -- 2. search
  let abs ← runStitch cfg dir (active.map (·.body))
  IO.println s!"compress: stitch proposed {abs.size} abstractions"
  -- 3. check and apply
  let mut accepted : Array Abstraction := #[]
  let mut rejected : Array (String × String) := #[]
  let mut examples : Array (Name × String × String) := #[]
  let mut fnMap : Std.HashMap String Name := {}
  let notAccepted ← IO.mkRef ({} : Std.HashMap String (Sx × Nat))
  let opensL := [learnedOpen cfg.namespace_]
  for (sname, bodyStr, arity, utility) in abs do
    let reject (why : String) : IO Unit := IO.println s!"  {sname}: rejected ({why.take 300})\n      {bodyStr.take 300}"
    if (← IO.getEnv "PACLIB_DEBUG").isSome then IO.eprintln s!"  {sname}: {bodyStr.take 200}"
    let .ok pat0 := Sx.parse bodyStr | rejected := rejected.push (sname, "parse"); continue
    -- abstractions that were not accepted are inlined
    let pat := Sx.inline (← notAccepted.get) pat0
    let markRejected : IO Unit := notAccepted.modify (·.insert sname (pat, arity))
    -- not worth a lemma: a bare tactic leaf, or one constant applied to the arguments in order
    let (ph, pargs) := Sx.spine pat
    let isTrivial : Bool := match ph with
      | .atom tok => tok.startsWith "T:" || tok.startsWith "K:" ||
          (pargs.size == arity && (List.range arity).all (fun i => pargs.contains (.hole i)) &&
            (tok.startsWith "c:" || tok.startsWith "C:"))
      | _ => false
    -- or binders around nothing but an argument (`fun x => x₁ x`)
    let isTrivial := isTrivial || onlyBinders pat
    if isTrivial then markRejected; rejected := rejected.push (sname, "trivial (a tactic leaf or an alias)"); continue
    let order0 := Sx.holeOrder pat
    if order0.size != arity then markRejected; rejected := rejected.push (sname, "unused argument"); continue
    -- elaborate: arguments in order of appearance, else reversed (a later argument may occur in
    -- the type of an earlier one); first with the most readable printing that works
    let bh := Sx.binderHoles pat
    let mut found : Option (Array Nat × IR × Expr × Expr × List Name × Nat) := none
    let mut lastErr := ""
    for ord in [order0, order0.reverse] do
      if found.isSome then break
      -- argument `#i` is the binder at position `ord.idxOf i`
      let holes (i : Nat) : Option Nat :=
        if i < arity then some (arity - 1 - ord.idxOf i) else none
      let .ok bodyIR := Sx.toIR (fnMap.get? ·) holes 0 pat
        | lastErr := if lastErr.isEmpty then "decode" else lastErr; continue
      for (pp, (_, opts)) in ([PostponeBehavior.partial, .yes].flatMap fun pp => nfLadder.map (pp, ·)) do
        if found.isSome then break
        let (r, _) ← runTermIn env .anonymous []
          (elabAbstraction bodyIR arity opts (fun j => ((bh.get? ord[j]!).map (·.size)).getD 0) pp)
        match r with
        | .ok (v, ty, lps, n) => found := some (ord, bodyIR, v, ty, lps, n)
        | .error e =>
          if lastErr.isEmpty then lastErr := e
          if (← IO.getEnv "PACLIB_DEBUG").isSome then IO.eprintln s!"    {sname} @ {opts.useNotation}/{opts.binderTypes}: {e.take 400}"
    let some (order, bodyIR, v, ty, lps, nImpl) := found
      | reject lastErr; markRejected; rejected := rejected.push (sname, s!"elab: {lastErr.take 300}"); continue
    -- name, kernel check, printed text
    let (base, _) ← runTermIn env .anonymous [] (lemmaBaseName ty)
    -- unique, and not the name of a root constant (it would be ambiguous under `open`)
    let base := if base.startsWith "_" then (base.drop 1).toString else base
    let base := if base.isEmpty then "lemma" else base
    let free (b : String) : Bool := !env.contains (cfg.namespace_ ++ b.toName) && !env.contains b.toName
    let mut cand := base
    let mut k := 2
    while !free cand do
      cand := s!"{base}_{k}"
      k := k + 1
    let name := cfg.namespace_ ++ cand.toName
    let decl := Declaration.thmDecl { name, levelParams := lps, type := ty, value := v }
    let addRes ← runTermIn env .anonymous [] (do
      try addDecl decl; return none catch ex => return some (← ex.toMessageData.toString))
    if let (some err, _) := addRes then
      reject err; markRejected; rejected := rejected.push (sname, s!"kernel: {err.take 300}"); continue
    let env' := addRes.2
    let mut text : Option (String × Nat) := none
    for (_, opts) in nfLadder do
      let (r, _) ← runTermIn env' .anonymous [] do
        try
          let typeIR ← exprToIR ty
          let mut ps : Array (Name × BinderInfo × IR) := #[]
          let mut tyI := typeIR
          for _ in [0:nImpl + arity] do
            match tyI with
            | .pi n bi t b => ps := ps.push (n, bi, t); tyI := b
            | _ => pure ()
          let declIR := wrapParams ps bodyIR
          let (_, rTxt, printed) ← roundTrip declIR ty lps v opts
          if !rTxt.ok then
            if (← IO.getEnv "PACLIB_DEBUG").isSome then
              IO.eprintln s!"    lemma {name} : {← ppExpr ty}\n    printed: {printed}\n    {rTxt.stage}: {rTxt.error.take 400}"
            return none
          let short := name.replacePrefix cfg.namespace_ .anonymous
          let (hdr, b) ← declIR.toDeclText typeIR short ps.size opts
          let t := hdr ++ "\n" ++ "\n".intercalate ((b.splitOn "\n").map ("  " ++ ·))
          return some (t, sourceSize t)
        catch _ => return none
      if r.isSome then text := r; break
    if (← IO.getEnv "PACLIB_DEBUG").isSome then IO.eprintln s!"{(text.map (·.1)).getD "-"}"
    let some (declText, declSize) := text
      | reject "printed lemma does not round-trip"; markRejected; rejected := rejected.push (sname, "print"); continue
    -- rewrite the proofs that use it
    let fns (s : String) : Option Name := if s == sname then some name else fnMap.get? s
    let mut updates : Array (Nat × CThm) := #[]
    let mut saved : Int := 0
    let mut failedSites := 0
    for i in [0:thms.size] do
      let t := thms[i]!
      if !t.active then continue
      let (body', n) := Sx.rewrite pat arity sname t.body order
      if n == 0 then continue
      let ok ← match Sx.toIR fns (fun _ => none) 0 body' with
        | .error _ => pure none
        | .ok b => do
          match ← checkTheorem env' t b opensL with
          | .ok r => pure (some r)
          | .error e =>
            if (← IO.getEnv "PACLIB_DEBUG").isSome then
              IO.eprintln s!"    site {t.name}: {e.take 500}"
            pure none
      match ok with
      | some (size, decl) =>
        if (← IO.getEnv "PACLIB_DEBUG").isSome && updates.size < 2 then
          IO.eprintln s!"    BEFORE\n{t.decl}\n    AFTER\n{decl}"
        updates := updates.push (i, { t with body := body', size, decl })
        saved := saved + t.size - size
      | none => failedSites := failedSites + 1
    let cost : Int := if cfg.mdl then declSize else 0
    if updates.size < 2 || saved ≤ cost then
      reject s!"{updates.size} proofs round-trip ({failedSites} fail), saves {saved} vs {declSize}"
      markRejected; rejected := rejected.push (sname, s!"uses: {updates.size} proofs ok, {failedSites} failed; saves {saved}, declaration {declSize}")
      continue
    -- accept
    env := env'
    fnMap := fnMap.insert sname name
    let best := updates.foldl (fun (acc : Option (Nat × Int)) (i, t') =>
      let d : Int := thms[i]!.size - t'.size
      match acc with
      | some (_, d0) => if d > d0 then some (i, d) else acc
      | none => some (i, d)) none
    if let some (i, _) := best then
      let t' := (updates.find? (·.1 == i)).get!.2
      examples := examples.push (thms[i]!.name, thms[i]!.decl, t'.decl)
    for (i, t') in updates do thms := thms.set! i t'
    let a : Abstraction := {
      stitchName := sname, name := name, arity := arity, pattern := pat, decl := declText
      declSize := declSize, type := ty, sites := updates.size, saved := saved.toNat
      utility := utility }
    accepted := accepted.push a
    IO.println s!"  {sname}: accepted as {name} ({updates.size} proofs, {failedSites} failed, saves {saved})"
  return ({ theorems := thms, accepted, rejected, examples }, env)

end Paclib
