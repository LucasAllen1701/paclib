import Paclib.Tactic.Gen.Decl
import Paclib.Tactic.AU.Stmts

/-!
# `paclib gen`: the generalizer on every theorem of built modules

For each theorem of the modules whose names start with a prefix, and each constant in its statement
(with its type and instance arguments, over the theorem's parameters), try to generalize the theorem
over that constant alone. One JSON line per attempt:

* `general`: the kernel accepts the general theorem, and the old one as an instance of it;
* `weak`: it does, but a new hypothesis is a step of the proof, or nearly the theorem (SPEC §9.4);
* `trivial`: it does, but the proof is one of the new hypotheses;
* `stuck`: no general theorem, with the reason;
* `kernel`: the kernel rejects it (a bug in the tool);
* `timeout`.
-/

namespace Paclib.Gen

open Lean Meta

/-- Constants that are part of the logic, not of the subject. -/
def isLogical (n : Name) : Bool :=
  [``Eq, ``Ne, ``HEq, ``Iff, ``And, ``Or, ``Not, ``Exists, `ExistsUnique, ``True, ``False, ``ite, ``dite, ``id,
   ``Function.comp, `Function.swap, ``Prod.mk, ``Prod.fst, ``Prod.snd, `DFunLike.coe, ``Subtype.val, ``OfNat.ofNat,
   ``autoParam, ``optParam, ``outParam, ``Membership.mem, `setOf].contains n

/-- The constants of a statement to try, over its parameters: each with its type and instance
arguments. -/
partial def candidates (params : Array Expr) (body : Expr) : MetaM (Array Expr) := do
  let out ← IO.mkRef (#[] : Array Expr)
  let seen ← IO.mkRef ({} : Std.HashSet Expr)
  let env ← getEnv
  let rec visit (e : Expr) : MetaM Unit := do
    if (← seen.get).contains e then return
    seen.modify (·.insert e)
    match e with
    | .app .. | .const .. =>
      let f := e.getAppFn
      let args := e.getAppArgs
      if let .const n _ := f then
        -- the leading arguments that are types or instances
        let ci ← getConstInfo n
        let mut ty := ci.type
        let mut k := 0
        while k < args.size do
          let .forallE _ _ b bi := ty | break
          let t ← whnfR (← inferType args[k]!)
          unless bi.isInstImplicit || t.isSort || (t.isForall && t.getForallBody.isSort) do break
          ty := b
          k := k + 1
        -- a type with arguments (`Set α`) is taken whole
        let p := mkAppN f (args.extract 0 k)
        let isInst := (← isClass? (← inferType p)).isSome || isClass env n || Meta.isInstanceCore env n
        -- the text of a default tactic (`foo._auto_1`) says nothing about the subject
        let isText := ci.type.isConstOf ``Syntax
        unless isInst || ci.isTheorem || isText || isLogical n || p.hasLooseBVars do
          if (← out.get).all (· != p) then out.modify (·.push p)
      else visit f
      for a in args do
        -- the instances inside a statement are not its subject
        let isInst ← try pure (← isClass? (← inferType a)).isSome catch _ => pure true
        unless isInst do visit a
    | .lam n t b bi | .forallE n t b bi =>
      visit t
      withLocalDecl n bi t fun x => visit (b.instantiate1 x)
    | .letE n t v b _ => visit t; visit v; withLetDecl n t v fun x => visit (b.instantiate1 x)
    | .mdata _ b | .proj _ _ b => visit b
    | _ => return
  for x in params do
    let t ← inferType x
    unless (← isClass? t).isSome do visit t
  visit body
  let ps := params.map (·.fvarId!)
  return (← out.get).filter fun e => !e.hasAnyFVar fun f => !ps.contains f

structure Attempt where
  outcome : String
  reason : String := ""
  hyps : Nat := 0
  data : Nat := 0
  classes : Array String := #[]
  /-- how many hypotheses are steps of the proof -/
  steps : Nat := 0
  /-- how near a hypothesis is to the theorem, in percent -/
  near : Nat := 0
  /-- how many theorems the general proof uses -/
  uses : Nat := 0
  text : String := ""

/-- Try to generalize `n` over its `i`-th candidate. -/
def attempt (n : Name) (i : Nat) (heartbeats : Nat) (print : Expr → Result → MetaM String) : MetaM Attempt := do
  let act : MetaM Attempt := withCurrHeartbeats <|
    withTheReader Core.Context (fun c => { c with maxHeartbeats := heartbeats * 1000 }) do
      let r ← try
          Except.ok <$> generalizeDecl n (n.appendAfter "_gen") #[] {} fun params => do
            let body := (← instantiateForall (← getConstInfo n).type params)
            return #[((← candidates params body)[i]!, none)]
        catch ex => if ex.isRuntime then throw ex else pure (Except.error (← ex.toMessageData.toString))
      match r with
      | .error e => return { outcome := "stuck", reason := e }
      | .ok r =>
        try r.verify catch ex =>
          if ex.isRuntime then throw ex
          return { outcome := "kernel", reason := ← ex.toMessageData.toString }
        let weak ← r.weakness
        return { outcome := if r.trivial then "trivial" else if weak.isSome then "weak" else "general"
                 reason := weak.getD ""
                 hyps := (r.new.filter (·.kind.isProof)).size
                 data := (r.new.filter fun b => b.kind == .data).size
                 classes := ← (r.new.filter (·.kind == .inst)).mapM fun b => do
                   lambdaTelescope b.orig fun _ i => return toString ((← inferType i).getAppFn.constName?.getD `none)
                 steps := (r.new.filter (·.kind == .step)).size
                 near := ← r.nearest
                 uses := (← r.value.getUsedConstants.filterM fun c => return (← getConstInfo c).isTheorem).size
                 text := ← print r.type r }
  tryCatchRuntimeEx act fun ex => do
    let m ← ex.toMessageData.toString
    return { outcome := "timeout", reason := (m.take 100).toString }

/-- Run on the theorems of the modules with the given prefixes; one JSON line per attempt. -/
def runBatch (roots prefixes : Array Name) (out : System.FilePath) (limit heartbeats : Nat) : IO Unit := do
  let env ← importModules (roots.map fun m => { module := m }) {} (trustLevel := 1024) (loadExts := true)
  let mods := env.allImportedModuleNames
  let mut thms : Std.HashMap Nat (Array Name) := {}
  for (n, ci) in env.constants.map₁.toList do
    unless ci.isTheorem do continue
    let some i := env.getModuleIdxFor? n | continue
    unless prefixes.any (· == mods[i.toNat]!) do continue
    if AU.auxTheorem env n || isPrivateName n then continue
    thms := thms.insert i.toNat ((thms.getD i.toNat #[]).push n)
  let h ← IO.FS.Handle.mk out .write
  let coreCtx : Core.Context := { fileName := "<gen>", fileMap := default, maxHeartbeats := 0, maxRecDepth := 20000 }
  for (i, ns) in thms.toList do
    -- a fixed choice that does not follow the alphabet
    let ns := (ns.qsort fun a b => (toString a).hash < (toString b).hash).extract 0 limit
    for n in ns do
      let act : MetaM Unit := do
        let ci ← getConstInfo n
        let cands ← forallTelescope ci.type fun params body => do
          (← candidates params body).mapM fun e => do
            let isType := (← inferType e).isSort
            return (toString (← ppExpr e), toString (e.getAppFn.constName?.getD `none), isType)
        for ((s, c, isType), k) in cands.zipIdx do
          let t0 ← IO.monoMsNow
          let a ← attempt n k heartbeats fun t _ => return toString (← ppExpr t)
          let ms := (← IO.monoMsNow) - t0
          h.putStrLn (Json.mkObj [("module", toJson (toString mods[i]!)), ("theorem", toJson (toString n)),
            ("target", toJson s), ("const", toJson c), ("isType", toJson isType), ("outcome", toJson a.outcome),
            ("reason", toJson (a.reason.take 400).toString), ("hyps", toJson a.hyps), ("data", toJson a.data),
            ("steps", toJson a.steps), ("near", toJson a.near), ("uses", toJson a.uses), ("classes", toJson a.classes), ("ms", toJson ms), ("text", toJson a.text)]).compress
          h.flush
      try discard <| (act.run' {} {}).toIO coreCtx { env }
      catch ex => IO.eprintln s!"{n}: {ex}"

end Paclib.Gen
