import Paclib.Tactic.AU.Driver

/-!
# A2: runs of tactics as units

A repeated run of tactics (a sequence group of the C1 flagger) that is part of a theorem's final
lines or of a step is not a unit of `collect`. This module states the goal before such a run as a
closed statement, so that the run, with the rest of its block, becomes the proof of a theorem of
its own; two such theorems are then merged as siblings by route (c).

`runGoals` elaborates the file with its info trees and, for each requested source position (the
first tactic of a run), takes the goal before that tactic and its proof in the finished
elaboration. The statement keeps only the hypotheses that the target or the proof mentions (and
those they depend on): the per-instance premises of the run.
-/

namespace Paclib.AU

open Lean Meta Elab

/-- The tactic infos of a tree with their contexts, outermost first. -/
partial def tacticInfos (t : InfoTree) (ctx? : Option ContextInfo := none) :
    Array (ContextInfo × TacticInfo) :=
  match t with
  | .context pc t => tacticInfos t (pc.mergeIntoOuter? ctx?)
  | .node i cs =>
    let here := match ctx?, i with
      | some ctx, .ofTacticInfo ti => #[(ctx, ti)]
      | _, _ => #[]
    here ++ cs.toArray.flatMap (tacticInfos · ctx?)
  | .hole _ => #[]

def inaccessibleName (n : Name) : Bool := n.hasMacroScopes || n.isInternal || n.isAnonymous

/-- The closed statement of the goal `g` (in the final metavariable context of its block) with
the hypotheses that the target or the proof mentions, and the names to introduce them by. -/
def runStatement (g : MVarId) : MetaM (Except String (String × Array String × Nat × String × Array String × String × Array String × String × Bool)) := do
  let decl ← g.getDecl
  withLCtx decl.lctx decl.localInstances do
    let T ← instantiateMVars decl.type
    let p ← instantiateMVars (mkMVar g)
    if p.hasExprMVar then return .error "the proof has metavariables left"
    let mut s := collectFVars {} T
    s := collectFVars s p
    -- close under dependencies: a hypothesis's type and value
    let ds := decl.lctx.foldl (init := #[]) fun acc d => if d.isImplementationDetail then acc else acc.push d
    for d in ds.reverse do
      if s.fvarSet.contains d.fvarId then
        s := collectFVars s (← instantiateMVars d.type)
        if let some v := d.value? then s := collectFVars s (← instantiateMVars v)
    let keep := ds.filter (s.fvarSet.contains ·.fvarId)
    -- for the signature, local definitions are plain variables: their values are not needed
    let mut s' := collectFVars {} T
    s' := collectFVars s' p
    for d in ds.reverse do
      if s'.fvarSet.contains d.fvarId then s' := collectFVars s' (← instantiateMVars d.type)
    let keepSig := ds.filter (s'.fvarSet.contains ·.fvarId)
    -- the fewest binders: those of the target, and the hypotheses (propositions) the proof uses,
    -- closed under their types; a variable only the proof mentions is left out
    let pf := (collectFVars {} p).fvarSet
    let mut s'' := collectFVars {} T
    for d in ds do
      if pf.contains d.fvarId && (← isProp d.type) then s'' := s''.add d.fvarId
    for d in ds.reverse do
      if s''.fvarSet.contains d.fvarId then s'' := collectFVars s'' (← instantiateMVars d.type)
    let keepMin := ds.filter (s''.fvarSet.contains ·.fvarId)
    -- names the run can refer to stay; inaccessible ones get fresh names
    let mut lctx := decl.lctx
    let mut names := #[]
    let mut k := 0
    for d in ds do
      if inaccessibleName d.userName && s.fvarSet.contains d.fvarId then
        k := k + 1
        lctx := lctx.setUserName d.fvarId (Name.mkSimple s!"a2_x{k}")
    let nameOf (d : LocalDecl) : String := ((lctx.find? d.fvarId).map (·.userName.toString)).getD d.userName.toString
    for d in keep do names := names.push (nameOf d)
    withLCtx lctx decl.localInstances do
      let stmt ← instantiateMVars (← mkForallFVars (keep.map (·.toExpr)) T (usedLetOnly := false))
      if stmt.hasFVar || stmt.hasExprMVar then return .error "the statement is not closed"
      let pp : MetaM (Option String) := do
        match ← ppSrc stmt (asType := true) (maxLen := 4000) with
        | some t => pure (some t)
        | none => ppSrc stmt (asType := true) (maxLen := 4000) (proofsShown := true)
      let mut src? ← pp
      -- a goal after `classical` holds `decide` with the classical instance: it prints back, and
      -- the lemma is stated, under `open Classical in`
      let mut classical := false
      if src?.isNone then
        activateScoped `Classical
        src? ← pp
        classical := src?.isSome
      let some src := src? | return .error s!"the statement does not print back: {← ppStr stmt 1500}"
      -- the same statement with its binders before the colon (as sibling theorems have them, so
      -- that route (c) keeps them as binders); a local definition (`let`) is a plain variable
      -- there, which holds when the run does not unfold it (the scratch theorem then compiles)
      let sigOf (keepSig : Array LocalDecl) : MetaM String := do
       if keepSig.size ≤ 64 then
        let mut bs := #[]
        let mut okSig := true
        for d in keepSig do
          let n := nameOf d
          let ty ← instantiateMVars d.type
          let some ts ← ppSrc ty (asType := true) (maxLen := 2000) | okSig := false; break
          bs := bs.push (match d.binderInfo with
            | .implicit => s!"\{{n} : {ts}}"
            | .strictImplicit => s!"⦃{n} : {ts}⦄"
            | .instImplicit => s!"[{n} : {ts}]"
            | _ => s!"({n} : {ts})")
        if okSig then
          if let some ts ← ppSrc T (asType := true) (maxLen := 4000) then
            return " ".intercalate bs.toList ++ " : " ++ ts
        return ""
       else return ""
      let sig ← sigOf keepSig
      let sigMin ← if keepMin.size < keepSig.size then sigOf keepMin else pure ""
      return .ok (src, names, ProofAU.esize p 100001, sig, keepSig.map nameOf, sigMin, keepMin.map nameOf,
        nameFor (← getEnv) stmt, classical)

/-- For each request (an id and the byte position of a run's first tactic), the goal before it,
stated on its own. -/
def runGoals (path : System.FilePath) (module : Name) (opts : Options)
    (reqs : Array (String × Nat)) : IO Json := do
  let src ← IO.FS.readFile path
  let inputCtx := Parser.mkInputContext src path.toString
  let (header, parserState, messages) ← Parser.parseHeader inputCtx
  let (env, messages) ← processHeader header opts messages inputCtx (trustLevel := 1024)
    (mainModule := module)
  if messages.hasErrors then
    throw (IO.userError s!"failed to import the header of {path}")
  let cmdState := Command.mkState env messages opts
  let mut st : Frontend.State := { commandState := cmdState, parserState, cmdPos := parserState.pos }
  let mut out : Array Json := #[]
  let mut todo := reqs
  repeat
    let (done, st') ← (Frontend.processCommand { inputCtx }).run st
    st := st'
    let trees := st.commandState.infoState.trees
    let cs := st.commandState
    let is := { cs.infoState with trees := {} }
    st := { st with commandState := { cs with messages := {}, infoState := is } }
    if !todo.isEmpty then
      let tis := trees.toArray.flatMap (tacticInfos ·)
      let mut left := #[]
      for (rid, pos) in todo do
        let here := tis.filter fun (_, ti) => (ti.stx.getPos? (canonicalOnly := true)).map (·.byteIdx) == some pos
        let some (ctx, ti) := here.find? (!·.2.goalsBefore.isEmpty) | left := left.push (rid, pos); continue
        -- the outermost tactic block around it, finished
        let outer := tis.filter fun (_, o) =>
          match o.stx.getRange? (canonicalOnly := true) with
          | some r => r.start.byteIdx ≤ pos && pos < r.stop.byteIdx
          | none => false
        let some (_, top) := outer[0]? | left := left.push (rid, pos); continue
        let g := ti.goalsBefore.head!
        let ctx' := { ctx with mctx := top.mctxAfter }
        let r ← (ctx'.runMetaM {} (withTheReader Core.Context
            (fun c => { c with maxHeartbeats := 2000000 * 1000 }) (runStatement g))).toBaseIO
        let j := match r with
          | .ok (.ok (s, ns, size, sig, sns, smin, mns, nm, cl)) => Json.mkObj [("id", toJson rid), ("ok", toJson true), ("name", toJson nm),
              ("classical", toJson cl),
              ("statement", toJson s), ("names", toJson ns), ("proofSize", toJson size),
              ("signature", toJson sig), ("signatureNames", toJson sns),
              ("signatureMin", toJson smin), ("signatureMinNames", toJson mns)]
          | .ok (.error why) => Json.mkObj [("id", toJson rid), ("ok", toJson false), ("why", toJson why)]
          | .error e => Json.mkObj [("id", toJson rid), ("ok", toJson false), ("why", toJson (toString e))]
        out := out.push j
      todo := left
    if done then break
  for (rid, _) in todo do
    out := out.push (Json.mkObj [("id", toJson rid), ("ok", toJson false), ("why", toJson "no tactic starts there")])
  return Json.arr out

end Paclib.AU
