import Paclib.Tactic.Census

/-!
# E1 Stage B, piece 2: plans for one call per step

For one file, re-elaborate it and, for every *block* that is not yet one call, propose a rewrite
that `scripts/e1/collapse.py` applies as a text edit (kept only if the file still compiles):

* a **step block** is the `by` proof of a main-chain `have` whose proof is more than one call;
* a **tail block** is what follows the last step of a theorem's main chain, when it is more than
  one call (for example `constructor` and two bullets).

For each block, in order:

1. **collapse:** one call (`grind [L]`, then `simp [L]`, `L` the lemma constants of the block's
   proof) closes the block's goal. The block becomes that call.
2. **cut:** after the first `k` tactics of the block (largest `k` first) the remaining goals are
   either one goal followed by the rest of the block, or `r ≥ 2` goals followed by exactly `r`
   bullets. Each remaining goal becomes a new main-chain step
   `have s : ∀ (xs), G := by intro xs; <its tactics>` (`xs` the variables the first `k` tactics
   introduced), placed before the block, and the block becomes one call that closes its goal from
   the new steps: `exact ⟨s₁, …⟩`, `grind [L, s…]`, `simp [L, s…]` or `simpa [L] using s`
   (`L` the lemma constants of the first `k` tactics). The new steps are blocks of the next pass.

Also, for every main-chain tactic before a theorem's last step that only rewrites one hypothesis
(`rw … at h`, `simp … at h`, …), the new type of the hypothesis, so that the tactic can become the
step `have h : T' := by …`.

Output: one JSON object per file, `blocks` and `atHyps`, with byte ranges into the source.
-/

namespace Paclib.Collapse

open Lean Meta Elab Paclib.Census

def seqStx (by_ : Syntax) : Array Syntax := mainSeq by_

def isBullet (stx : Syntax) : Bool := firstAtom stx == "·" || firstAtom stx == "."

def wordOf (src : String) (stx : Syntax) : String :=
  firstWord ((rangeOf stx).map (fun (a, b) => slice src a b) |>.getD "")

def isIntro (w : String) : Bool := w == "intro" || w == "intros" || w == "rintro"

def isChainWord (w : String) : Bool :=
  ["have", "obtain", "suffices", "set", "let", "intro", "intros", "rintro", "choose"].contains w

def ppFull (ctx : ContextInfo) (lctx : LocalContext) (e : Expr) : IO (Option String) :=
  ppPaste ctx lctx e (mvars := true)

/-- The tactic node of an item (outermost node with its exact range, else the outermost one
starting where it starts). -/
def tacOf (n : Nodes) (stx : Syntax) : Option (ContextInfo × TacticInfo) := do
  let r ← rangeOf stx
  (n.tacs.get? r) <|> ((n.tacsAt.get? r.1).map (·.2))

/-- Lemma constants without (Prop-valued) instances. -/
def lemmasOf (env : Environment) (e : Expr) : Array Name := lemmaConstsDeep env e

/-- `rw … at h` and friends re-introduce `h` and the hypotheses after it as new variables. Map each
new variable that is a copy of a root-context variable (same name, same type up to the copies
already mapped) back to it; return the mapping and the variables that remain new. -/
def matchCopies (L0 : LocalContext) (new : Array LocalDecl) (gone : LocalDecl → Bool) :
    MetaM (Array Expr × Array Expr × Array LocalDecl) := do
  let mut src : Array Expr := #[]
  let mut dst : Array Expr := #[]
  let mut rest : Array LocalDecl := #[]
  for d in new do
    let ty := (← instantiateMVars d.type).replaceFVars src dst
    let mut cand := none
    for o in L0 do
      if cand.isNone && !o.isImplementationDetail && gone o && o.userName == d.userName &&
          (← instantiateMVars o.type) == ty then
        cand := some o
    match cand with
    | some o => src := src.push d.toExpr; dst := dst.push o.toExpr
    | none => rest := rest.push d
  return (src, dst, rest)

def rngJ (r : Nat × Nat) : Json := Json.arr #[toJson r.1, toJson r.2]

/-- A tactic that only rewrites one hypothesis `h` (`rw … at h`, `simp … at h`, …): `h`'s new type,
stated in the context before the tactic. -/
def atHypOf (src : String) (n : Nodes) (it : Syntax) : IO (Option Json) := do
  let some (a, b) := rangeOf it | return none
  let txt := slice src a b
  if (txt.splitOn " at ").length < 2 then return none
  let some (c, ti) := tacOf n it | return none
  let (some gb, some ga) := (ti.goalsBefore.head?, ti.goalsAfter.head?) | return none
  if ti.goalsBefore.length != ti.goalsAfter.length then return none
  let (some db, some da) := (ti.mctxBefore.findDecl? gb, ti.mctxAfter.findDecl? ga) | return none
  let some tb ← instWith c db.lctx [ti.mctxBefore] db.type | return none
  let some ta ← instWith c da.lctx [ti.mctxAfter] da.type | return none
  if tb != ta then return none
  let new := da.lctx.foldl (init := #[]) fun acc d =>
    if d.isImplementationDetail || db.lctx.contains d.fvarId then acc else acc.push d
  let mc ← try
      ({ c with mctx := ti.mctxAfter } : ContextInfo).runMetaM da.lctx
        (some <$> matchCopies db.lctx new (fun o => !da.lctx.contains o.fvarId))
    catch _ => pure none
  let some (from_, to_, rest) := mc | return none
  let [h] := rest.toList | return none
  if h.userName.hasMacroScopes || h.isLet then return none
  let some hty ← instWith c da.lctx [ti.mctxAfter] h.type | return none
  let hty := hty.replaceFVars from_ to_
  if (collectFVars {} hty).fvarIds.any (!db.lctx.contains ·) then return none
  let some pp ← ppFull { c with mctx := ti.mctxAfter } db.lctx hty | return none
  return some (Json.mkObj [("range", rngJ (a, b)), ("name", h.userName.toString), ("type", pp),
    ("tactic", wordOf src it)])

/-- Strip parentheses. -/
partial def unparen (stx : Syntax) : Syntax :=
  if stx.getKind == ``Lean.Parser.Term.paren then
    match stx[1]? with
    | some t => unparen t
    | none => stx
  else stx

/-- A long term proof `f a₁ … aₙ`: its non-atomic proof arguments, each with its type (stated in
the step's context), to become steps of their own. -/
def termCut (src : String) (n : Nodes) (t : Syntax) : IO (Option Json) := do
  let t := unparen t
  if t.getKind != ``Lean.Parser.Term.app then return none
  let some args := t[1]? | return none
  let mut out : Array Json := #[]
  for arg in args.getArgs do
    let inner := unparen arg
    if inner.isIdent || inner.getKind == ``Lean.Parser.Term.hole || inner.isOfKind `num ||
       inner.getKind == ``Lean.Parser.Term.namedArgument then continue
    let some r := rangeOf arg | continue
    let some ri := rangeOf inner | continue
    let some (c, ti) := n.terms.get? ri <|> n.terms.get? r | continue
    let res ← try
        c.runMetaM ti.lctx do
          let e ← instantiateMVars ti.expr
          if e.hasExprMVar then return none
          let ty ← instantiateMVars (← inferType e)
          if ty.hasExprMVar || !(← isProp ty) then return none
          return some ty
      catch _ => pure none
    let some ty := res | continue
    let some pp ← ppFull c ti.lctx ty | continue
    out := out.push (Json.mkObj [("range", rngJ r), ("text", slice src ri.1 ri.2), ("type", pp)])
  if out.isEmpty then return none
  return some (Json.arr out)

/-- The names an `unfold`/`simp`/`rw`/`simp_rw`/`dsimp`/`field_simp` item mentions: the words after
`unfold`, and the plain identifiers in the `[…]` list of the others (`←` dropped). -/
def openerNames (src : String) (items : Array Syntax) : Array String := Id.run do
  let mut out : Array String := #[]
  for it in items do
    let some (a, b) := rangeOf it | continue
    let t := (slice src a b).splitOn " at " |>.head!
    let w := wordOf src it
    let names : List String :=
      if w == "unfold" || w == "delta" then ((t.splitOn " ").drop 1).filter (· != "")
      else if ["simp", "simp_rw", "rw", "rwa", "dsimp", "simp_all", "field_simp", "norm_num", "nth_rw"].contains w then
        match t.splitOn "[" with
        | _ :: r :: _ => ((r.splitOn "]").head!.splitOn ",").map fun x =>
            String.ofList (((x.replace "←" "").replace "<-" "").toList.filter (fun c => !c.isWhitespace))
        | _ => []
      else []
    for nm in names do
      let ok := !nm.isEmpty && nm.all (fun c => c.isAlphanum || c == '.' || c == '_' || c == '\'' || c.toNat > 127) &&
        !(nm.toList.head!).isDigit
      if ok && !out.contains nm then out := out.push nm
  return out

structure Cfg where
  heartbeats : Nat := 200000
  /-- Blocks (by their source text) not to plan again: their plans failed before. -/
  skip : Std.HashSet String := {}
  /-- At most this many cut points per block (the largest first). -/
  maxCuts : Nat := 4


/-- Plan for one block: its items, the root goal context, and the lemmas of its whole proof. -/
def planBlock (env : Environment) (src : String) (n : Nodes) (gcache : IO.Ref (Std.HashMap Name Bool))
    (cfg : Cfg) (items : Array Syntax) (rootM : List MetavarContext)
    (maxK : Option Nat := none) : IO (Json × String) := do
  let some it0 := items[0]? | return (Json.null, "no items")
  let some (ctx0, ti0) := tacOf n it0 | return (Json.null, "no tactic info")
  let some g0 := ti0.goalsBefore.head? | return (Json.null, "no goal")
  let outer := ti0.goalsBefore.tail
  let some d0 := ti0.mctxBefore.findDecl? g0 | return (Json.null, "no goal decl")
  let L0 := d0.lctx
  let some G ← instWith ctx0 L0 [ti0.mctxBefore] d0.type | return (Json.null, "goal has mvars")
  let ctx := { ctx0 with mctx := ti0.mctxBefore }
  -- lemmas of a (partially assigned) proof of g0
  let lemmasAt (m : MetavarContext) : IO (Array Name) := do
    try
      ({ ctx0 with mctx := m } : ContextInfo).runMetaM L0 do
        -- follow delayed assignments (`intro` leaves one until the whole proof is done)
        let mut todo := #[g0]
        let mut seen : Std.HashSet MVarId := {}
        let mut acc : Array Name := #[]
        while !todo.isEmpty do
          let g := todo.back!
          todo := todo.pop
          if seen.contains g then continue
          seen := seen.insert g
          let v ← instantiateMVars (mkMVar g)
          for l in lemmasOf env v do
            unless acc.contains l do acc := acc.push l
          for mv in (← getMVars v) do
            if let some d ← getDelayedMVarAssignment? mv then todo := todo.push d.mvarIdPending
        return acc.extract 0 30
    catch _ => pure #[]
  -- definitions and rules named by the block's own `unfold`/`simp`/`rw` (they leave no constant in
  -- the proof term when they only unfold), offered to the closing call too
  let extra := openerNames src items
  let mk (tac : String) (ls : Array Name) (hyps : Array String) : String :=
    if tac == "raw" then hyps[0]!
    else if tac == "exact" then s!"exact ⟨{", ".intercalate hyps.toList}⟩"
    else if tac == "simpa" then
      let all := ls.toList.map (fun n => "_root_." ++ n.toString) ++ extra.toList
      s!"simpa{if all.isEmpty then "" else " [" ++ ", ".intercalate all ++ "]"} using {hyps[0]!}"
    else
      let items := ls.toList.map (fun n => "_root_." ++ n.toString) ++ extra.toList ++ hyps.toList
      if items.isEmpty then tac else s!"{tac} [{", ".intercalate items}]"
  -- the first call that closes `goal` (after `intro`), with its lemma list pruned
  let tryCalls (goal : Expr) (intro : String) (cands : List (String × Array Name × Array String)) :
      IO (Option String) := do
    let ok (t : String) : IO Bool := do
      let (b, e) ← closes ctx L0 goal ("(" ++ intro ++ t ++ ")") cfg.heartbeats
      if (← IO.getEnv "PACLIB_CUTS_DEBUG").isSome then
        IO.eprintln s!"[cuts] {b} {intro}{t} :: {e}"
      return b
    for (tac, ls, hyps) in cands do
      if ← ok (mk tac ls hyps) then
        let mut keep := ls
        for l in ls do
          let fewer := keep.filter (· != l)
          if ← ok (mk tac fewer hyps) then keep := fewer
        return some (mk tac keep hyps)
    return none
  -- 1. collapse
  let full ← match rootM.head? with
    | some m => lemmasAt m
    | none => pure #[]
  let fullG ← grindable gcache ctx full
  if let some t ← tryCalls G "" [("grind", fullG, #[]), ("simp", full, #[])] then
    return (Json.mkObj [("collapse", t)], "")
  -- 2. cuts, largest k first
  let m := items.size
  let mut why := "no cut closes"
  let mut k := m - 1
  let mut tried := 0
  while k ≥ 1 && tried < cfg.maxCuts do
    let kk := k
    k := k - 1
    let pre := items.extract 0 kk
    if pre.all (fun s => isIntro (wordOf src s)) then continue
    let rest := items.extract kk m
    if let some mk := maxK then
      if kk > mk then continue
    else if rest.any (fun s => let w := wordOf src s; w == "have" || w == "obtain" || w == "suffices") then continue
    let some (_, tik) := tacOf n items[kk]! | continue
    let cur := tik.goalsBefore.filter (!outer.contains ·)
    let r := cur.length
    let shape :=
      if r == 1 then some "one"
      else if r ≥ 2 && rest.size == r && rest.all isBullet then some "bullets"
      else none
    let some shape := shape | continue
    tried := tried + 1
    -- the goals, ∀-closed over the variables the prefix introduced
    let mut haves : Array Json := #[]
    let mut tys : Array Expr := #[]
    let mut bad := false
    let stateGoal (j : Nat) : IO (Option (Expr × Json)) := do
      let some gj := cur[j]? | return none
      let some dj := tik.mctxBefore.findDecl? gj | return none
      let some tj ← instWith ctx dj.lctx [tik.mctxBefore] dj.type | return none
      let new := dj.lctx.foldl (init := #[]) fun acc d =>
        if d.isImplementationDetail || L0.contains d.fvarId then acc else acc.push d
      let cty ← try
          ({ ctx0 with mctx := tik.mctxBefore } : ContextInfo).runMetaM dj.lctx do
            let (from_, to_, extras) ← matchCopies L0 new (fun o => !dj.lctx.contains o.fvarId)
            if extras.any (fun d => d.isLet || d.userName.hasMacroScopes) then return none
            let e ← mkForallFVars (extras.map (·.toExpr)) tj
            let e := e.replaceFVars from_ to_
            -- only the root context's variables may remain
            if (collectFVars {} e).fvarIds.any (!L0.contains ·) then return none
            return some (e, extras)
        catch _ => pure none
      let some (cty, extras) := cty | return none
      let some pp ← ppFull ctx L0 cty | return none
      -- a statement with an inaccessible name (`isLt✝`) cannot be written back
      if (pp.splitOn "✝").length > 1 then return none
      let body := if shape == "one" && !(rest.size == 1 && isBullet rest[0]!) then
          (match rangeOf rest[0]!, rangeOf rest[rest.size - 1]! with
           | some (a, _), some (_, b) => some (a, b)
           | _, _ => none)
        else
          let inner := seqStx rest[if shape == "one" then 0 else j]!
          match inner[0]? >>= rangeOf, inner[inner.size - 1]? >>= rangeOf with
          | some (a, _), some (_, b) => some (a, b)
          | _, _ => none
      let some body := body | return none
      return some (cty, Json.mkObj [("type", pp), ("intros", Json.arr (extras.map (toJson ·.userName.toString))),
        ("body", rngJ body)])
    for j in [0:r] do
      let res ← stateGoal j
      match res with
      | none => bad := true
      | some (cty, hj) => tys := tys.push cty; haves := haves.push hj
      if bad then break
    if bad then why := s!"cut {kk}: a goal cannot be stated"; continue
    -- the closing call
    let ls ← lemmasAt tik.mctxBefore
    let lsG ← grindable gcache ctx ls
    let hyps := (Array.range r).map (fun j => s!"S{j+1}")
    let goalTy := (tys.zip hyps).foldr (fun (t, h) acc => mkForall (Name.mkSimple h) .default t acc) G
    let intro := "intro " ++ " ".intercalate hyps.toList ++ "; "
    -- a prefix that is one `rw [rules]`: `rwa [rules]` (the new step is in context)
    let rwa? : Option String := match pre with
      | #[it] => match rangeOf it with
        | some (a, b) =>
          let t := slice src a b
          if wordOf src it == "rw" && (t.splitOn " at ").length == 1 then
            -- side goals of `(_ : T)` rules come after the main goal: S2, S3, … replace them in
            -- order and S1 closes the main goal (the owner's decision 3 of 2026-12-18)
            let holes := (t.splitOn "(_ :").length - 1
            if holes == 0 then (if r == 1 then some ("rwa" ++ (t.drop 2).toString) else none)
            else if r == holes + 1 then
              let rec fill (s : String) (i : Nat) (fuel : Nat) : String :=
                match fuel, s.splitOn "(_ :" with
                | 0, _ => s
                | _, [x] => x
                | fuel + 1, x :: rest =>
                  let after := "(_ :".intercalate rest
                  -- skip to the `)` that closes this `(_ : …)`
                  let rec close (cs : List Char) (d : Nat) (acc : List Char) : List Char × List Char :=
                    match cs with
                    | [] => (acc.reverse, [])
                    | c :: cs' =>
                      if c == ')' && d == 0 then (acc.reverse, cs')
                      else close cs' (if c == '(' then d + 1 else if c == ')' then d - 1 else d) (c :: acc)
                  let (_, rest') := close after.toList 0 []
                  x ++ s!"S{i}" ++ fill (String.ofList rest') (i + 1) fuel
                | _, [] => s
              some ("rwa" ++ (fill t 2 holes |>.drop 2).toString)
            else none
          else none
        | none => none
      | _ => none
    -- a prefix that is one case split (`rcases`, `obtain … | …`, `by_cases`, `cases`, …) on one
    -- line: the split stays, each arm closed from the new steps (decision 7 of 2026-12-18)
    let split? : Option String := match pre with
      | #[it] => match rangeOf it with
        | some (a, b) =>
          let t := slice src a b
          if splitWords.contains (wordOf src it) && (t.splitOn "\n").length == 1 && (t.splitOn "<;>").length == 1 then
            some (t ++ " <;> grind [" ++ ", ".intercalate hyps.toList ++ "]")
          else none
        | none => none
      | _ => none
    -- a prefix that is one `refine t` (its `?_` become the new steps) or `apply t`
    let appl? : Option String := match pre with
      | #[it] => match rangeOf it with
        | some (a, b) =>
          let t := slice src a b
          let w := wordOf src it
          if w == "refine" && (t.splitOn "?_").length == r + 1 then
            let parts := (t.drop 6).toString.splitOn "?_"
            -- a goal under binders of the term (`fun x hx => ?_`) is a step over them: applied
            -- to those names in place of its `?_`
            let arg (j : Nat) : String :=
              let names : List String := match haves[j]? with
                | some h => match h.getObjValAs? (List String) "intros" with
                  | .ok ns => ns
                  | .error _ => []
                | none => []
              if names.isEmpty then s!"S{j+1}" else s!"(S{j+1} " ++ " ".intercalate names ++ ")"
            some ("exact" ++ (parts.zip ((List.range r).map arg ++ [""])).foldl
              (fun acc (p, h) => acc ++ p ++ h) "")
          else if w == "apply" && (t.splitOn "\n").length == 1 then
            some ("exact " ++ String.ofList ((t.drop 5).toString.toList.dropWhile Char.isWhitespace) ++ " " ++ " ".intercalate hyps.toList)
          else none
        | none => none
      | _ => none
    -- a prefix `use a, b` (then `constructor`s): `exact ⟨a, b, S1, …⟩`
    let use? : Option String := match pre[0]? with
      | some it =>
        let w := wordOf src it
        if (w == "use" || w == "exists") && (pre.extract 1 pre.size).all (fun s => wordOf src s == "constructor") then
          match rangeOf it with
          | some (a, b) =>
            let args := String.ofList ((slice src a b).drop w.length |>.toString.toList.filter (· != '\n'))
            some ("exact ⟨" ++ (String.ofList (args.toList.dropWhile Char.isWhitespace)) ++ ", " ++ ", ".intercalate hyps.toList ++ "⟩")
          | none => none
        else none
      | none => none
    -- a prefix that is one `simp only [L]` on the goal: `simpa only [L] using S1` (decision 13)
    let simpOnly? : Option String := match pre with
      | #[it] => match rangeOf it with
        | some (a, b) =>
          let t := slice src a b
          if r == 1 && (t.splitOn " at ").length == 1 && (t.splitOn "<;>").length == 1 &&
              (t.startsWith "simp only " || t.startsWith "simp_rw ") then
            let rules := (t.dropWhile (· != '[')).toString
            if rules.startsWith "[" then some (s!"simpa only {rules} using S1") else none
          else none
        | none => none
      | _ => none
    let cands : List (String × Array Name × Array String) :=
      (match use? with | some t => [("raw", #[], #[t])] | none => []) ++
      (if r ≥ 2 then [("exact", #[], hyps)] else []) ++
      [("grind", lsG, #[]), ("simp", ls, #[]), ("simp", ls, hyps)] ++
      (if r == 1 then [("simpa", ls, hyps)] else []) ++
      (match rwa? with | some t => [("raw", #[], #[t])] | none => []) ++
      (match split? with | some t => [("raw", #[], #[t])] | none => []) ++
      (match simpOnly? with | some t => [("raw", #[], #[t])] | none => []) ++
      (match appl? with | some t => [("raw", #[], #[t])] | none => [])
    if let some c ← tryCalls goalTy intro cands then
      return (Json.mkObj [("cut", Json.mkObj [("k", kk), ("shape", shape), ("haves", Json.arr haves),
        ("close", c)])], "")
    why := "no cut closes"
  -- 3. a first tactic that only rewrites a hypothesis becomes a step of its own
  if let some j ← atHypOf src n it0 then
    return (Json.mkObj [("atFirst", j)], "")
  return (Json.null, why)

def run (path : System.FilePath) (module : Name) (opts : Options) (cfg : Cfg) : IO Json := do
  let t0 ← IO.monoMsNow
  let src ← IO.FS.readFile path
  let fm := FileMap.ofString src
  let opts := opts.set `Elab.async false |>.set `maxHeartbeats (400000 : Nat)
  let inputCtx := Parser.mkInputContext src path.toString
  let (header, parserState, messages) ← Parser.parseHeader inputCtx
  let (env, messages) ← processHeader header opts messages inputCtx (trustLevel := 1024)
    (mainModule := module)
  if messages.hasErrors then
    for m in messages.toList do IO.eprintln (← m.toString)
    throw (IO.userError s!"failed to import the header of {path}")
  let cmdState := { Command.mkState env messages opts with infoState := { enabled := true } }
  let mut st : Frontend.State := { commandState := cmdState, parserState, cmdPos := parserState.pos }
  let gcache ← IO.mkRef ({} : Std.HashMap Name Bool)
  let mut blocks : Array Json := #[]
  let mut atHyps : Array Json := #[]
  let mut errs := 0
  repeat
    let envBefore := st.commandState.env
    let (done, st') ← (Frontend.processCommand { inputCtx }).run st
    st := st'
    let envAfter := st.commandState.env
    let newThms := envAfter.constants.map₂.foldl (init := #[]) fun acc n ci =>
      if ci matches .thmInfo _ && !n.isInternal && !envBefore.constants.map₂.contains n then
        acc.push n else acc
    errs := errs + (st.commandState.messages.reportedPlusUnreported.toList.filter
      (·.severity == .error)).length
    if !newThms.isEmpty then
      let nodes ← collectNodes st.commandState.infoState.trees
      let n := indexNodes nodes
      for thm in newThms do
        let some (_, root) := n.roots.get? thm | continue
        let rootM := [root.mctxAfter]
        -- main-chain steps (not inside another step's proof)
        let steps := n.steps.filter fun (_, ti) => ti.stx.getKind != ``Lean.calcTactic
        let proofR : Array (Nat × Nat) := steps.filterMap fun (_, ti) => afterAssign? ti.stx >>= rangeOf
        let mut seen : Std.HashSet Nat := {}
        for (ctx, ti) in steps do
          if ctx.parentDecl? != some thm then continue
          let some r := rangeOf ti.stx | continue
          if seen.contains r.1 then continue
          seen := seen.insert r.1
          if proofR.any (fun p => p.1 ≤ r.1 && r.1 < p.2) then continue
          let some p := afterAssign? ti.stx | continue
          let some pr0 := rangeOf p | continue
          let exactT : Option Syntax :=
            if p.getKind != ``Lean.Parser.Term.byTactic then
              (if pr0.2 - pr0.1 > 100 then some p else none)
            else match seqStx p with
              | #[it] => if wordOf src it == "exact" && !oneCall #[(rangeOf it).map (fun (a, b) => slice src a b) |>.getD ""]
                  then it[1]? else none
              | _ => none
          if let some t := exactT then
            if cfg.skip.contains (slice src r.1 pr0.2) then continue
            if let some j ← termCut src n t then
              blocks := blocks.push (Json.mkObj [("kind", "term"), ("decl", toString thm), ("line", lineOf fm r.1),
                ("start", r.1), ("replace", rngJ pr0), ("plan", Json.mkObj [("termCut", j)]), ("why", ""),
                ("key", slice src r.1 pr0.2),
                ("items", 1)])
            continue
          if p.getKind != ``Lean.Parser.Term.byTactic then continue
          let items := seqStx p
          if oneCall (seqItems src p) then continue
          let some pr := rangeOf p | continue
          if cfg.skip.contains (slice src r.1 pr.2) then continue
          let (j, why) ← planBlock envAfter src n gcache cfg items rootM
          blocks := blocks.push (Json.mkObj [("kind", "step"), ("decl", toString thm), ("line", lineOf fm r.1),
            ("start", r.1), ("replace", rngJ pr), ("plan", j), ("why", why), ("key", slice src r.1 pr.2),
            ("items", items.size)])
        -- the theorem's main chain
        let items := seqStx root.stx
        let words := items.map (wordOf src)
        let lastStep := (Array.range items.size).foldl (fun acc i => if isChainWord words[i]! then some i else acc) none
        let isAt := fun (i : Nat) => match rangeOf items[i]! with
          | some (a, b) => ((slice src a b).splitOn " at ").length ≥ 2
          | none => false
        let firstOther := (Array.range items.size).find? fun i => !isChainWord words[i]! && !isAt i
        let afterLast := lastStep.map (· + 1) |>.getD 0
        -- a goal-changing tactic before the last step starts the tail: cut it before the next step
        -- (the steps then sit in the new step's proof, and hoisting moves them out again)
        let (tailStart, maxK) := match firstOther with
          | some i => if i < afterLast then
              (i, some (((Array.range items.size).find? fun j => j > i && isChainWord words[j]!).getD items.size - i))
            else (afterLast, none)
          | none => (afterLast, none)
        let tail := items.extract tailStart items.size
        if !tail.isEmpty && !(tail.size == 1 && oneCall #[(rangeOf tail[0]!).map (fun (a, b) => slice src a b) |>.getD ""]) then
          match rangeOf tail[0]!, rangeOf tail[tail.size - 1]! with
          | some (a, _), some (_, b) =>
            if cfg.skip.contains (slice src a b) then pure () else
            let (j, why) ← planBlock envAfter src n gcache cfg tail rootM maxK
            blocks := blocks.push (Json.mkObj [("kind", "tail"), ("decl", toString thm), ("line", lineOf fm a),
              ("start", a), ("replace", rngJ (a, b)), ("plan", j), ("why", why), ("items", tail.size),
              ("key", slice src a b)])
          | _, _ => pure ()
        -- hypothesis rewrites in the main chain, before the last step
        for i in [0:tailStart] do
          if isChainWord words[i]! then continue
          if let some j ← atHypOf src n items[i]! then
            atHyps := atHyps.push (j.setObjVal! "decl" (toString thm) |>.setObjVal! "line" (toJson (lineOf fm ((rangeOf items[i]!).map (·.1) |>.getD 0))))
    st := { st with commandState := { st.commandState with infoState := { enabled := true }, messages := {} } }
    if done then break
  return Json.mkObj [("module", toString module), ("elabErrors", errs),
    ("seconds", toJson (Float.ofNat ((← IO.monoMsNow) - t0) / 1000)),
    ("blocks", Json.arr blocks), ("atHyps", Json.arr atHyps)]

end Paclib.Collapse
