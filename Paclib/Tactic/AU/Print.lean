import Paclib.Tactic.AU.Units

/-!
# A1, the antiunifier: printing lemmas and their uses (piece 2)

A found lemma goes into the file as source text, and each instance is rewritten to apply it, so
both the statement and the instances' arguments are printed in source form, each in the scope it
will be read in: the statement in an empty local context under the namespace and `open`s of the
declaration it is inserted before; an instance's arguments in the local context of the instance
(the binders in scope at the unit, `AUnit.scope`). Text is accepted only if it elaborates back to
the same term (as `Census.ppPaste`, whose ladder of printing options this follows).

Names (SPEC A1, decision 6) are Mathlib-style, read off the conclusion's head constants:
`σ 1 (2 ^ x) = …` gives `sigma_one_pow`.
-/

namespace Paclib.AU

open Lean Meta Elab

/-- The namespace and `open`s a declaration was elaborated under. -/
abbrev DeclScope := Name × List OpenDecl

def withScope {α : Type} (sc : DeclScope) (k : MetaM α) : MetaM α :=
  withTheReader Core.Context (fun c => { c with currNamespace := sc.1, openDecls := sc.2 }) k

/-- The local context with only the given free variables of `lctx`, in order. -/
def subLCtx (lctx : LocalContext) (fvs : Array FVarId) : LocalContext := Id.run do
  let mut out : LocalContext := {}
  for f in fvs do
    if let some d := lctx.find? f then
      out := match d with
        | .cdecl _ id n t bi k => out.mkLocalDecl id n t bi k
        | .ldecl _ id n t v nd k => out.mkLetDecl id n t v nd k
  return out

/-- Does the text elaborate, in the current context, to `e` (as a type when `asType`)? -/
def elabsTo (s : String) (e : Expr) (asType : Bool) : MetaM Bool := withoutModifyingState do
  match Parser.runParserCategory (← getEnv) `term s with
  | .error _ => return false
  | .ok stx =>
    tryCatchRuntimeEx (withTheReader Core.Context (fun c => { c with maxHeartbeats := 20000 * 1000 })
      (withCurrHeartbeats do
        -- universe parameters (`Type u_1` from `Type*`) are in scope, as in the declaration
        let lvls := (collectLevelParams {} e).params.toList
        let e' ← (Term.withLevelNames lvls do
          let x ← if asType then Term.elabType stx
            else Term.elabTerm stx (some (← inferType e))
          Term.synthesizeSyntheticMVarsNoPostponing
          instantiateMVars x).run'
        if e'.hasExprMVar then return false
        isDefEq e' e))
      (fun _ => pure false)

/-- Names of auxiliary declarations, which do not exist when the text is elaborated again. -/
def hasAux (t : String) : Bool :=
  ["._proof_", "._simp_", "._auxLemma", "._unary", "_private.", "._closed", "✝", "_hyg"].any
    (fun a => (t.splitOn a).length > 1)

/-- Auxiliary proof constants (`winningStrategy_play_one._proof_1`) replaced by `rep`: a proof
elaborates back to any proof of the same statement. -/
def replaceAuxProofs (t rep : String) : String := Id.run do
  let parts := t.splitOn "._proof_"
  if parts.length ≤ 1 then return t
  let idChar (c : Char) : Bool := c.isAlphanum || c == '_' || c == '.' || c == '\'' ||
    (c.toNat > 127 && !(" ()[]{}⟨⟩,".toList.contains c))
  let mut out := ""
  let mut i := 0
  for p in parts do
    let mut cur := p
    if i > 0 then
      -- drop the digits of the suffix
      cur := String.ofList (cur.toList.dropWhile Char.isDigit)
    if i + 1 < parts.length then
      -- drop the identifier before `._proof_`
      let cs := cur.toList.reverse
      let kept := (cs.dropWhile idChar).reverse
      out := out ++ String.ofList kept ++ rep
    else
      out := out ++ cur
    i := i + 1
  return out

/-- Source text for `e` in the current local context that elaborates back to it, trying the
printing options of `Census.ppPaste` in turn. -/
def ppSrc (e : Expr) (asType : Bool := false) (maxLen : Nat := 1500) (proofsShown := false) :
    MetaM (Option String) := do
  let e ← instantiateMVars e
  if e.hasMVar || ProofAU.esize e 3001 > 3000 then return none
  let big := ProofAU.esize e 2501 > 2500
  let render (f : Options → Options) : MetaM (Option String) := do
    try
      let full ← withOptions (fun o => f (o.setBool `pp.proofs true)) do
        return (← ppExpr e).pretty 100000
      let el ← withOptions (fun o => f (o.setBool `pp.proofs false)) do
        return (← ppExpr e).pretty 100000
      -- a proof is printed whole: any proof elaborates back to an elided one
      let t := if proofsShown then full
        else if !hasAux full && full.length ≤ el.length + 60 then full else el.replace "⋯" "(by grind)"
      let t := replaceAuxProofs t "(by grind)"
      let t := " ".intercalate (t.splitOn "\n" |>.map (fun l => l.trimAscii.toString))
      return if hasAux t || t.length > maxLen then none else some t
    catch _ => return none
  -- elided proofs that `grind` does not prove (`⟨↑(m r) - 1, ⋯⟩ : Fin (N + 1)`) are tried with
  -- other closing tactics
  let others : List String := ["(by omega)", "(by simp_all)", "(by first | omega | simp_all | grind)"]
  let opts : List (Options → Options) := [id,
    fun o => o.setBool `pp.coercions false,
    fun o => o.setBool `pp.funBinderTypes true,
    fun o => o.setBool `pp.numericTypes true,
    fun o => ((o.setBool `pp.numericTypes true).setBool `pp.funBinderTypes true).setBool `pp.piBinderTypes true,
    -- `{i | p i}.card` is read as the cardinality of a `Set`
    fun o => o.setBool `pp.fieldNotation false,
    fun o => if big then o else o.setBool `pp.analyze true,
    fun o => if big then o else (o.setBool `pp.analyze true).setBool `pp.numericTypes true]
  let mut tried : Array String := #[]
  for f in opts do
    if let some t ← render f then
      if tried.contains t then continue
      tried := tried.push t
      if ← elabsTo t e asType then return some t
  for t in tried do
    if (t.splitOn "(by grind)").length > 1 then
      for o in others do
        let t' := t.replace "(by grind)" o
        if ← elabsTo t' e asType then return some t'
  return none

/-- An argument in an application: parenthesised unless it is one token. -/
def paren (s : String) : String :=
  if s.any (fun c => c == ' ' || c == '\n') && !(s.startsWith "(" && s.endsWith ")") then s!"({s})" else s

/-! ## Names -/

def snake (s : String) : String := Id.run do
  let mut out := ""
  let cs := s.toList
  for i in [0:cs.length] do
    let c := cs[i]!
    if c.isUpper then
      if i > 0 && !(cs[i-1]!.isUpper) && cs[i-1]! != '_' then out := out.push '_'
      out := out.push c.toLower
    else out := out.push c
  return out

/-- The word for a head constant: its last component, snake case (`HPow.hPow` gives `pow`,
`ArithmeticFunction.sigma` gives `sigma`, `Finset.card` gives `card`). -/
def word (c : Name) : String :=
  match c with
  | ``HPow.hPow => "pow" | ``HMul.hMul => "mul" | ``HAdd.hAdd => "add" | ``HSub.hSub => "sub"
  | ``HDiv.hDiv => "div" | ``HMod.hMod => "mod" | ``Neg.neg => "neg" | ``Inv.inv => "inv"
  | ``Dvd.dvd => "dvd" | ``LE.le => "le" | ``LT.lt => "lt" | ``Eq => "eq" | ``Ne => "ne"
  | ``Membership.mem => "mem" | ``HasSubset.Subset => "subset" | `Finset.sum => "sum"
  | `Finset.prod => "prod" | ``Not => "not" | ``And => "and" | ``Or => "or" | ``Iff => "iff"
  | `Nat.cast => "cast" | `Int.cast => "cast" | ``OfNat.ofNat => "ofNat"
  | _ => match c with
    | .str _ s => snake s
    | _ => "x"

def infixOps : List Name :=
  [``HPow.hPow, ``HMul.hMul, ``HAdd.hAdd, ``HSub.hSub, ``HDiv.hDiv, ``HMod.hMod, ``Dvd.dvd,
   ``LE.le, ``LT.lt, ``Membership.mem, ``HasSubset.Subset, ``Ne]

/-- Words for `e`: its head and the heads of its explicit arguments, preorder, `d` levels deep. -/
partial def words (env : Environment) (e : Expr) (d : Nat) : List String :=
  let e := e.consumeMData
  if d == 0 then [] else
  match e with
  | .lit (.natVal n) => [match n with | 0 => "zero" | 1 => "one" | 2 => "two" | _ => toString n]
  -- a predicate reads as its body (`{b ∈ S | b.dir ≠ x}.card` is `card_filter_ne`)
  | .lam _ _ b _ => words env b d
  | _ =>
  match e.getAppFn.consumeMData with
  | .const c _ =>
    let xs := e.getAppArgs
    let mask := Census.explicitMask env c xs.size
    let args := (List.range xs.size).filter (fun i => mask[i]!) |>.map (xs[·]!)
    if c == ``OfNat.ofNat && xs.size ≥ 2 then words env xs[1]! d
    -- a function applied through a coercion reads as the function: `σ 1 n` is `sigma_one`
    else if c == `DFunLike.coe || c == `Nat.cast || c == `Int.cast then
      args.flatMap fun x => words env x d
    -- infix operators read left to right, as in Mathlib (`two_pow`, `pow_mul`)
    else if infixOps.contains c && args.length == 2 then
      words env args[0]! (d - 1) ++ [word c] ++ words env args[1]! (d - 1)
    else [word c] ++ (args.flatMap fun x => words env x (d - 1))
  | _ => []

/-- A Mathlib-style name for a statement: the words of its conclusion (the left side of an
equation; `a_le_b` for an order relation), at most five. -/
def nameFor (env : Environment) (stmt : Expr) : String :=
  let c := conclusion stmt
  let c := if c.isAppOfArity ``Not 1 then c.appArg! else c
  let ws := if c.isAppOfArity ``Eq 3 then
      let l := words env c.appFn!.appArg! 3
      if l.isEmpty then "eq" :: words env c.appArg! 3 else l
    else if c.isAppOfArity ``LE.le 4 || c.isAppOfArity ``LT.lt 4 || c.isAppOfArity ``Iff 2 ||
        c.isAppOfArity ``Dvd.dvd 4 || c.isAppOfArity ``Ne 3 then
      let n := c.getAppNumArgs
      words env (c.getArg! (n - 2)) 2 ++ [word c.getAppFn.constName!] ++ words env (c.getArg! (n - 1)) 2
    else words env c 3
  let ws := ws.filter (· != "")
  let ws := ws.take 5
  -- consecutive repeats (`card_card`) read badly
  let ws := ws.foldl (fun acc w => if acc.getLast? == some w then acc else acc ++ [w]) []
  if ws.isEmpty then "au_lemma" else "_".intercalate ws

end Paclib.AU
