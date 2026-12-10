import Lean

/-!
# The paclib IR

A stripped representation of elaborated proof terms (SPEC §5.2):

* constants by name, de Bruijn-indexed binders, applications, lambdas, `let`/`have`;
* implicit and instance-implicit arguments erased, universe levels erased;
* `OfNat` numerals collapsed to numerals;
* opaque tactic leaves (`tac`) for subproofs produced by decision procedures.

Applications whose head would not be re-elaborated correctly with arguments erased (recursors,
`casesOn`, matchers and anything that takes an explicit `motive`) keep *all* their arguments and
are printed with `@`; this is the `keepAll` flag on `const`.
-/

namespace Paclib

open Lean

/-- How a `Sort` is printed. Universe levels themselves are erased. -/
inductive SortKind where
  | prop
  | type
  | any
  deriving Repr, BEq, Inhabited, ToJson, FromJson

/-- A printing hint on an application, computed from types when the IR is built (M1a). Hints do
not change what the term means, only how it is printed when notation is on. -/
inductive AppHint where
  | none
  /-- Field notation `obj.field rest*`: the explicit argument at `idx` is the object. -/
  | dot (field : Name) (idx : Nat)
  /-- Anonymous constructor notation `⟨args*⟩`. -/
  | anon
  deriving Repr, BEq, Inhabited

inductive IR where
  | bvar (idx : Nat)
  | const (name : Name) (keepAll : Bool)
  /-- Application. With `explicit` the head is printed with `@` and `args` are *all* arguments
  (instance arguments may be `synth`); otherwise `args` are the explicit arguments only. -/
  | app (fn : IR) (args : Array IR) (explicit : Bool := false) (hint : AppHint := .none)
  | lam (name : Name) (bi : BinderInfo) (ty : IR) (body : IR)
  | pi (name : Name) (bi : BinderInfo) (ty : IR) (body : IR)
  | letE (name : Name) (ty : IR) (val : IR) (body : IR) (nondep : Bool)
  | natLit (n : Nat)
  | rawNat (n : Nat)
  | strLit (s : String)
  | sort (k : SortKind)
  /-- An erased instance argument in an `explicit` application, printed `_` and re-synthesized. -/
  | synth
  /-- An opaque tactic leaf, printed back as `by <text>`, or `(by <text> : goal)` when the
  printer is asked to ascribe goals. -/
  | tac (text : String) (goal : IR)
  /-- A tactic written in the source that does not close its goal but leaves exactly one (M1b,
  SPEC §5.2.1): `simp`, `simp at h`, `norm_num at h`, … `body` proves the goal it leaves, under
  `names.size` extra binders for the hypotheses the tactic introduced or replaced (with those
  names). Printed as `by <text>; <tactics for body>`. -/
  | tacStep (text : String) (goal : IR) (names : Array Name) (body : IR)
  /-- `show type from body` (the last step of the `have`/`show` normal form, SPEC §5.3). -/
  | showFrom (type : IR) (body : IR)
  /-- Something the IR cannot represent (a free variable or metavariable). Never round-trips. -/
  | hole (reason : String)
  deriving Repr, BEq, Inhabited

namespace IR

/-- Node count, the IR size measure of SPEC §5.1. -/
partial def size : IR → Nat
  | bvar _ | const .. | natLit _ | rawNat _ | strLit _ | sort _ | tac .. | hole _ | synth => 1
  | app f args _ _ => args.foldl (· + ·.size) (f.size + 1)
  | showFrom t b => 1 + t.size + b.size
  | tacStep _ _ _ b => 1 + b.size
  | lam _ _ t b | pi _ _ t b => 1 + t.size + b.size
  | letE _ t v b _ => 1 + t.size + v.size + b.size

/-- Does `e` mention the de Bruijn index `i` (relative to `e`'s own top level)? -/
partial def hasLooseBVar (e : IR) (i : Nat) : Bool :=
  match e with
  | bvar j => i == j
  | app f args _ _ => f.hasLooseBVar i || args.any (·.hasLooseBVar i)
  | showFrom t b => t.hasLooseBVar i || b.hasLooseBVar i
  | tacStep _ g ns b => g.hasLooseBVar i || b.hasLooseBVar (i + ns.size)
  | lam _ _ t b | pi _ _ t b => t.hasLooseBVar i || b.hasLooseBVar (i + 1)
  | letE _ t v b _ => t.hasLooseBVar i || v.hasLooseBVar i || b.hasLooseBVar (i + 1)
  | _ => false

partial def countTac : IR → Nat
  | tac .. => 1
  | app f args _ _ => args.foldl (· + ·.countTac) f.countTac
  | showFrom t b => t.countTac + b.countTac
  | tacStep _ _ _ b => 1 + b.countTac
  | lam _ _ t b | pi _ _ t b => t.countTac + b.countTac
  | letE _ t v b _ => t.countTac + v.countTac + b.countTac
  | _ => 0

partial def countHoles : IR → Nat
  | hole _ => 1
  | app f args _ _ => args.foldl (· + ·.countHoles) f.countHoles
  | showFrom t b => t.countHoles + b.countHoles
  | tacStep _ g _ b => g.countHoles + b.countHoles
  | lam _ _ t b | pi _ _ t b => t.countHoles + b.countHoles
  | letE _ t v b _ => t.countHoles + v.countHoles + b.countHoles
  | _ => 0

private def biStr : BinderInfo → String
  | .default => "d" | .implicit => "i" | .strictImplicit => "s" | .instImplicit => "c"

/-- Compact s-expression JSON, suitable as Stitch input after a thin conversion. -/
partial def toJson : IR → Json
  | bvar i => Json.arr #[Json.str "var", i]
  | const n k => Json.arr #[Json.str (if k then "const@" else "const"), Json.str (toString n)]
  | app f args e _ => Json.arr (#[Json.str (if e then "app@" else "app"), f.toJson] ++ args.map toJson)
  | showFrom t b => Json.arr #[Json.str "show", t.toJson, b.toJson]
  | tacStep t g ns b => Json.arr #[Json.str "tacstep", t, g.toJson, Lean.toJson (ns.map toString), b.toJson]
  | synth => Json.str "_"
  | lam n bi t b => Json.arr #[Json.str "lam", toString n, biStr bi, t.toJson, b.toJson]
  | pi n bi t b => Json.arr #[Json.str "pi", toString n, biStr bi, t.toJson, b.toJson]
  | letE n t v b nd => Json.arr #[if nd then "have" else "let", toString n, t.toJson, v.toJson, b.toJson]
  | natLit n => Json.arr #[Json.str "nat", n]
  | rawNat n => Json.arr #[Json.str "rawnat", n]
  | strLit s => Json.arr #[Json.str "str", s]
  | sort k => Json.arr #[Json.str "sort", Lean.toJson k]
  | tac t g => Json.arr #[Json.str "tac", t, g.toJson]
  | hole r => Json.arr #[Json.str "hole", r]

end IR

end Paclib
