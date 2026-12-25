import Lean

/-!
# A1: terms to JSON and back (piece 4)

The files of a cross-file run are elaborated in separate processes (one environment each: a
second import of Mathlib in one process copies it into memory again), so the units a file hands
on to the later files are written as JSON. Terms are written as a table of nodes, each subterm
once, children before parents; free variables keep their ids, and the reader maps them to fresh
ones. Metadata is dropped; a term with metavariables is not written.
-/

namespace Paclib.AU.Ser

open Lean

def nameJ : Name → Json
  | .anonymous => Json.arr #[]
  | n => Json.arr (n.components.toArray.map fun
      | .str _ s => toJson s
      | .num _ k => toJson k
      | .anonymous => Json.null)

def nameOf (j : Json) : Name := Id.run do
  let .arr xs := j | return .anonymous
  let mut n := Name.anonymous
  for x in xs do
    match x with
    | .str s => n := .str n s
    | .num k => n := .num n k.mantissa.toNat
    | _ => pure ()
  return n

partial def levelJ : Level → Option Json
  | .zero => some (toJson "0")
  | .succ l => do return Json.arr #[toJson "S", ← levelJ l]
  | .max a b => do return Json.arr #[toJson "M", ← levelJ a, ← levelJ b]
  | .imax a b => do return Json.arr #[toJson "I", ← levelJ a, ← levelJ b]
  | .param n => some (Json.arr #[toJson "P", nameJ n])
  | .mvar _ => none

partial def levelOf (j : Json) : Level :=
  match j with
  | .arr #[.str "S", l] => .succ (levelOf l)
  | .arr #[.str "M", a, b] => .max (levelOf a) (levelOf b)
  | .arr #[.str "I", a, b] => .imax (levelOf a) (levelOf b)
  | .arr #[.str "P", n] => .param (nameOf n)
  | _ => .zero

def biJ : BinderInfo → Nat
  | .default => 0 | .implicit => 1 | .strictImplicit => 2 | .instImplicit => 3

def biOf : Nat → BinderInfo
  | 1 => .implicit | 2 => .strictImplicit | 3 => .instImplicit | _ => .default

/-- A table of nodes being written. -/
structure W where
  nodes : Array Json := #[]
  idx : Std.HashMap Expr Nat := {}

abbrev WM := StateT W (Except String)

partial def put (e : Expr) : WM Nat := do
  if let some i := (← get).idx[e]? then return i
  let node ← match e with
    | .bvar i => pure (Json.arr #[toJson "b", toJson i])
    | .fvar f => pure (Json.arr #[toJson "f", nameJ f.name])
    | .mvar _ => throw "metavariable"
    | .sort l => match levelJ l with
      | some l => pure (Json.arr #[toJson "s", l])
      | none => throw "level metavariable"
    | .const c ls => do
      let ls ← ls.toArray.mapM fun l => match levelJ l with
        | some l => pure l
        | none => throw "level metavariable"
      pure (Json.arr #[toJson "c", nameJ c, Json.arr ls])
    | .app f a => do pure (Json.arr #[toJson "a", toJson (← put f), toJson (← put a)])
    | .lam n t b bi => do
      pure (Json.arr #[toJson "l", nameJ n, toJson (biJ bi), toJson (← put t), toJson (← put b)])
    | .forallE n t b bi => do
      pure (Json.arr #[toJson "p", nameJ n, toJson (biJ bi), toJson (← put t), toJson (← put b)])
    | .letE n t v b nd => do
      pure (Json.arr #[toJson "z", nameJ n, toJson (← put t), toJson (← put v), toJson (← put b), toJson nd])
    | .lit (.natVal k) => pure (Json.arr #[toJson "n", toJson (toString k)])
    | .lit (.strVal s) => pure (Json.arr #[toJson "t", toJson s])
    | .mdata _ b => return (← put b)
    | .proj s i b => do pure (Json.arr #[toJson "j", nameJ s, toJson i, toJson (← put b)])
  let s ← get
  let i := s.nodes.size
  set { s with nodes := s.nodes.push node, idx := s.idx.insert e i }
  return i

/-- Read a table of nodes; free variables are renamed by `fv`. -/
def readTable (nodes : Array Json) (fv : Name → FVarId) : Array Expr := Id.run do
  let mut out : Array Expr := #[]
  for n in nodes do
    let get (j : Json) : Expr := match j with
      | .num k => out[k.mantissa.toNat]!
      | _ => default
    let e := match n with
      | .arr #[.str "b", .num i] => Expr.bvar i.mantissa.toNat
      | .arr #[.str "f", f] => .fvar (fv (nameOf f))
      | .arr #[.str "s", l] => .sort (levelOf l)
      | .arr #[.str "c", c, .arr ls] => .const (nameOf c) (ls.toList.map levelOf)
      | .arr #[.str "a", f, a] => .app (get f) (get a)
      | .arr #[.str "l", x, .num bi, t, b] => .lam (nameOf x) (get t) (get b) (biOf bi.mantissa.toNat)
      | .arr #[.str "p", x, .num bi, t, b] => .forallE (nameOf x) (get t) (get b) (biOf bi.mantissa.toNat)
      | .arr #[.str "z", x, t, v, b, .bool nd] => .letE (nameOf x) (get t) (get v) (get b) nd
      | .arr #[.str "n", .str k] => .lit (.natVal k.toNat!)
      | .arr #[.str "t", .str s] => .lit (.strVal s)
      | .arr #[.str "j", s, .num i, b] => .proj (nameOf s) i.mantissa.toNat (get b)
      | _ => default
    out := out.push e
  return out

end Paclib.AU.Ser
