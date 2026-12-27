/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.
-/
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Straight-line computations

A circuit builds its output one gate at a time, each gate from values that are already there. Three
things vary between definitions of a circuit, and they are variables here:

* `free`: values that can be used at any time and cost nothing;
* `leaf`: values that a gate can hold on its own;
* `gate a b c`: a gate can make `c` from `a` and `b`.

`StraightLine free leaf gate s f` says that `f` is computed with `s` gates. The two published Lean
proofs of VP ≠ VNP each define this for polynomials, in their own way, and both are examples of it
(`CaseStudies/VPVNP/Links.lean`).

## Main definitions

* `Paclib.StraightLine`

## Proved once

* `StraightLine.imp`: allowing more, in each of the three ways.
* `StraightLine.leaf_of_gate`: leaves can be dropped if a gate can make each of them from free values.
* `StraightLine.map`: a function that carries each kind of value to the same kind carries computations
  to computations.
* `StraightLine.mono`: more gates, if there is some value that a gate can always make.
* `StraightLine.join`: two computations side by side, and one more gate.
-/

namespace Paclib

variable {A B : Type*}

/-- `x` can be used by gate number `k` of the table `v`: it is free, or an earlier gate holds it. -/
def Available (free : A → Prop) {s : ℕ} (v : Fin s → A) (k : ℕ) (x : A) : Prop :=
  free x ∨ ∃ j : Fin s, j.val < k ∧ v j = x

/-- `f` is computed by a table of `s` gates. Each gate holds a `leaf`, or is made by `gate` from two
values that are `free` or held by earlier gates. The output is free or held by a gate. -/
def StraightLine (free leaf : A → Prop) (gate : A → A → A → Prop) (s : ℕ) (f : A) : Prop :=
  ∃ v : Fin s → A, Available free v s f ∧
    ∀ i : Fin s, leaf (v i) ∨ ∃ a b, Available free v i a ∧ Available free v i b ∧ gate a b (v i)

variable {free leaf : A → Prop} {gate : A → A → A → Prop} {s t : ℕ} {f g h : A}

theorem Available.map {free' : B → Prop} (φ : A → B) (hfree : ∀ a, free a → free' (φ a))
    {v : Fin s → A} {k : ℕ} {x : A} (hx : Available free v k x) :
    Available free' (φ ∘ v) k (φ x) :=
  hx.imp (hfree x) fun ⟨j, hj, e⟩ => ⟨j, hj, congrArg φ e⟩

/-- A reindexing of the gates that keeps the order carries available values along. -/
theorem Available.reindex {v : Fin s → A} {w : Fin t → A} {k l : ℕ} {x : A} (e : Fin s → Fin t)
    (hv : ∀ j, w (e j) = v j) (he : ∀ j : Fin s, j.val < k → (e j).val < l) (hx : Available free v k x) :
    Available free w l x :=
  hx.imp id fun ⟨j, hj, h⟩ => ⟨e j, he j hj, (hv j).trans h⟩

namespace StraightLine

/-- A free value needs no gates. -/
theorem of_free (hf : free f) : StraightLine free leaf gate 0 f :=
  ⟨Fin.elim0, .inl hf, fun i => i.elim0⟩

/-- A leaf needs one gate. -/
theorem of_leaf (hf : leaf f) : StraightLine free leaf gate 1 f :=
  ⟨fun _ => f, .inr ⟨0, Nat.one_pos, rfl⟩, fun _ => .inl hf⟩

/-- A function that carries free values, leaves and gates to free values, leaves and gates carries
computations to computations. -/
theorem map {free' leaf' : B → Prop} {gate' : B → B → B → Prop} (φ : A → B)
    (hfree : ∀ a, free a → free' (φ a)) (hleaf : ∀ a, leaf a → leaf' (φ a))
    (hgate : ∀ a b c, gate a b c → gate' (φ a) (φ b) (φ c)) (hf : StraightLine free leaf gate s f) :
    StraightLine free' leaf' gate' s (φ f) := by
  obtain ⟨v, hout, hv⟩ := hf
  show StraightLine free' leaf' gate' s (φ f)
  exact ⟨φ ∘ v, hout.map φ hfree, fun i => (hv i).imp (hleaf _) fun ⟨a, b, ha, hb, h⟩ =>
    ⟨φ a, φ b, ha.map φ hfree, hb.map φ hfree, hgate _ _ _ h⟩⟩

/-- Allowing more free values, more leaves and more gates. -/
theorem imp {free' leaf' : A → Prop} {gate' : A → A → A → Prop} (hfree : ∀ a, free a → free' a)
    (hleaf : ∀ a, leaf a → leaf' a) (hgate : ∀ a b c, gate a b c → gate' a b c)
    (hf : StraightLine free leaf gate s f) : StraightLine free' leaf' gate' s f :=
  hf.map id hfree hleaf hgate

/-- Leaves are not needed when a gate can make each of them from free values. -/
theorem leaf_of_gate (h : ∀ c, leaf c → ∃ a b, free a ∧ free b ∧ gate a b c)
    (hf : StraightLine free leaf gate s f) : StraightLine free (fun _ => False) gate s f := by
  obtain ⟨v, hout, hv⟩ := hf
  have of_leaf (i : Fin s) (hi : leaf (v i)) : ∃ a b, Available free v i a ∧ Available free v i b ∧ gate a b (v i) :=
    (h _ hi).imp fun a ⟨b, ha, hb, e⟩ => ⟨b, .inl ha, .inl hb, e⟩
  have made (i : Fin s) : ∃ a b, Available free v i a ∧ Available free v i b ∧ gate a b (v i) := (hv i).elim (of_leaf i) id
  show StraightLine free (fun _ => False) gate s f
  exact ⟨v, hout, fun i => .inr (made i)⟩

/-- Unused gates can be added if there is a value that a gate can hold whatever came before. -/
theorem mono {d : A} (hd : leaf d ∨ ∃ a b, free a ∧ free b ∧ gate a b d) (hst : s ≤ t)
    (hf : StraightLine free leaf gate s f) : StraightLine free leaf gate t f := by
  obtain ⟨v, hout, hv⟩ := hf
  let w : Fin t → A := fun i => if h : i.val < s then v ⟨i, h⟩ else d
  have old (j : Fin s) : w (j.castLE hst) = v j := dite_eq_left j.isLt
  have lt (i : Fin t) (h : i.val < s) : leaf (w i) ∨ ∃ a b, Available free w i a ∧ Available free w i b ∧ gate a b (w i) := by
    rw [show w i = v ⟨i, h⟩ from old ⟨i, h⟩]
    exact (hv ⟨i, h⟩).imp id fun ⟨a, b, ha, hb, e⟩ =>
      ⟨a, b, ha.reindex _ old fun _ => id, hb.reindex _ old fun _ => id, e⟩
  have ge (i : Fin t) (h : ¬i.val < s) : leaf (w i) ∨ ∃ a b, Available free w i a ∧ Available free w i b ∧ gate a b (w i) := by
    rw [show w i = d from dite_eq_right h]
    exact hd.imp id fun ⟨a, b, ha, hb, e⟩ => ⟨a, b, .inl ha, .inl hb, e⟩
  show StraightLine free leaf gate t f
  exact ⟨w, hout.reindex (Fin.castLE hst) old fun j hj => hj.trans_le hst, fun i => if h : i.val < s then lt i h else ge i h⟩

/-- Two computations side by side, and one more gate on their outputs. -/
theorem join (hf : StraightLine free leaf gate s f) (hg : StraightLine free leaf gate t g)
    (hh : gate f g h) : StraightLine free leaf gate (s + t + 1) h := by
  obtain ⟨v, hv, hv'⟩ := hf
  obtain ⟨w, hw, hw'⟩ := hg
  let u : Fin (s + t + 1) → A := Fin.snoc (Fin.append v w) h
  let Made (i : Fin (s + t + 1)) : Prop := leaf (u i) ∨ ∃ a b, Available free u i a ∧ Available free u i b ∧ gate a b (u i)
  have left (j : Fin s) : u (j.castAdd t).castSucc = v j := by simp [u]
  have right (j : Fin t) : u (j.natAdd s).castSucc = w j := by
    simp only [u, Fin.snoc_castSucc, Fin.append_right]
  have last : u (Fin.last _) = h := by simp [u]
  have made_last : Made (Fin.last _) :=
    .inr ⟨f, g, hv.reindex _ left fun j _ => by simp; omega, hw.reindex _ right fun j _ => by simp, last ▸ hh⟩
  have made_left (i : Fin s) : Made (i.castAdd t).castSucc := by
    simp only [Made, left]
    exact (hv' i).imp id fun ⟨a, b, ha, hb, e⟩ =>
      ⟨a, b, ha.reindex _ left fun j hj => hj, hb.reindex _ left fun j hj => hj, e⟩
  have made_right (i : Fin t) : Made (i.natAdd s).castSucc := by
    simp only [Made, right]
    exact (hw' i).imp id fun ⟨a, b, ha, hb, e⟩ =>
      ⟨a, b, ha.reindex _ right fun j hj => by simpa using hj, hb.reindex _ right fun j hj => by simpa using hj, e⟩
  show StraightLine free leaf gate (s + t + 1) h
  exact ⟨u, .inr ⟨Fin.last _, Nat.lt_succ_self _, last⟩,
    Fin.lastCases made_last (Fin.addCases (motive := fun i => Made i.castSucc) made_left made_right)⟩

end StraightLine

end Paclib
