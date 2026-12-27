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

theorem Available.comp {free' : B → Prop} (φ : A → B) (hfree : ∀ a, free a → free' (φ a))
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
theorem straightLine_zero (hf : free f) : StraightLine free leaf gate 0 f :=
  ⟨Fin.elim0, .inl hf, fun i => i.elim0⟩

/-- A leaf needs one gate. -/
theorem straightLine_one (hf : leaf f) : StraightLine free leaf gate 1 f :=
  ⟨fun _ => f, .inr ⟨0, Nat.one_pos, rfl⟩, fun _ => .inl hf⟩

/-- A function that carries free values, leaves and gates to free values, leaves and gates carries
computations to computations. -/
theorem map {free' leaf' : B → Prop} {gate' : B → B → B → Prop} (φ : A → B)
    (hfree : ∀ a, free a → free' (φ a)) (hleaf : ∀ a, leaf a → leaf' (φ a))
    (hgate : ∀ a b c, gate a b c → gate' (φ a) (φ b) (φ c)) (hf : StraightLine free leaf gate s f) :
    StraightLine free' leaf' gate' s (φ f) := by
  have made (v : Fin s → A) (i : Fin s)
      (hv : leaf (v i) ∨ ∃ a b, Available free v i a ∧ Available free v i b ∧ gate a b (v i)) :
      leaf' (φ (v i)) ∨ ∃ a b, Available free' (φ ∘ v) i a ∧ Available free' (φ ∘ v) i b ∧ gate' a b (φ (v i)) :=
    hv.imp (hleaf _) fun ⟨a, b, ha, hb, h⟩ => ⟨φ a, φ b, ha.comp φ hfree, hb.comp φ hfree, hgate _ _ _ h⟩
  show StraightLine free' leaf' gate' s (φ f)
  obtain ⟨v, hout, hv⟩ := hf
  exact ⟨φ ∘ v, hout.comp φ hfree, fun i => made v i (hv i)⟩

/-- Allowing more free values, more leaves and more gates. -/
theorem imp {free' leaf' : A → Prop} {gate' : A → A → A → Prop} (hfree : ∀ a, free a → free' a)
    (hleaf : ∀ a, leaf a → leaf' a) (hgate : ∀ a b c, gate a b c → gate' a b c)
    (hf : StraightLine free leaf gate s f) : StraightLine free' leaf' gate' s f :=
  hf.map id hfree hleaf hgate

/-- Leaves are not needed when a gate can make each of them from free values. -/
theorem leaf_of_gate (h : ∀ c, leaf c → ∃ a b, free a ∧ free b ∧ gate a b c)
    (hf : StraightLine free leaf gate s f) : StraightLine free (fun _ => False) gate s f := by
  have of_leaf (v : Fin s → A) (i : Fin s) (hi : leaf (v i)) :
      ∃ a b, Available free v i a ∧ Available free v i b ∧ gate a b (v i) :=
    (h _ hi).imp fun a ⟨b, ha, hb, e⟩ => ⟨b, .inl ha, .inl hb, e⟩
  have made (v : Fin s → A) (i : Fin s)
      (hv : leaf (v i) ∨ ∃ a b, Available free v i a ∧ Available free v i b ∧ gate a b (v i)) :
      ∃ a b, Available free v i a ∧ Available free v i b ∧ gate a b (v i) := hv.elim (of_leaf v i) id
  show StraightLine free (fun _ => False) gate s f
  obtain ⟨v, hout, hv⟩ := hf
  exact ⟨v, hout, fun i => .inr (made v i (hv i))⟩

/-- Unused gates can be added if there is a value that a gate can hold whatever came before. -/
theorem mono {d : A} (hd : leaf d ∨ ∃ a b, free a ∧ free b ∧ gate a b d) (hst : s ≤ t)
    (hf : StraightLine free leaf gate s f) : StraightLine free leaf gate t f := by
  let w (v : Fin s → A) : Fin t → A := fun i => if h : i.val < s then v ⟨i, h⟩ else d
  have h_castLE_eq (v : Fin s → A) (j : Fin s) : w v (j.castLE hst) = v j := dite_eq_left j.isLt
  have lt (v : Fin s → A) (hv : ∀ i : Fin s, leaf (v i) ∨ ∃ a b, Available free v i a ∧ Available free v i b ∧ gate a b (v i))
      (i : Fin t) (h : i.val < s) :
      leaf (w v i) ∨ ∃ a b, Available free (w v) i a ∧ Available free (w v) i b ∧ gate a b (w v i) := by
    rw [show w v i = v ⟨i, h⟩ from h_castLE_eq v ⟨i, h⟩]
    exact (hv ⟨i, h⟩).imp id fun ⟨a, b, ha, hb, e⟩ =>
      ⟨a, b, ha.reindex _ (h_castLE_eq v) fun _ => id, hb.reindex _ (h_castLE_eq v) fun _ => id, e⟩
  have ge (v : Fin s → A) (i : Fin t) (h : ¬i.val < s) :
      leaf (w v i) ∨ ∃ a b, Available free (w v) i a ∧ Available free (w v) i b ∧ gate a b (w v i) := by
    rw [show w v i = d from dite_eq_right h]
    exact hd.imp id fun ⟨a, b, ha, hb, e⟩ => ⟨a, b, .inl ha, .inl hb, e⟩
  show StraightLine free leaf gate t f
  obtain ⟨v, hout, hv⟩ := hf
  exact ⟨w v, hout.reindex (Fin.castLE hst) (h_castLE_eq v) fun j hj => hj.trans_le hst,
    fun i => if h : i.val < s then lt v hv i h else ge v i h⟩

/-- Two computations side by side, and one more gate on their outputs. -/
theorem join (hf : StraightLine free leaf gate s f) (hg : StraightLine free leaf gate t g)
    (hh : gate f g h) : StraightLine free leaf gate (s + t + 1) h := by
  let u (v : Fin s → A) (w : Fin t → A) : Fin (s + t + 1) → A := Fin.snoc (Fin.append v w) h
  let Made {n : ℕ} (x : Fin n → A) (i : Fin n) : Prop :=
    leaf (x i) ∨ ∃ a b, Available free x i a ∧ Available free x i b ∧ gate a b (x i)
  have h_castSucc_castAdd (v : Fin s → A) (w : Fin t → A) (j : Fin s) : u v w (j.castAdd t).castSucc = v j := by simp [u]
  have h_castSucc_natAdd (v : Fin s → A) (w : Fin t → A) (j : Fin t) : u v w (j.natAdd s).castSucc = w j := by
    simp only [u, Fin.snoc_castSucc, Fin.append_right]
  have h_last_add (v : Fin s → A) (w : Fin t → A) : u v w (Fin.last _) = h := by simp [u]
  have made_last (v : Fin s → A) (w : Fin t → A) (hv : Available free v s f) (hw : Available free w t g) :
      Made (u v w) (Fin.last _) :=
    .inr ⟨f, g, hv.reindex _ (h_castSucc_castAdd v w) fun j _ => by simp; omega, hw.reindex _ (h_castSucc_natAdd v w) fun j _ => by simp,
      (h_last_add v w).symm ▸ hh⟩
  have made_left (v : Fin s → A) (w : Fin t → A) (i : Fin s) (hv : Made v i) : Made (u v w) (i.castAdd t).castSucc := by
    simp only [Made, h_castSucc_castAdd]
    exact hv.imp id fun ⟨a, b, ha, hb, e⟩ =>
      ⟨a, b, ha.reindex _ (h_castSucc_castAdd v w) fun j hj => hj, hb.reindex _ (h_castSucc_castAdd v w) fun j hj => hj, e⟩
  have made_right (v : Fin s → A) (w : Fin t → A) (i : Fin t) (hw : Made w i) : Made (u v w) (i.natAdd s).castSucc := by
    simp only [Made, h_castSucc_natAdd]
    exact hw.imp id fun ⟨a, b, ha, hb, e⟩ =>
      ⟨a, b, ha.reindex _ (h_castSucc_natAdd v w) fun j hj => by simpa using hj, hb.reindex _ (h_castSucc_natAdd v w) fun j hj => by simpa using hj, e⟩
  show StraightLine free leaf gate (s + t + 1) h
  obtain ⟨v, hv, hv'⟩ := hf
  obtain ⟨w, hw, hw'⟩ := hg
  exact ⟨u v w, .inr ⟨Fin.last _, Nat.lt_succ_self _, h_last_add v w⟩,
    Fin.lastCases (made_last v w hv hw) (Fin.addCases (motive := fun i => Made (u v w) i.castSucc)
      (fun i => made_left v w i (hv' i)) fun i => made_right v w i (hw' i))⟩

end StraightLine

end Paclib
