import Mathlib
import Paclib.Tactic.Gen

/-!
# Examples for the generalizer (docs/generalize.md)

Run by CI with `lake env lean scripts/gen/Examples.lean`. Each `example` states what the general
declaration should say.
-/

namespace Paclib.GenExamples

/-! ## Lemmas: a constant, and the property of it that the proof uses -/

theorem le_of_mem {α : Type*} [Preorder α] {a b x : α} (h : x ∈ Set.Icc a b) : a ≤ b := by
  rw [Set.mem_Icc] at h; exact h.1.trans h.2

generalize_decl le_of_mem_gen := le_of_mem over Set.Icc

example {α : Type*} [Preorder α] (I : α → α → Set α) (hI : ∀ {a b x : α}, x ∈ I a b ↔ a ≤ x ∧ x ≤ b)
    {a b x : α} (h : x ∈ I a b) : a ≤ b :=
  le_of_mem_gen I hI h

/-! ## Lemmas: an operation -/

theorem add_reverse (a b c : ℕ) : a + b + c = c + b + a := by
  rw [Nat.add_comm a b, Nat.add_comm, ← Nat.add_assoc]

generalize_decl add_reverse_gen := add_reverse over (· + · : ℕ → ℕ → ℕ)

example (op : ℕ → ℕ → ℕ) (comm : ∀ a b, op a b = op b a) (assoc : ∀ a b c, op (op a b) c = op a (op b c))
    (a b c : ℕ) : op (op a b) c = op (op c b) a :=
  add_reverse_gen op comm assoc a b c

/-! ## Lemmas: a type, and the weakest classes that the proof can do with -/

theorem sq_add_one_nonneg (x : ℝ) : 0 ≤ x ^ 2 + 1 := by positivity

generalize_decl sq_add_one_nonneg_gen := sq_add_one_nonneg over ℝ

example {R : Type*} [Ring R] [LinearOrder R] [IsStrictOrderedRing R] (x : R) : 0 ≤ x ^ 2 + 1 :=
  sq_add_one_nonneg_gen R x

theorem add_mul_comm {a b c : ℝ} : a * c + b * c = c * (a + b) := by ring

generalize_decl add_mul_comm_gen := add_mul_comm over ℝ

example {R : Type*} [CommSemiring R] {a b c : R} : a * c + b * c = c * (a + b) := add_mul_comm_gen R

/-! ## Definitions: the old one is a value of the new one -/

def double (n : ℕ) : ℕ := n + n

generalize_decl diagonal := double over (op := (· + · : ℕ → ℕ → ℕ))

example (op : ℕ → ℕ → ℕ) (n : ℕ) : diagonal op n = op n n := rfl
example (n : ℕ) : double n = diagonal (· + ·) n := diagonal.eq_old n

-- SPEC §9.2's lead example: `Monotone` with its two orders as variables is `Preserves`
generalize_decl Preserves := Monotone over LE.le

example {α β : Type*} [Preorder α] [Preorder β] (f : α → β) : StrictMono f ↔ Preserves (· < ·) (· < ·) f :=
  Iff.rfl

end Paclib.GenExamples
