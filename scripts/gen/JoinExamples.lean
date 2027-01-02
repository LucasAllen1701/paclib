import Mathlib
import Paclib.Tactic.Gen

/-!
# Examples for `generalize_decl` with several theorems (docs/join.md)

Run by CI with `lake env lean scripts/gen/JoinExamples.lean`. Each `example` states what the common lemma should say, and that both theorems are
cases of it.
-/

namespace Paclib.JoinExamples

/-! ## A numeral: the hypothesis is what the proof uses about it -/

theorem mul_two_nonneg (n : ℕ) : 0 ≤ (n : ℤ) * 2 := by positivity
theorem mul_three_nonneg (n : ℕ) : 0 ≤ (n : ℤ) * 3 := by positivity

generalize_decl mul_pos_nonneg := mul_two_nonneg, mul_three_nonneg

example (k : ℤ) (hk : 0 < k) (n : ℕ) : 0 ≤ (n : ℤ) * k := mul_pos_nonneg k hk n

/-! ## An operation -/

theorem add_reverse (a b c : ℕ) : a + b + c = c + b + a := by
  rw [Nat.add_comm a b, Nat.add_comm, ← Nat.add_assoc]
theorem mul_reverse (a b c : ℕ) : a * b * c = c * b * a := by ring

generalize_decl op_reverse := add_reverse, mul_reverse

example (op : ℕ → ℕ → ℕ) (comm : ∀ a b, op a b = op b a) (assoc : ∀ a b c, op (op a b) c = op a (op b c))
    (a b c : ℕ) : op (op a b) c = op (op c b) a :=
  op_reverse op comm assoc a b c

/-! ## A type -/

theorem nat_mul (n : ℕ) : 2 * (n * 3) = n * 6 := by ring
theorem int_mul (n : ℤ) : 2 * (n * 3) = n * 6 := by ring

generalize_decl semiring_mul := nat_mul, int_mul

example {R : Type*} [CommSemiring R] (n : R) : 2 * (n * 3) = n * 6 := semiring_mul R n

/-! ## A constant, in three theorems -/

theorem card_even (n : ℕ) : ((Finset.range n).filter Even).card ≤ n :=
  (Finset.card_filter_le _ _).trans (Finset.card_range n).le
theorem card_odd (n : ℕ) : ((Finset.range n).filter Odd).card ≤ n :=
  (Finset.card_filter_le _ _).trans (Finset.card_range n).le
theorem card_prime (n : ℕ) : ((Finset.range n).filter Nat.Prime).card ≤ n :=
  (Finset.card_filter_le _ _).trans (Finset.card_range n).le

generalize_decl card_filter := card_even, card_odd, card_prime

example (p : ℕ → Prop) [DecidablePred p] (n : ℕ) : ((Finset.range n).filter p).card ≤ n := card_filter p n

/-! ## One of them covers the other: no new lemma -/

theorem le_of_mem_Icc {α : Type*} [Preorder α] {a b x : α} (h : x ∈ Set.Icc a b) : a ≤ b := by
  rw [Set.mem_Icc] at h; exact h.1.trans h.2
theorem le_of_mem_Ico {α : Type*} [Preorder α] {a b x : α} (h : x ∈ Set.Ico a b) : a ≤ b := by
  rw [Set.mem_Ico] at h; exact h.1.trans h.2.le

/-- info: Paclib.JoinExamples.le_of_mem_Icc covers the others as it is -/
#guard_msgs in
#generalize le_of_mem_Icc, le_of_mem_Ico

/-! ## Both proofs give a general lemma, and neither follows from the other: both are kept -/

theorem dvd_mul_two {n m : ℕ} (h : 2 ∣ n ^ 2) : 2 ∣ n * m := by
  have h1 : 2 ∣ n := Nat.prime_two.dvd_of_dvd_pow h
  exact Dvd.dvd.mul_right h1 m
theorem dvd_mul_three {n m : ℕ} (h : 3 ∣ n ^ 2) : 3 ∣ n * m := by
  have h1 : 3 ∣ n := Nat.prime_three.dvd_of_dvd_pow h
  exact Dvd.dvd.mul_right h1 m

generalize_decl dvd_mul_prime := dvd_mul_two, dvd_mul_three

-- one proof has 2 twice, as the prime and as the exponent, and there both became `p`. The other leaves the exponent
example {p n m : ℕ} (hp : p.Prime) (h : p ∣ n ^ p) : p ∣ n * m := dvd_mul_prime p hp h
example {p n m : ℕ} (hp : p.Prime) (h : p ∣ n ^ 2) : p ∣ n * m := dvd_mul_prime' p hp h

/-! ## What is not kept: the common form would assume what it says -/

theorem two_dvd : 2 ∣ 4 := ⟨2, rfl⟩
theorem three_lt : 3 < 4 := by omega

/-- error: not kept: the proof is one of the new hypotheses. -/
#guard_msgs (error, substring := true) in
generalize_decl no_lemma := two_dvd, three_lt

end Paclib.JoinExamples
