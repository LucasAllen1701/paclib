/-!
# Toy corpus: natural numbers

Repetitive induction proofs, `omega` and `simp` leaves, and `calc`-free rewriting chains.
Core Lean only.
-/

namespace Toy.Nat

theorem zero_add' (n : Nat) : 0 + n = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.add_succ, ih]
theorem succ_add' (m n : Nat) : Nat.succ m + n = Nat.succ (m + n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.add_succ, ih, Nat.add_succ]
theorem add_comm' (m n : Nat) : m + n = n + m := by
  induction n with
  | zero => rw [Nat.add_zero, zero_add']
  | succ n ih => rw [Nat.add_succ, ih, succ_add']
theorem add_assoc' (a b c : Nat) : a + b + c = a + (b + c) := by
  induction c with
  | zero => rfl
  | succ c ih => rw [Nat.add_succ, Nat.add_succ, Nat.add_succ, ih]
theorem add_left_comm' (a b c : Nat) : a + (b + c) = b + (a + c) := by
  rw [← add_assoc', add_comm' a b, add_assoc']
theorem add_right_comm' (a b c : Nat) : a + b + c = a + c + b := by
  rw [add_assoc', add_comm' b c, ← add_assoc']
theorem mul_zero' (n : Nat) : n * 0 = 0 := rfl
theorem zero_mul' (n : Nat) : 0 * n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.mul_succ, ih]
theorem mul_one' (n : Nat) : n * 1 = n := by
  rw [Nat.mul_succ, mul_zero', Nat.zero_add]
theorem one_mul' (n : Nat) : 1 * n = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.mul_succ, ih]
theorem two_mul' (n : Nat) : 2 * n = n + n := by omega
theorem mul_two' (n : Nat) : n * 2 = n + n := by omega
theorem add_sub_cancel' (a b : Nat) : a + b - b = a := by omega
theorem sub_add_cancel' (a b : Nat) (h : b ≤ a) : a - b + b = a := by omega
theorem le_add_right' (a b : Nat) : a ≤ a + b := by omega
theorem le_add_left' (a b : Nat) : a ≤ b + a := by omega
theorem lt_succ_self' (n : Nat) : n < n + 1 := by omega
theorem le_trans' {a b c : Nat} (h₁ : a ≤ b) (h₂ : b ≤ c) : a ≤ c := by omega
theorem lt_of_lt_of_le' {a b c : Nat} (h₁ : a < b) (h₂ : b ≤ c) : a < c := by omega
theorem lt_of_le_of_lt' {a b c : Nat} (h₁ : a ≤ b) (h₂ : b < c) : a < c := by omega
theorem le_antisymm' {a b : Nat} (h₁ : a ≤ b) (h₂ : b ≤ a) : a = b := by omega
theorem add_le_add' {a b c d : Nat} (h₁ : a ≤ b) (h₂ : c ≤ d) : a + c ≤ b + d := by omega
theorem add_lt_add' {a b c d : Nat} (h₁ : a < b) (h₂ : c < d) : a + c < b + d := by omega
theorem succ_le_of_lt' {a b : Nat} (h : a < b) : a + 1 ≤ b := h
theorem pos_of_ne_zero' {n : Nat} (h : n ≠ 0) : 0 < n := by omega
theorem double_le (n : Nat) : n ≤ 2 * n := by omega
theorem max_comm' (a b : Nat) : max a b = max b a := Nat.max_comm a b
theorem min_comm' (a b : Nat) : min a b = min b a := Nat.min_comm a b
theorem min_le_max' (a b : Nat) : min a b ≤ max a b := by omega
theorem add_zero_zero_add (n : Nat) : n + 0 = 0 + n := by simp
theorem succ_ne_zero' (n : Nat) : n + 1 ≠ 0 := by simp
theorem mul_comm_two (a b : Nat) : a * b * 2 = 2 * (b * a) := by
  rw [Nat.mul_comm a b, Nat.mul_comm]
theorem add_mul_two (a b : Nat) : (a + b) * 2 = a * 2 + b * 2 := Nat.add_mul a b 2
theorem sum_four (a b c d : Nat) : a + b + (c + d) = a + c + (b + d) := by omega
theorem eq_of_add_eq_add_left' {a b c : Nat} (h : a + b = a + c) : b = c := by omega
theorem eq_of_add_eq_add_right' {a b c : Nat} (h : a + c = b + c) : a = b := by omega
theorem even_double (n : Nat) : (2 * n) % 2 = 0 := by omega
theorem odd_double_succ (n : Nat) : (2 * n + 1) % 2 = 1 := by omega

/-- The sum `0 + 1 + ⋯ + (n-1)`. -/
def sumTo : Nat → Nat
  | 0 => 0
  | n + 1 => sumTo n + n

theorem sumTo_zero : sumTo 0 = 0 := rfl
theorem sumTo_succ (n : Nat) : sumTo (n + 1) = sumTo n + n := rfl
theorem two_mul_sumTo (n : Nat) : 2 * sumTo n + n = n * n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h : (n + 1) * (n + 1) = n * n + 2 * n + 1 := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]; omega
    rw [sumTo_succ, h]
    omega
theorem sumTo_le (n : Nat) : sumTo n ≤ n * n := by
  have := two_mul_sumTo n
  omega
theorem sumTo_mono {m n : Nat} (h : m ≤ n) : sumTo m ≤ sumTo n := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [sumTo_succ]; omega

end Toy.Nat
