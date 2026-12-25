import Mathlib
import Paclib.Tactic.Naming

/-! Examples of `#suggest_name` (docs/naming.md). CI checks that they still give these names. The last
one is a lemma that paclib found in the Euclid–Euler proof (docs/e1), where it is called `e1_2`. -/

variable {α : Type*}

/--
info: Suggested names, best first:
  compl_union  (already used for this statement: Set.compl_union)
  compl_union_eq
  compl_union_eq_compl
  compl_union_apply
  compl_union_eq_compl_inter_compl
-/
#guard_msgs in
#suggest_name (s t : Set α) : (s ∪ t)ᶜ = sᶜ ∩ tᶜ

/--
info: Suggested names, best first:
  add_comm  (already used for this statement: Nat.add_comm)
  add_def
  add_eq_add
  add_eq  (taken: Nat.add_eq)
  add_congr
-/
#guard_msgs in
#suggest_name ∀ a b : ℕ, a + b = b + a

/--
info: Suggested names, best first:
  Continuous.mul  (taken: Continuous.mul)
  Continuous.fun_mul  (taken: Continuous.fun_mul)
  Continuous.continuous
  continuous_mul  (taken: continuous_mul)
  continuous
-/
#guard_msgs in
#suggest_name (f g : ℝ → ℝ) (hf : Continuous f) (hg : Continuous g) : Continuous fun x => f x * g x

/--
info: Suggested names, best first:
  card_eq_zero  (taken: Finset.card_eq_zero)
  card_eq_zero_iff
  card_eq_zero_iff_eq_empty
  card_eq  (taken: Nat.card_eq)
  card_eq_iff
-/
#guard_msgs in
#suggest_name (s : Finset ℕ) : s.card = 0 ↔ s = ∅

/--
info: Suggested names, best first:
  Nat.Prime.odd
  Nat.Prime.odd_of_two_lt
  odd_of_two_lt
  Nat.Prime.two_lt
  odd_of_prime
-/
#guard_msgs in
#suggest_name (p : ℕ) (hp : p.Prime) (h : 2 < p) : Odd p

/--
info: Suggested names, best first:
  ne_zero
  ne_zero_of_ne_zero_of_mem_divisors
  ne_zero_of_mem_divisors  (taken: Nat.ne_zero_of_mem_divisors)
  ne_zero_of_ne_zero
  ne_of_ne_zero_of_mem_divisors
-/
#guard_msgs in
#suggest_name (n : ℕ) (hn : n ≠ 0) : ∀ s ∈ n.divisors, s ≠ 0

/--
info: Suggested names, best first:
  inter_subset  (taken: Set.inter_subset)
  inter_subset_left  (already used for this statement: Set.inter_subset_left)
  inter_subset_right  (taken: Set.inter_subset_right)
  inter_subset_self
  subset_self
-/
#guard_msgs in
#suggest_name Set.inter_subset_left

/--
info: Suggested names, best first:
  mem_divisors_of_divisors_eq_pair_one_of_dvd
  mem_divisors  (taken: Nat.mem_divisors)
  mem_divisors_of_divisors_eq_pair_one
  mem_divisors_of_dvd
  mem_of_divisors_eq_pair_one_of_dvd
-/
#guard_msgs in
#suggest_name ∀ (y1 y2 : ℕ), y2.divisors = {1, y2} → y1 ∣ y2 → y1 ∈ y2.divisors
