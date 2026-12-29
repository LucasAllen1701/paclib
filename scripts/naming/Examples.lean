import Mathlib
import Paclib.Tactic.Naming

/-! Examples of `#suggest_name` (docs/naming.md). CI checks that they still give these names. The last
one is a lemma that paclib found in the Euclid–Euler proof (docs/e1), where it is called `e1_2`. -/

variable {α : Type*}

/--
info: Suggested names, best first:
  compl_union  (already used for this statement: Set.compl_union)
  compl_union_eq
  compl_union_apply
  compl_union_eq_compl
  compl_union_eq_compl_inter
-/
#guard_msgs in
#suggest_name (s t : Set α) : (s ∪ t)ᶜ = sᶜ ∩ tᶜ

/--
info: Suggested names, best first:
  add_comm  (already used for this statement: Nat.add_comm)
  add_eq_add
  add_eq  (taken: Nat.add_eq)
  add_congr
  add_apply  (taken: add_apply)
-/
#guard_msgs in
#suggest_name ∀ a b : ℕ, a + b = b + a

/--
info: Suggested names, best first:
  Continuous.mul  (taken: Continuous.mul)
  Continuous.fun_mul  (taken: Continuous.fun_mul)
  continuous_mul  (taken: continuous_mul)
  Continuous.mul_of_continuous
  mul_continuous
-/
#guard_msgs in
#suggest_name (f g : ℝ → ℝ) (hf : Continuous f) (hg : Continuous g) : Continuous fun x => f x * g x

/--
info: Suggested names, best first:
  card_eq_zero  (taken: Finset.card_eq_zero)
  card_eq_zero_iff
  card_eq_zero_iff_eq_empty
  card_eq_iff
  card_eq_zero_iff_eq
-/
#guard_msgs in
#suggest_name (s : Finset ℕ) : s.card = 0 ↔ s = ∅

/--
info: Suggested names, best first:
  Nat.Prime.odd
  Nat.Prime.odd_of_two_lt
  odd_of_prime
  odd
  odd_of_prime_of_two_lt
-/
#guard_msgs in
#suggest_name (p : ℕ) (hp : p.Prime) (h : 2 < p) : Odd p

/--
info: Suggested names, best first:
  ne_zero_of_ne_zero_of_mem_divisors
  ne_zero_of_mem_divisors  (taken: Nat.ne_zero_of_mem_divisors)
  ne_zero
  ne_zero_of_ne_zero
  ne_of_mem_divisors
-/
#guard_msgs in
#suggest_name (n : ℕ) (hn : n ≠ 0) : ∀ s ∈ n.divisors, s ≠ 0

/--
info: Suggested names, best first:
  inter_subset_left  (already used for this statement: Set.inter_subset_left)
  inter_subset  (taken: Set.inter_subset)
  inter_subset_right  (taken: Set.inter_subset_right)
  inter_subset_self
  subset_self
-/
#guard_msgs in
#suggest_name Set.inter_subset_left

/--
info: Suggested names, best first:
  mem_divisors_of_dvd
  mem_divisors  (taken: Nat.mem_divisors)
  mem_divisors_of_divisors_eq_pair_one_of_dvd
  mem_divisors_of_divisors_eq_pair_one
  mem_divisors_of_divisors_eq_of_dvd
-/
#guard_msgs in
#suggest_name ∀ (y1 y2 : ℕ), y2.divisors = {1, y2} → y1 ∣ y2 → y1 ∈ y2.divisors

/-! Three that the tool used to misread: the elements of a subspace, `min` in a linear order, and an equivalence. -/

/--
info: Suggested names, best first:
  finrank_map
  Function.Injective.finrank_map
  finrank_map_of_injective
  Function.Injective.finrank_map_eq
  finrank_map_eq
-/
#guard_msgs in
#suggest_name {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (S : Submodule K V) (f : V →ₗ[K] V) (hf : Function.Injective f) :
    Module.finrank K (S.map f) = Module.finrank K S

/--
info: Suggested names, best first:
  swap_min_max
  swap_min
  min_max
  swap_min_max_eq_swap
  swap_min_max_eq
-/
#guard_msgs in
#suggest_name [LinearOrder α] (a b : α) : Equiv.swap (min a b) (max a b) = Equiv.swap a b

/--
info: Suggested names, best first:
  cliqueNum_lt_iff
  cliqueNum_lt
  cliqueNum_lt_iff_cliqueFree
  cliqueNum_iff
  cliqueNum_lt_left
-/
#guard_msgs in
#suggest_name (G : SimpleGraph α) (n : ℕ) : G.cliqueNum < n ↔ G.CliqueFree n

/-! From the first batch of the Stacks project, where 28 of 53 names were chosen by hand: the element of a set variable is read first, `∃` can leave out
what bounds it, and the namespace is not said twice. -/

/--
info: Suggested names, best first:
  exists_smul_mem
  exists_mem_forall_smul_mem
  exists_of_exists_mem_smul_mem
  exists_forall_smul_mem
  exists_mem_and_smul_mem
-/
#guard_msgs in
#suggest_name {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {S : Submonoid R} {K : Submodule R M} (h : ∀ m : M, ∃ t ∈ S, t • m ∈ K) :
    ∃ t ∈ S, ∀ m : M, t • m ∈ K

/--
info: Suggested names, best first:
  exists_mem_add_notMem_iff
  exists_mem_add_notMem
  exists_mem_add
  exists_mem_add_notMem_iff_not
  exists_mem_add_notMem_iff_not_mem_le
-/
#guard_msgs in
#suggest_name {R : Type*} [CommRing R] {I p : Ideal R} {x : R} : (∃ y ∈ I, x + y ∉ p) ↔ ¬(x ∈ p ∧ I ≤ p)

namespace PrimeSpectrum

/--
info: Suggested names, best first:
  connectedSpace_iff  (taken: connectedSpace_iff)
  connectedSpace_primeSpectrum
  connectedSpace_iff_nontrivial
  connectedSpace_primeSpectrum_iff
  primeSpectrum_connectedSpace
-/
#guard_msgs in
#suggest_name (R : Type*) [CommRing R] : ConnectedSpace (PrimeSpectrum R) ↔ Nontrivial R ∧ ∀ e : R, IsIdempotentElem e → e = 0 ∨ e = 1

end PrimeSpectrum

/-! A type class that matters can be named, if there is no other hypothesis. -/

/--
info: Suggested names, best first:
  finite
  finite_of_finite
-/
#guard_msgs in
#suggest_name (s : Set α) [Finite α] : s.Finite
