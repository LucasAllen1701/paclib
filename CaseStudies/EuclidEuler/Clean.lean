import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Nat.Factors
import Mathlib.NumberTheory.Divisors
import Mathlib.NumberTheory.LucasLehmer
import Mathlib.Algebra.Order.Field.GeomSum

/-!
# Euclid–Euler, cleaned up

The proof in `CaseStudies/EuclidEuler/Original.lean`, with the abstractions from the case study
(`docs/case-studies/euclid-euler/README.md`) pulled out by hand. The statements of `Euclid`,
`Euler` and `Euclid_Euler` are unchanged; the helper lemmas keep their statements too.

The shape of the argument, for `N = 2 ^ k * x` with `x` odd and `M = 2 ^ (k + 1) - 1`:

* `sigma_two_pow_mul`: `σ (2 ^ k * x) = M * σ x` (multiplicativity, then a geometric sum).
  This is the block that both `Euclid` and `Euler` repeated in the original.
* Euclid: if `x = M` is prime, then `σ x = M + 1 = 2 ^ (k + 1)`, so `σ N = 2 * N`.
* Euler: if `σ N = 2 * N`, then `2 ^ (k + 1) * x = M * σ x`, so `M ∣ x`; writing `x = M * m`
  gives `σ x = x + m`, so the divisors of `x` are exactly `x` and `m`; hence `m = 1` and `x = M`
  is prime.
-/

namespace EuclidEulerClean

open ArithmeticFunction
open ArithmeticFunction.sigma
open Nat

/-! ## Helper lemmas (statements as in the original) -/

lemma perfect_definition (N : ℕ) (h : 0 < N) : Perfect N ↔ σ 1 N = 2 * N := by
  grind [perfect_iff_sum_divisors_eq_two_mul, sigma_apply]

lemma coprime_dvd_padicValNat {N p : ℕ} (g : N ≠ 0) (h : p.Prime) :
    p.Coprime (N / p ^ padicValNat p N) := by
  have : ¬ p ^ (padicValNat p N + 1) ∣ N := by
    grind [pow_dvd_iff_le_multiplicity, Nat.Prime.ne_one, padicValNat_def]
  refine (Nat.Prime.coprime_iff_not_dvd h).mpr ?_
  grind [dvd_div_iff_mul_dvd, pow_multiplicity_dvd, padicValNat_def]

lemma sum_of_non_zero_eq_zero_imp_empty (S : Finset ℕ) (hs : ∀ s ∈ S, s ≠ 0)
    (h : ∑ s ∈ S, s = 0) : S = ∅ := by
  induction S using Finset.induction_on with
  | empty => rfl
  | insert y s hy ih => grind

lemma sum_of_subset_eq_set_imp_lsubset_eq_set (T S : Finset ℕ) (h : T ⊆ S) (hs : ∀ s ∈ S, s ≠ 0)
    (hσ : ∑ s ∈ S, s = ∑ t ∈ T, t) : S = T := by
  have hsum : ∑ t ∈ S \ T, t = 0 := by
    have := Finset.sum_sdiff (f := fun t => t) h
    omega
  refine Finset.Subset.antisymm ?_ h
  rw [← Finset.sdiff_eq_empty_iff_subset]
  exact sum_of_non_zero_eq_zero_imp_empty _ (by grind) hsum

lemma divisors_eq_pair_iff_prime (n : ℕ) (hn : 2 ≤ n) : n.divisors = {1, n} ↔ n.Prime := by
  refine ⟨fun h => Nat.prime_def.mpr ⟨hn, fun m hm => ?_⟩, Nat.Prime.divisors⟩
  have : m ∈ n.divisors := mem_divisors.mpr ⟨hm, by omega⟩
  simpa [h] using this

/-! ## The shared step -/

/-- `σ (2 ^ k) = 1 + 2 + ⋯ + 2 ^ k = 2 ^ (k + 1) - 1`, the geometric sum. -/
lemma sigma_two_pow (k : ℕ) : σ 1 (2 ^ k) = mersenne (k + 1) := by
  rw [sigma_one_apply_prime_pow prime_two, Nat.geomSum_eq le_rfl, mersenne]
  simp

/-- `σ (2 ^ k * x) = (2 ^ (k + 1) - 1) * σ x` for odd `x`. Both directions of the theorem
start here. -/
lemma sigma_two_pow_mul {k x : ℕ} (hx : Odd x) :
    σ 1 (2 ^ k * x) = mersenne (k + 1) * σ 1 x := by
  rw [isMultiplicative_sigma.map_mul_of_coprime ((coprime_two_left.mpr hx).pow_left k),
    sigma_two_pow]

/-- `σ p = p + 1` for a prime `p`; for a Mersenne prime that is a power of two. -/
lemma sigma_mersenne_prime {k : ℕ} (h : (mersenne (k + 1)).Prime) :
    σ 1 (mersenne (k + 1)) = 2 ^ (k + 1) := by
  rw [sigma_one_apply, h.divisors, Finset.sum_pair h.one_lt.ne, add_comm, succ_mersenne]

/-! ## The theorem -/

lemma Euclid (N k : ℕ) (h₁ : N = 2 ^ k * mersenne (k + 1)) (h₂ : (mersenne (k + 1)).Prime) :
    Perfect N := by
  have hodd : Odd (mersenne (k + 1)) := mersenne_odd.mpr (by omega)
  rw [perfect_definition N (by rw [h₁]; positivity), h₁, sigma_two_pow_mul hodd,
    sigma_mersenne_prime h₂, pow_succ]
  ring

lemma Euler (N : ℕ) (t : 0 < N) (h : Even N) (p : Perfect N) :
    N = 2 ^ (padicValNat 2 N) * mersenne (padicValNat 2 N + 1)
    ∧ (mersenne (padicValNat 2 N + 1)).Prime := by
  set k := padicValNat 2 N
  -- split off the power of two: `N = 2 ^ k * x` with `x` odd, and `k ≥ 1` since `N` is even
  set x := N / 2 ^ k
  have h2k : 2 ^ k ∣ N := by
    rw [show k = multiplicity 2 N from padicValNat_def]
    exact pow_multiplicity_dvd 2 N
  have hN : N = 2 ^ k * x := (Nat.mul_div_cancel' h2k).symm
  have hodd : Odd x := coprime_two_left.mp (coprime_dvd_padicValNat t.ne' prime_two)
  have hx : x ≠ 0 := hodd.pos.ne'
  have hk : k ≠ 0 := by
    intro hk
    rw [hk, pow_zero, one_mul] at hN
    exact Nat.not_even_iff_odd.mpr (hN ▸ hodd) h
  have hM : 1 < mersenne (k + 1) := one_lt_mersenne.mpr (by omega)
  -- perfection gives `2 ^ (k + 1) * x = M * σ x`, so `M ∣ x`; write `x = M * m`
  have hq : 2 ^ (k + 1) * x = mersenne (k + 1) * σ 1 x := by
    rw [perfect_definition N t, hN, sigma_two_pow_mul hodd] at p
    rw [p, pow_succ]
    ring
  obtain ⟨m, hm⟩ : mersenne (k + 1) ∣ x :=
    ((coprime_two_right.mpr (mersenne_odd.mpr (by omega))).pow_right (k + 1)).dvd_of_dvd_mul_left
      ⟨σ 1 x, hq⟩
  -- then `σ x = x + m`, and `m` is a proper divisor of `x`
  have hσ : σ 1 x = x + m := by
    apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < mersenne (k + 1))
    rw [← hq, hm, ← succ_mersenne]
    ring
  have hmx : m ≠ x := by
    rintro rfl
    nlinarith [Nat.pos_of_ne_zero hx]
  -- so the divisors of `x` are exactly `x` and `m`
  have hdiv : x.divisors = {x, m} := by
    apply sum_of_subset_eq_set_imp_lsubset_eq_set
    · exact Finset.insert_subset (mem_divisors_self x hx)
        (Finset.singleton_subset_iff.mpr (mem_divisors.mpr ⟨Dvd.intro_left _ hm.symm, hx⟩))
    · intro s hs
      exact (Nat.pos_of_mem_divisors hs).ne'
    · rw [← sigma_one_apply, hσ, Finset.sum_pair hmx.symm]
  -- `1` is a divisor, so `m = 1`, `x = M`, and `x` is prime
  have hm1 : m = 1 := by
    have h1 : 1 ∈ x.divisors := one_mem_divisors.mpr hx
    rw [hdiv] at h1
    rcases Finset.mem_insert.mp h1 with h1 | h1
    · exact Nat.eq_one_of_dvd_one (h1 ▸ Dvd.intro_left _ hm.symm)
    · exact (Finset.mem_singleton.mp h1).symm
  have hxM : x = mersenne (k + 1) := by rw [hm, hm1, mul_one]
  refine ⟨hxM ▸ hN, ?_⟩
  rw [← divisors_eq_pair_iff_prime _ hM, ← hxM, hdiv, hm1, Finset.pair_comm]

/-- The Euclid–Euler theorem: an even number `N` is perfect iff `N = 2 ^ k * (2 ^ (k + 1) - 1)`
with `2 ^ (k + 1) - 1` a (Mersenne) prime. -/
theorem Euclid_Euler (N : ℕ) (h₀ : 0 < N) (h₁ : Even N) :
    Perfect N ↔ ∃ k : ℕ, N = 2 ^ k * mersenne (k + 1) ∧ (mersenne (k + 1)).Prime :=
  ⟨fun hp => ⟨_, Euler N h₀ h₁ hp⟩, fun ⟨k, hk, hkk⟩ => Euclid N k hk hkk⟩

end EuclidEulerClean
