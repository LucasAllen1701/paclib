import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Nat.Factors
import Mathlib.NumberTheory.Divisors
import Mathlib.NumberTheory.LucasLehmer
import Mathlib.Algebra.Order.Field.GeomSum

/-!
# Euclid–Euler: the hand-written proof

The proof the case study in `docs/case-studies/euclid-euler/README.md` starts from, ported to the
pinned Lean/Mathlib `v4.36.0`. Five lines changed, all for the same reason: Mathlib deprecated the
`padicValNat` lemmas in favour of `multiplicity` ones (2026-10-28), so the old names now state
facts about `multiplicity`, and `grind` needs `padicValNat_def` to connect the two. Everything
else is as written. The cleaned-up version is `CaseStudies/EuclidEuler/Clean.lean`.
-/

open ArithmeticFunction
open ArithmeticFunction.sigma
open Nat

lemma perfect_definition (N : ℕ) (h : 0 < N) : Perfect N ↔ σ 1 N = 2 * N := by
  grind [perfect_iff_sum_divisors_eq_two_mul, sigma_apply]

lemma coprime_dvd_padicValNat {N p : ℕ} (g : N ≠ 0) (h : p.Prime) :
  p.Coprime (N / p ^ padicValNat p N) := by
  have r₂ : ¬ p ^ (padicValNat p N + 1) ∣ N := by
    grind [pow_dvd_iff_le_multiplicity, Nat.Prime.ne_one, padicValNat_def]
  have r₃ : ¬ p ∣ (N / p ^ padicValNat p N) := by
    grind [dvd_div_iff_mul_dvd, pow_multiplicity_dvd, padicValNat_def]
  exact (Nat.Prime.coprime_iff_not_dvd h).mpr r₃

lemma Euclid (N k : ℕ) (h₁ : N = 2 ^ k * mersenne (k + 1)) (h₂ : (mersenne (k + 1)).Prime)
  : Perfect N := by
  have r : Coprime (2 ^ k) (mersenne (k + 1)) :=
    Coprime.pow_left k (Odd.coprime_two_left (mersenne_odd.mpr
      (Nat.ne_zero_of_lt (Prime.two_le (Nat.Prime.of_mersenne h₂)))))
  have t : 0 < N := by
    simp only [h₁, Order.lt_two_iff, _root_.zero_le, pow_pos,
      mul_pos_iff_of_pos_left, mersenne_pos, lt_add_iff_pos_left, Order.lt_add_one_iff]
  have q : (σ 1) N = 2 * N := by calc
    (σ 1) N = (σ 1) (2 ^ k * mersenne (k + 1)) := by rw [h₁]
          _ = (σ 1) (2 ^ k) * (σ 1) (mersenne (k + 1)) :=  by
            have t : IsMultiplicative (σ 1) := isMultiplicative_sigma
            simp only [IsMultiplicative, sigma_one, true_and] at t
            exact t r
          _ = (2 ^ (k + 1) - 1) * (σ 1) (mersenne (k + 1)) := by
            rw [sigma_one_apply_prime_pow (prime_two), Nat.geomSum_eq]
            · simp only [Nat.add_one_sub_one, Nat.div_one]
            · simp only [Std.le_refl]
          _ = (2 ^ (k + 1) - 1) * 2 ^ (k + 1) := by
            rw [← pow_one (mersenne (k+1)), sigma_one_apply_prime_pow]
            · simp only [reduceAdd, geom_sum_two, succ_mersenne]
            · exact h₂
          _ = 2 * N := by rw [h₁, mersenne]; ring_nf
  exact (perfect_definition N t).mpr q

lemma sum_of_non_zero_eq_zero_imp_empty (S : Finset ℕ) (hs : ∀ s ∈ S, s ≠ 0) (h : ∑ s ∈ S, s = 0) :
  S = ∅ := by
  induction S using Finset.induction_on with
  | empty => exact Finset.val_eq_zero.mp rfl
  | insert y s hy ih => grind

lemma sum_of_subset_eq_set_imp_lsubset_eq_set (T S : Finset ℕ) (h : T ⊆ S) (hs : ∀ s ∈ S, s ≠ 0)
  (hσ : ∑ s ∈ S, s = ∑ t ∈ T, t) : S = T := by
  have r₁ : ∀t ∈ S \ T, t ≠ 0 := by grind
  have r₂ : ∑ t ∈ (S \ T), t + ∑ t ∈ T, t = ∑ s ∈ S, s := Finset.sum_sdiff h
  rw [hσ] at r₂
  nth_rewrite 2 [←Nat.zero_add (∑ t ∈ T, t)] at r₂
  rw [Nat.add_right_cancel_iff] at r₂
  rw [Finset.Subset.antisymm_iff]
  constructor
  · rw [←Finset.sdiff_eq_empty_iff_subset]
    exact sum_of_non_zero_eq_zero_imp_empty _ r₁ r₂
  · exact h

lemma divisors_eq_pair_iff_prime (n : ℕ) (hn : 2 ≤ n) : n.divisors = {1,n} ↔ Nat.Prime n := by
  constructor
  · intro h
    rw [Nat.prime_def]
    constructor
    · exact hn
    · intro m hm
      have jj : m ∈ n.divisors := by
        refine mem_divisors.mpr ?_
        constructor
        · exact hm
        · rw [←one_mem_divisors]
          grind only [= Finset.mem_insert]
      grind
  · intro h
    apply Nat.Prime.divisors h

lemma Euler (N : ℕ) (t : 0 < N) (h : Even N) (p : Perfect N) :
  N = (2 ^ (padicValNat 2 N)) * (mersenne ((padicValNat 2 N) + 1))
  ∧ Nat.Prime (mersenne ((padicValNat 2 N) + 1)) := by
  let k := padicValNat 2 N
  have r₀ : ∃x : ℕ, N = 2 ^ k * x := by
    use N / 2 ^ k
    exact Eq.symm (Nat.mul_div_cancel' (padicValNat_def ▸ pow_multiplicity_dvd 2 N : 2 ^ padicValNat 2 N ∣ N))
  obtain ⟨x, j⟩ := r₀
  have hx : x ≠ 0 := by grind
  have t₁ : x = N / 2 ^ k :=
    Nat.eq_div_of_mul_eq_right (Ne.symm (NeZero.ne' (2 ^ k))) (_root_.id (Eq.symm j))
  rw [perfect_definition N t] at p
  have hq : 2 ^ (k + 1) * x = (2 ^ (k + 1) - 1) * σ 1 x := by
    calc
      (2 ^ (k + 1)) * x = σ 1 (2 ^ k * x) := by grind => ring
      _ = σ 1 (2 ^ k) * σ 1 x := by
        have t : IsMultiplicative (σ 1) := isMultiplicative_sigma
        simp only [IsMultiplicative, sigma_one, true_and] at t
        apply t
        apply Coprime.pow_left
        rw [t₁]
        exact coprime_dvd_padicValNat (by grind) prime_two
      _ = (2 ^ (k + 1) - 1) * σ 1 x := by
        rw [sigma_one_apply_prime_pow (prime_two), Nat.geomSum_eq]
        · simp only [Nat.add_one_sub_one, Nat.div_one]
        · simp only [Std.le_refl]
  have r₁ : mersenne (padicValNat 2 N + 1) ∣ x := by
    have q₁ : (mersenne (padicValNat 2 N + 1)).Coprime (2 ^ (k + 1) : ℕ) := by
      simp [mersenne]
      grind [mersenne]
    have q₂ : 2 ^ (k + 1) - 1 ∣ 2 ^ (k + 1) * x := Dvd.intro ((σ 1) x) (Eq.symm hq)
    rw [← Coprime.dvd_mul_right q₁, mul_comm, mersenne]
    exact q₂
  obtain ⟨m, r₁⟩ := r₁
  have r₂ : m ∣ x := by
    use mersenne (padicValNat 2 N + 1)
    rw [mul_comm]
    exact r₁
  have r₃ : m ≠ x := by
    intro hm
    rw [hm] at r₁
    nth_rewrite 1 [←Nat.one_mul x] at r₁
    have q₀ : 1 = mersenne (padicValNat 2 N + 1) := Nat.mul_right_cancel (by grind) r₁
    have q₂ : 2 ∣ N := by exact even_iff_two_dvd.mp h
    rw [←Nat.pow_one 2] at q₂
    have q₁ : padicValNat 2 N + 1 > 1 := by
      refine Nat.lt_add_of_pos_left ?_
      rw [multiplicity_dvd_iff] at q₂
      rcases q₂ with hl | hr
      · grind only
      · grind [padicValNat_def]
    grind [one_lt_mersenne]
  have r₄ : σ 1 x = x + m := by
    have g : 2 ^ (k + 1) = (2 ^ (k + 1) - 1) + 1 := by grind
    nth_rewrite 1 [g] at hq
    rw [add_mul, one_mul] at hq
    have gg : x = (2 ^ (k + 1) - 1) * m := by
      exact Nat.add_right_cancel (congrFun (congrArg HAdd.hAdd r₁) N)
    nth_rewrite 2 [gg] at hq
    have hg : 2 ^ (k + 1) - 1 > 0 := by grind
    rw [←Nat.mul_left_cancel_iff hg]
    rw [←hq, Nat.mul_add]
  have r₅ : x.divisors = {x, m} := by
    apply sum_of_subset_eq_set_imp_lsubset_eq_set
    · refine Finset.insert_subset ?_ ?_
      · refine mem_divisors.mpr ⟨Nat.dvd_refl x, hx⟩
      · refine Finset.singleton_subset_iff.mpr (mem_divisors.mpr ⟨r₂, hx⟩)
    · intro s hs
      have q₀ : s ∣ x := by grind
      exact ne_zero_of_dvd_ne_zero hx q₀
    · have k₀ : σ 1 x = ∑ s ∈ x.divisors, s := sigma_one_apply x
      rw [←k₀, r₄, Finset.sum_pair]
      exact Ne.intro (_root_.id (Ne.symm r₃))
  have c₂ : ∀ d : ℕ, d ∈ x.divisors → d = x ∨ d = m := by grind
  have c₃ : 1 ∈ x.divisors := by grind [one_mem_divisors]
  have c₄ : x = 1 ∨ m = 1 := by grind
  have c₅ : x = 1 → m = 1 := by
    intro y
    rw [y] at r₂
    exact eq_one_of_dvd_one r₂
  have c₆ : m = 1 := by grind
  have r₄ : x = mersenne (padicValNat 2 N + 1) := by grind
  constructor
  · grind
  · rw [←divisors_eq_pair_iff_prime, ←r₄, r₅, c₆]
    · grind
    · grind

/-- The Euclid Euler theorem states that an even number N is perfect iff N = 2^k (2^{k+1} - 1)
where (2^{k+1} - 1) is a Mersenne prime. -/
theorem Euclid_Euler (N : ℕ) (h₀ : 0 < N) (h₁ : Even N) :
  Perfect N ↔ ∃ k : ℕ, N = 2^k * mersenne (k+1) ∧ (mersenne (k+1)).Prime := by
  constructor
  · intro hk
    use padicValNat 2 N
    exact Euler _ h₀ h₁ hk
  · intro hk
    rcases hk with ⟨k, hk, hkk⟩
    apply Euclid
    · exact hk
    · exact hkk
