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
  show N.Perfect ↔ (σ 1) N = 2 * N; grind [perfect_iff_sum_divisors_eq_two_mul, sigma_apply]

lemma coprime_dvd_padicValNat {N p : ℕ} (g : N ≠ 0) (h : p.Prime) :
  p.Coprime (N / p ^ padicValNat p N) := by
  have r₂ : ¬ p ^ (padicValNat p N + 1) ∣ N := by
    grind [pow_dvd_iff_le_multiplicity, Nat.Prime.ne_one, padicValNat_def]
  have r₃ : ¬ p ∣ (N / p ^ padicValNat p N) := by
    grind [dvd_div_iff_mul_dvd, pow_multiplicity_dvd, padicValNat_def]
  show p.Coprime (N / p ^ padicValNat p N); exact (Nat.Prime.coprime_iff_not_dvd h).mpr r₃

/-- Extracted by E1 (shared by Euclid, Euler). -/
lemma e1_1 : ∀ (y1 y2 : ℕ), (2 ^ y2).Coprime y1 → (∀ {m n : ℕ}, m.Coprime n → (σ 1) (m * n) = (σ 1) m * (σ 1) n) → (σ 1) (2 ^ y2 * y1) = (2 ^ (y2 + 1) - 1) * (σ 1) y1 := by
  intros
  grind [ArithmeticFunction.sigma_one_apply_prime_pow, Nat.geomSum_eq, Nat.prime_two]

lemma Euclid (N k : ℕ) (h₁ : N = 2 ^ k * mersenne (k + 1)) (h₂ : (mersenne (k + 1)).Prime)
  : Perfect N := by
  have r_1_1 : Odd (mersenne (k + 1)) := mersenne_odd.mpr (Nat.ne_zero_of_lt (Prime.two_le (Nat.Prime.of_mersenne h₂)))
  have r_1 : Coprime 2 (mersenne (k + 1)) := Odd.coprime_two_left r_1_1
  have r : Coprime (2 ^ k) (mersenne (k + 1)) :=
    Coprime.pow_left k r_1
  have t : 0 < N := by
    simp only [h₁, Order.lt_two_iff, _root_.zero_le, pow_pos,
      mul_pos_iff_of_pos_left, mersenne_pos, lt_add_iff_pos_left, Order.lt_add_one_iff]
  have t_h1 : IsMultiplicative (σ 1) := isMultiplicative_sigma
  have q_1 : (σ 1) N = (σ 1) (2 ^ k * mersenne (k + 1)) := by rw [h₁]
  have t_h1_1 : ∀ {m n : ℕ}, m.Coprime n → (σ 1) (m * n) = (σ 1) m * (σ 1) n := by simpa only [IsMultiplicative, sigma_one, true_and] using t_h1
  have q_3 : (σ 1) (2 ^ k * mersenne (k + 1)) = (2 ^ (k + 1) - 1) * (σ 1) (mersenne (k + 1)) := by grind [e1_1]
  have q_4 : (2 ^ (k + 1) - 1) * (σ 1) (mersenne (k + 1)) = (2 ^ (k + 1) - 1) * 2 ^ (k + 1) := by
    rw [← pow_one (mersenne (k+1)), sigma_one_apply_prime_pow]
    · simp only [reduceAdd, geom_sum_two, succ_mersenne]
    · exact h₂
  have q_5_1 : (2 ^ (k + 1) - 1) * 2 ^ (k + 1) = 2 * (2 ^ k * (2 ^ (k + 1) - 1)) := by
    ring_nf
  have q_5 : (2 ^ (k + 1) - 1) * 2 ^ (k + 1) = 2 * N := by rwa [h₁, mersenne]
  have q : (σ 1) N = 2 * N := by grind
  show N.Perfect; exact (perfect_definition N t).mpr q

lemma sum_of_non_zero_eq_zero_imp_empty (S : Finset ℕ) (hs : ∀ s ∈ S, s ≠ 0) (h : ∑ s ∈ S, s = 0) :
  S = ∅ := by
  show S = ∅; induction S using Finset.induction_on with
  | empty => exact Finset.val_eq_zero.mp rfl
  | insert y s hy ih => grind

lemma sum_of_subset_eq_set_imp_lsubset_eq_set (T S : Finset ℕ) (h : T ⊆ S) (hs : ∀ s ∈ S, s ≠ 0)
  (hσ : ∑ s ∈ S, s = ∑ t ∈ T, t) : S = T := by
  have r₂ : ∑ t ∈ (S \ T), t + ∑ t ∈ T, t = ∑ s ∈ S, s := Finset.sum_sdiff h
  show S = T; grind [Finset.sdiff_eq_empty_iff_subset, sum_of_non_zero_eq_zero_imp_empty]

/-- Extracted by E1 (shared by Euler, divisors_eq_pair_iff_prime). -/
lemma e1_2 : ∀ (y1 y2 : ℕ), y2.divisors = {1, y2} → y1 ∣ y2 → y1 ∈ y2.divisors := by
  intros
  grind [Nat.one_mem_divisors]

lemma e1_3 (n : ℕ) :
    n.divisors = {1, n} → ∀ (m : ℕ), m ∣ n → m = 1 ∨ m = n := by
  intro h
  intro m hm
  have jj : m ∈ n.divisors := by grind [e1_2]
  show m = 1 ∨ m = n; grind

lemma divisors_eq_pair_iff_prime (n : ℕ) (hn : 2 ≤ n) : n.divisors = {1,n} ↔ Nat.Prime n := by
  have s_1_1 : n.divisors = {1, n} → ∀ (m : ℕ), m ∣ n → m = 1 ∨ m = n := e1_3 n
  have s_1 : n.divisors = {1, n} → Nat.Prime n := by grind [Nat.prime_def]
  have s_2 : Nat.Prime n → n.divisors = {1, n} := by exact fun a => Prime.divisors a
  show n.divisors = {1, n} ↔ Nat.Prime n; exact ⟨s_1, s_2⟩

lemma e1_4 (N : ℕ) :
    1 ≤ multiplicity 2 N → 0 < padicValNat 2 N := by
  intro hr
  show 0 < padicValNat 2 N; grind [padicValNat_def]

lemma e1_6 (k : ℕ) (x : ℕ) (m : ℕ) :
    (2 ^ (k + 1) - 1) * x + (2 ^ (k + 1) - 1) * m = (2 ^ (k + 1) - 1) * (σ 1) x → (2 ^ (k + 1) - 1) * (σ 1) x = (2 ^ (k + 1) - 1) * (x + m) := by
  intro hq
  show (2 ^ (k + 1) - 1) * (σ 1) x = (2 ^ (k + 1) - 1) * (x + m); rw [←hq, Nat.mul_add]

lemma e1_8 (x : ℕ) (hx : x ≠ 0) :
    ∀ s ∈ x.divisors, s ≠ 0 := by
  have q₀_h1 : ∀ s ∈ x.divisors, s ∣ x := by exact fun s a => dvd_of_mem_divisors a
  intro s hs
  show s ≠ 0; exact ne_zero_of_dvd_ne_zero hx (q₀_h1 s hs)

lemma Euler (N : ℕ) (t : 0 < N) (h : Even N) (p : Perfect N) :
  N = (2 ^ (padicValNat 2 N)) * (mersenne ((padicValNat 2 N) + 1))
  ∧ Nat.Prime (mersenne ((padicValNat 2 N) + 1)) := by
  let k := padicValNat 2 N
  have r₀_1 : N = 2 ^ k * (N / 2 ^ k) := by
    exact Eq.symm (Nat.mul_div_cancel' (padicValNat_def ▸ pow_multiplicity_dvd 2 N : 2 ^ padicValNat 2 N ∣ N))
  have r₀ : ∃x : ℕ, N = 2 ^ k * x := by grind
  obtain ⟨x, j⟩ := r₀
  have hx : x ≠ 0 := by grind
  have t₁ : x = N / 2 ^ k :=
    Nat.eq_div_of_mul_eq_right (Ne.symm (NeZero.ne' (2 ^ k))) (_root_.id (Eq.symm j))
  have p : (σ 1) N = 2 * N := by rwa [perfect_definition N t] at p
  have t_h1 : IsMultiplicative (σ 1) := isMultiplicative_sigma
  have hq_1 : (2 ^ (k + 1)) * x = σ 1 (2 ^ k * x) := by grind => ring
  have t_h1_1 : ∀ {m n : ℕ}, m.Coprime n → (σ 1) (m * n) = (σ 1) m * (σ 1) n := by simpa only [IsMultiplicative, sigma_one, true_and] using t_h1
  have hq_3 : (σ 1) (2 ^ k * x) = (2 ^ (k + 1) - 1) * (σ 1) x := by grind [e1_1, Nat.Coprime.pow_left, Nat.prime_two, coprime_dvd_padicValNat]
  have hq : 2 ^ (k + 1) * x = (2 ^ (k + 1) - 1) * σ 1 x := by grind
  have q₂_h1 : 2 ^ (k + 1) - 1 ∣ 2 ^ (k + 1) * x := Dvd.intro ((σ 1) x) (Eq.symm hq)
  have q₁_1 : Odd (2 ^ (padicValNat 2 N + 1) - 1) := by
    grind [mersenne]
  have q₁ : (mersenne (padicValNat 2 N + 1)).Coprime (2 ^ (k + 1) : ℕ) := by simp
  have r₁_1 : 2 ^ (padicValNat 2 N + 1) - 1 ∣ 2 ^ (k + 1) * x := by
    exact q₂_h1
  have r₁ : mersenne (padicValNat 2 N + 1) ∣ x := by rwa [← Coprime.dvd_mul_right q₁, mul_comm, mersenne]
  obtain ⟨m, r₁⟩ := r₁
  have r₂_1 : x = mersenne (padicValNat 2 N + 1) * m := by
    exact r₁
  have r₂ : m ∣ x := by simp [r₂_1]
  have q₁_h1_1 : N = 0 → 0 < padicValNat 2 N := by
    intro hl
    grind only
  have q₁_h1_2 : 1 ≤ multiplicity 2 N → 0 < padicValNat 2 N := e1_4 N
  have q₁_h1 : ∀ (q₂ : 2 ^ 1 ∣ N), padicValNat 2 N + 1 > 1 := by grind [multiplicity_dvd_iff]
  have q₂_h2 : 2 ∣ N := by exact even_iff_two_dvd.mp h
  have q₀ : ∀ (r₁ : 1 * x = mersenne (padicValNat 2 N + 1) * x), 1 = mersenne (padicValNat 2 N + 1) := by
    intro r₁
    exact Nat.mul_right_cancel (by grind) r₁
  have r₃ : m ≠ x := by grind [one_lt_mersenne]
  have hg : ∀ (g : 2 ^ (k + 1) = 2 ^ (k + 1) - 1 + 1), 2 ^ (k + 1) - 1 > 0 := by
    intro g
    grind
  have gg : ∀ (m : ℕ) (r₁ : x = mersenne (padicValNat 2 N + 1) * m), x = (2 ^ (k + 1) - 1) * m := by
    intro m r₁
    exact Nat.add_right_cancel (congrFun (congrArg HAdd.hAdd r₁) N)
  have g_h1 : 2 ^ (k + 1) = (2 ^ (k + 1) - 1) + 1 := by grind
  have r₄_1 : (2 ^ (k + 1) - 1) * x + (2 ^ (k + 1) - 1) * m = (2 ^ (k + 1) - 1) * (σ 1) x → (2 ^ (k + 1) - 1) * (σ 1) x = (2 ^ (k + 1) - 1) * (x + m) := e1_6 k x m
  have r₄ : σ 1 x = x + m := by grind [Nat.mul_left_cancel_iff]
  have k₀ : σ 1 x = ∑ s ∈ x.divisors, s := sigma_one_apply x
  have q₀_h1 : ∀ (s : ℕ) (hs : s ∈ x.divisors), s ∣ x := by exact fun s a => dvd_of_mem_divisors a
  have r₅_1 : {x, m} ⊆ x.divisors := by grind [Nat.dvd_refl]
  have r₅_2 : ∀ s ∈ x.divisors, s ≠ 0 := e1_8 x hx
  have r₅ : x.divisors = {x, m} := by grind [sum_of_subset_eq_set_imp_lsubset_eq_set]
  have c₃ : 1 ∈ x.divisors := by grind [e1_2]
  have c₅ : x = 1 → m = 1 := by grind [Nat.eq_one_of_dvd_one]
  have s_1 : Nat.Prime (mersenne (padicValNat 2 N + 1)) := by grind [divisors_eq_pair_iff_prime]
  show N = 2 ^ padicValNat 2 N * mersenne (padicValNat 2 N + 1) ∧ Nat.Prime (mersenne (padicValNat 2 N + 1)); grind

/-- The Euclid Euler theorem states that an even number N is perfect iff N = 2^k (2^{k+1} - 1)
where (2^{k+1} - 1) is a Mersenne prime. -/
theorem Euclid_Euler (N : ℕ) (h₀ : 0 < N) (h₁ : Even N) :
  Perfect N ↔ ∃ k : ℕ, N = 2^k * mersenne (k+1) ∧ (mersenne (k+1)).Prime := by
  have s_1_1 : N.Perfect → N = 2 ^ padicValNat 2 N * mersenne (padicValNat 2 N + 1) ∧ Nat.Prime (mersenne (padicValNat 2 N + 1)) := by
    intro hk
    exact Euler _ h₀ h₁ hk
  have s_1 : N.Perfect → ∃ k, N = 2 ^ k * mersenne (k + 1) ∧ Nat.Prime (mersenne (k + 1)) := by grind
  have s_2 : (∃ k, N = 2 ^ k * mersenne (k + 1) ∧ Nat.Prime (mersenne (k + 1))) → N.Perfect := by grind [Euclid]
  show N.Perfect ↔ ∃ k, N = 2 ^ k * mersenne (k + 1) ∧ Nat.Prime (mersenne (k + 1)); exact ⟨s_1, s_2⟩
