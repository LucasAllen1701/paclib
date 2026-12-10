# Case study: two proofs of the Euclid–Euler theorem

The Euclid–Euler theorem says that an even number `N` is perfect iff `N = 2 ^ k * (2 ^ (k + 1) - 1)`
with `2 ^ (k + 1) - 1` a (Mersenne) prime. This case study runs the paclib pipeline (M0 extraction,
M1a normal form, M1b and M1c compression) on two proofs of it:

* **the hand-written proof**, `CaseStudies/EuclidEuler/Original.lean` (8 theorems, 5,193 characters
  of proof text), ported to the pinned Mathlib;
* **Mathlib's Archive proof**, `Archive/Wiedijk100Theorems/PerfectNumbers.lean` at Mathlib v4.36.0
  (7 theorems, 2,423 characters), used in place from `.lake/packages/mathlib`.

The question is a readability one, not a corpus-scale one: does the pipeline find the repetition
that is visible by eye, and does what it finds make the proof easier to read? Two proofs are far too
small for compression statistics to mean anything (M1c kept 4 macros over 3,832 Mathlib theorems).

**Summary.**

* The pipeline **finds the right spot**. Two blocks are copied between `Euclid` and `Euler` in the
  hand-written proof: the σ-multiplicativity block and the `sigma_one_apply_prime_pow` +
  `Nat.geomSum_eq` block. M1c keeps the second one as a macro with its default settings, and both
  with the optimistic settings of the M1c bound. Nothing else in either proof repeats.
* It **abstracts at the wrong level**. A macro (`pac_rw_sigma_one_appl`) hides the tactic text but
  not the mathematics; the proof reads no better. What the two blocks compute is a *fact*,
  `σ (2 ^ k * x) = (2 ^ (k + 1) - 1) * σ x` for odd `x`, and turning that fact into a lemma by hand
  is what makes the proof readable. The lemma it bottoms out in, `σ (2 ^ k) = 2 ^ (k + 1) - 1`, is
  exactly the helper lemma the Archive proof states (`sigma_two_pow_eq_mersenne_succ`).
* The term-level stages (M1a, M1b) **do not help** on this kind of proof: the normal form of
  `Euclid` is 94,750 characters against 1,032 written, because `ring_nf` and the `simp only` calls
  inside a `calc` expand into their certificates; M1b keeps nothing.
* **By the numbers:** the tooling's rewrite saves 33 characters net (−0.43%). The hand clean-up,
  guided by what the tooling found, takes the hand-written proof from 5,193 to 3,009 characters
  (−42%) with the same statements (checked by `rfl` in `CaseStudies/EuclidEuler/Check.lean`). After
  the clean-up the pipeline finds nothing left to abstract, under either setting.

Reproduce with `scripts/case-studies/euclid-euler.sh` (about a minute after `lake exe cache get`).

## 1. Porting the hand-written proof

The file was written against an older Mathlib. On v4.36.0 it fails in four places, all for one
reason: on 2026-10-28 Mathlib deprecated the `padicValNat` lemmas in favour of `multiplicity`
lemmas. The old names are now aliases whose statements mention `multiplicity`, so `grind` and
`exact` no longer connect them to the `padicValNat` in the goal. The fix adds `padicValNat_def`
(`padicValNat p n = multiplicity p n`) where needed. Five lines changed; the theorem statements did
not.

| line | before | after |
|---|---|---|
| `coprime_dvd_padicValNat`, `r₂` | `grind [pow_dvd_iff_le_padicValNat, Nat.Prime.ne_one]` | `grind [pow_dvd_iff_le_multiplicity, Nat.Prime.ne_one, padicValNat_def]` |
| `coprime_dvd_padicValNat`, `r₃` | `grind [dvd_div_iff_mul_dvd, pow_padicValNat_dvd]` | `grind [dvd_div_iff_mul_dvd, pow_multiplicity_dvd, padicValNat_def]` |
| `Euler`, `r₀` | `Nat.mul_div_cancel' pow_padicValNat_dvd` | `Nat.mul_div_cancel' (padicValNat_def ▸ pow_multiplicity_dvd 2 N : 2 ^ padicValNat 2 N ∣ N)` |
| `Euler`, `q₁` | `rw [padicValNat_dvd_iff] at q₂` | `rw [multiplicity_dvd_iff] at q₂` |
| `Euler`, `q₁` | `· grind` | `· grind [padicValNat_def]` |

The ported file compiles with no errors and no warnings.

## 2. What each stage did

| stage | hand-written proof | Archive proof |
|---|---|---|
| M0: extract proof terms, round-trip through the kernel | 8/8 | 7/7 |
| M1a: `have`/`show` normal form, round-trip | 8/8; 157,158 characters for 5,193 written | 7/7; 18,920 for 2,423 written |
| M1b: Stitch over the normal forms | 0 lemmas kept | (one run over both files) |
| M1c: tactic-level macros, default settings | 1 macro, used twice (`Euclid`, `Euler`) | nothing |
| M1c: optimistic bound (3-character names, constants as parameters, windows of up to 10 tactics) | 2 macros, each used twice | nothing |

### M0 and M1a

Everything round-trips (15/15). The normal form is the right tool for proofs written as terms, and
the wrong one here, for two reasons:

* **Automation that leaves a goal is expanded.** In `Euclid`, the last `calc` step is
  `rw [h₁, mersenne]; ring_nf`, and the `ring_nf` certificate is printed in full (623 occurrences of
  `Nat.rawCast` alone). `Euclid` goes from 1,032 characters to 94,750.
* **Where the extractor cannot match a proof to its source, there are no tactic leaves at all.**
  The M0 extractor keeps automation calls as leaves only when it finds the proof's source body
  (`bodyFound`). It does not for 3 of the 8 hand-written theorems (`Euler`,
  `sum_of_subset_eq_set_imp_lsubset_eq_set`, `Euclid_Euler`) and 2 of the 7 Archive ones, so
  every `grind` and `simp` in `Euler` is printed as its proof term: 2,940 characters become 60,244.
  Why the match fails was not investigated; `Euler` opens with a `let` and later rewrites a
  hypothesis, either of which may change the elaborated term.

Proofs that are one `grind` and whose body is found stay one `grind`, and the small helper lemmas
survive (`coprime_dvd_padicValNat` prints as two `have`s and a term). Over the whole file the
normal form is 157,158 characters against 5,193 written; for the Archive proof it is 18,920
against 2,423.

### M1b

Stitch proposed 10 abstractions, and none was kept. Among them, five are data rather than proofs
(`2 ^ #0 * mersenne (#0 + 1)`, the shape of the statement itself), three are `Eq.mpr`/`congrArg`
plumbing that round-trips in one proof at most, and one does not decode. Six of the 15 normal forms also drop out before Stitch sees them, because they
mention auxiliary constants (`Euler._proof_1`, `Euclid._simp_8`, `…match_1`) that the compiled
modules do not export; this is the limitation noted in [M1b.md](../../M1b.md) §2 and does not change
the outcome.

### M1c

The tactic-level stage is the one that sees the repetition. Its candidates, strongest first (gross
characters saved; net after paying for the macro's declaration):

| text | uses | gross | net | kept? |
|---|---:|---:|---:|---|
| `rw [sigma_one_apply_prime_pow (prime_two), Nat.geomSum_eq]` `· simp only [Nat.add_one_sub_one, Nat.div_one]` `· simp only [Std.le_refl]` | 2 | 220 | 33 | **yes** |
| `have t : IsMultiplicative (σ 1) := isMultiplicative_sigma` `simp only [IsMultiplicative, sigma_one, true_and] at t` | 2 | 172 | −12 | no (default); yes (bound) |
| the same blocks, shorter windows | 2 | 24–166 | < 0 | no |
| `exact even_iff_two_dvd.mp h` | 2 | 24 | −59 | no |

The kept macro, in `CaseStudies/EuclidEuler/Learned.lean`:

```lean
macro "pac_rw_sigma_one_appl" : tactic => `(tactic| (
    rw [sigma_one_apply_prime_pow (prime_two), Nat.geomSum_eq]
    · simp only [Nat.add_one_sub_one, Nat.div_one]
    · simp only [Std.le_refl]))
```

and the second one found under the optimistic setting:

```lean
macro "§ca" x₁:ident : tactic => `(tactic| (
    have $x₁ : IsMultiplicative (σ 1) := isMultiplicative_sigma
    simp only [IsMultiplicative, sigma_one, true_and] at $x₁))
```

Both rewrites compile (`scripts/m1c/check.py` with the case study's `edits.json`). Three things
about the result:

* **The σ block only half matches.** The two copies share their first two lines and then differ
  (`exact t r` in `Euclid`; `apply t`, `apply Coprime.pow_left`, … in `Euler`). M1c matches whole
  tactics with identical text, so it can only take the shared prefix, which at 2 uses does not pay
  for its declaration.
* **The MDL rule is the wrong objective for readability.** With 2 uses, a candidate must save more
  than its own declaration twice over; the σ block misses by 12 characters. A reader would want it
  abstracted *more* than the geometric-sum block, because it is the conceptual step ("σ is
  multiplicative").
* **Nothing is shared between the two proofs.** The Archive proof does not repeat itself, and it
  shares no tactic text with the hand-written proof: the same mathematical steps are written with
  different lemmas (`map_mul_of_coprime` vs unfolding `IsMultiplicative`, `geom_sum_mul_add` vs
  `Nat.geomSum_eq`). Text-level matching cannot see that they are the same step.

## 3. Before and after: the hand-written proof

Three versions of `Euclid`: as written, as rewritten by M1c, and cleaned up by hand.

```lean
-- before (as written, ported)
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

-- after M1c (the tool's rewrite; everything else unchanged)
          _ = (2 ^ (k + 1) - 1) * (σ 1) (mersenne (k + 1)) := by
            pac_rw_sigma_one_appl

-- after the hand clean-up
lemma Euclid (N k : ℕ) (h₁ : N = 2 ^ k * mersenne (k + 1)) (h₂ : (mersenne (k + 1)).Prime) :
    Perfect N := by
  have hodd : Odd (mersenne (k + 1)) := mersenne_odd.mpr (by omega)
  rw [perfect_definition N (by rw [h₁]; positivity), h₁, sigma_two_pow_mul hodd,
    sigma_mersenne_prime h₂, pow_succ]
  ring
```

The clean-up rests on three lemmas. The first two are the two repeated blocks, stated as the facts
they prove; the third is the `calc` step after them, which `Euclid` needs and which reads better
named:

```lean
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
```

`Euler`, as written (ported) and after the clean-up. The argument is the same, step for step: split
off the power of two, use `sigma_two_pow_mul` to get `2 ^ (k + 1) * x = M * σ x`, so `M ∣ x`; with
`x = M * m`, `σ x = x + m`, so the divisors of `x` are exactly `x` and `m`; `1` is a divisor, so
`m = 1` and `x = M` is prime.

```lean
-- before (as written, ported)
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

-- after the hand clean-up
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
```

The helper lemmas keep their statements and get shorter proofs; the whole file is
`CaseStudies/EuclidEuler/Clean.lean`. Sizes (characters of proof text, as in M1c):

| theorem | as written | after M1c | after the clean-up |
|---|---:|---:|---:|
| `perfect_definition` | 59 | 59 | 59 |
| `coprime_dvd_padicValNat` | 283 | 283 | 233 |
| `sum_of_non_zero_eq_zero_imp_empty` | 116 | 116 | 88 |
| `sum_of_subset_eq_set_imp_lsubset_eq_set` | 359 | 359 | 223 |
| `divisors_eq_pair_iff_prime` | 261 | 261 | 157 |
| `sigma_two_pow` (new) | | | 81 |
| `sigma_two_pow_mul` (new) | | | 103 |
| `sigma_mersenne_prime` (new) | | | 89 |
| `Euclid` | 1,032 | 922 | 187 |
| `Euler` | 2,940 | 2,830 | 1,717 |
| `Euclid_Euler` | 143 | 143 | 72 |
| macro library | | 187 | |
| **total** | **5,193** | **5,160** | **3,009** |

## 4. Before and after: the Archive proof

The pipeline leaves the Archive proof unchanged: no M1b lemma, no M1c macro, under either setting.
That is the expected result for a proof that has been through Mathlib review: it already states the
shared step as a lemma (`sigma_two_pow_eq_mersenne_succ`), uses Mathlib's
`isMultiplicative_sigma.map_mul_of_coprime` instead of unfolding `IsMultiplicative`, and does not
repeat itself. Its main theorem, for comparison with the cleaned-up `Euler` above:

```lean
theorem eq_two_pow_mul_prime_mersenne_of_even_perfect {n : ℕ} (ev : Even n) (perf : Nat.Perfect n) :
    ∃ k : ℕ, Nat.Prime (mersenne (k + 1)) ∧ n = 2 ^ k * mersenne (k + 1) := by
  have hpos := perf.2
  rcases eq_two_pow_mul_odd hpos with ⟨k, m, rfl, hm⟩
  use k
  rw [even_iff_two_dvd] at hm
  rw [Nat.perfect_iff_sum_divisors_eq_two_mul hpos, ← sigma_one_apply,
    isMultiplicative_sigma.map_mul_of_coprime (Nat.prime_two.coprime_pow_of_not_dvd hm).symm,
    sigma_two_pow_eq_mersenne_succ, ← mul_assoc, ← pow_succ'] at perf
  obtain ⟨j, rfl⟩ := ((Odd.coprime_two_right (by simp)).pow_right _).dvd_of_dvd_mul_left
    (Dvd.intro _ perf)
  rw [← mul_assoc, mul_comm _ (mersenne _), mul_assoc] at perf
  have h := mul_left_cancel₀ (by positivity) perf
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self, ← succ_mersenne, add_mul,
    one_mul, add_comm] at h
  have hj := add_left_cancel h
  cases Nat.sum_properDivisors_dvd (by rw [hj]; apply Dvd.intro_left (mersenne (k + 1)) rfl) with
  | inl h_1 => ...
  | inr h_1 => ...
```

It is shorter (2,423 characters in all) and, after the first line, it is the same argument as the
hand-written one: the same split `n = 2 ^ k * m`, the same "Mersenne number divides the odd part"
step, then `σ` of the odd part is the odd part plus one proper divisor. It finishes differently,
with Mathlib's `sum_properDivisors_dvd` and `sum_properDivisors_eq_one_iff_prime` where the
hand-written proof shows that the divisors are exactly `{x, m}`. Readability here is a matter of
taste: the Archive proof is a sequence of `rw` chains that is hard to follow without Lean open,
while the cleaned-up hand-written proof spells out each step with a comment.

## 5. What the tooling did, and what was done by hand

| change | tooling | by hand |
|---|---|---|
| port to Mathlib v4.36.0 | | ✓ (5 lines) |
| spot the repeated geometric-sum block | ✓ (M1c, kept) | |
| spot the repeated σ-multiplicativity block | ✓ (M1c, only under the bound setting) | |
| replace the geometric-sum block by a macro | ✓ (−33 characters net) | |
| state the two blocks as lemmas (`sigma_two_pow`, `sigma_two_pow_mul`) | | ✓ |
| `sigma_mersenne_prime` (one use, a named `calc` step) | | ✓ |
| use `map_mul_of_coprime` instead of unfolding `IsMultiplicative` | | ✓ |
| `Euclid` as a single `rw` chain through the lemmas | | ✓ |
| `Euler`: drop the detour through `∃ x` and `t₁`, use `set` for `k` and `x`, `omega`/`nlinarith` for the arithmetic, comments for the steps | | ✓ |
| shorter proofs of the helper lemmas | | ✓ |
| check that the statements are unchanged | | ✓ (`Check.lean`, by `rfl`) |

In short, the tool found *where* to abstract, and a person had to decide *what* the abstraction is.

## 6. Gaps this case study shows

None of these was fixed here; they are notes for M4a and later.

1. **Macro, not lemma.** A repeated tactic block that ends in a closed goal proves a fact. The
   abstraction a reader wants is that fact as a lemma, with the goal before the block as its
   statement (anti-unified over the uses: `σ 1 (2 ^ k) = …` with `k` free). M1c already re-elaborates
   each proof with info trees, so the goal at the start of a block is available; extracting it,
   generalizing it over the uses and proving it once would turn `pac_rw_sigma_one_appl` into
   `sigma_two_pow`. This is close to SPEC View B (M4a) applied to *intermediate* goals rather than
   theorem statements.
2. **Matching is by text.** The two σ blocks agree on two lines and differ on the rest, and the
   Archive proof's version of the same step shares no text at all. Matching on the goal (as in 1)
   instead of the tactic text would catch all three.
3. **The objective.** The MDL rule (save more than the declaration costs) is right for compression
   and wrong for readability: at 2 uses it rejects the conceptually central block. A readability
   mode might rank candidates by how much of a proof's *structure* they name rather than by
   characters.
4. **Names.** `pac_rw_sigma_one_appl` is a truncated slug of the first tactic. A lemma name could be
   derived from the extracted statement (`sigma_two_pow`), as Mathlib's naming convention does.
5. **Term-level normal form on tactic proofs.** M1a's output for `Euclid` is 90 times the source,
   because `ring_nf` after `rw` is expanded, and `Euler` is 20 times the source because its source
   body is not found, so none of its `grind` calls is kept as a leaf. For a readability pipeline the
   normal form would need to keep such calls as steps (as M1b does for `simp`), and the body match
   would need to handle this proof.
6. **Small fix made to run this:** `scripts/m1c/compress.py` had the learned module
   (`Paclib.Learned.Tactics`) hard-coded, so a run over another corpus would have overwritten the
   committed M1c library. It now takes `--learned-module`, and `scripts/m1c/check.py` takes the
   module as an optional third argument. The defaults are unchanged, so the M1c run and its CI check
   are not affected.

## Files

* `CaseStudies/EuclidEuler/Original.lean`: the hand-written proof, ported.
* `CaseStudies/EuclidEuler/Clean.lean`: the cleaned-up proof (namespace `EuclidEulerClean`).
* `CaseStudies/EuclidEuler/Check.lean`: the statements of the two versions are the same.
* `CaseStudies/EuclidEuler/Learned.lean`: the M1c macro library for this corpus (generated).
* `docs/case-studies/euclid-euler/corpus.txt`, `edits.json`: the corpus and the M1c rewrites
  (generated; CI re-applies and compiles them).
* `scripts/case-studies/euclid-euler.sh`: reproduces everything above.
