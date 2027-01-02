# The exact? rule

`scripts/exact/check.py` asks whether Mathlib already proves a lemma. What the library does with the answer is a rule of [SPEC §9.1](../SPEC.md#91-what-goes-in), and this page has the tool, the results and the record.

## What it should do

**Rule** (settled with the project owner, 2026-12-25). A lemma does not go into paclib if
`exact?` proves it from Mathlib alone. The proof that `exact?` finds applies one theorem that
Mathlib or Lean already has, so the lemma is an instance of a pattern that is already there, not a
new step. Each lemma removed this way is recorded below with that proof. This list is the start of
paclib's patterns.

Since 2026-12-27 a lemma that is a case of one Mathlib theorem stays out too, even if `exact?` misses it ([SPEC §9.1](../SPEC.md#91-what-goes-in)). The tool does not see those. The first use was for the statements of A5:
115 of 341 ([A5-library.md](A5-library.md)). The results below are from before that, except those of [A5-library.md](A5-library.md) and the
[second pass over the A4 lemmas](#the-second-pass-over-the-a4-lemmas).

## Using it

The [review check](review-check.md) runs `exact?` on every new lemma of a branch, and that is the usual way. For a list of statements that are not in the library yet, one on each line of a Lean file as the
antiunifier writes them, there is [scripts/exact/check.py](../scripts/exact/check.py). The start of the script says how to call it.

## How it works

* `exact?` runs in a file that imports `Mathlib` and nothing from paclib, so it cannot find the
  lemma itself or one of its neighbours. For lemmas about paclib's own definitions, the file has a
  copy of those definitions and no paclib lemma ([scripts/exact/d1.lean](../scripts/exact/d1.lean)).
* Each statement is checked as `example : STATEMENT := by intros; exact?`, at 1,000,000 heartbeats.
  A proof that `exact?` finds counts only after it compiles on its own. A time-out counts as not
  proved.
* [scripts/exact/check.py](../scripts/exact/check.py) does all of this for files written one
  statement per line, as the antiunifier writes them. Its output for the A4 lemmas is
  [scripts/exact/a4.json](../scripts/exact/a4.json). With four Lean processes the 53 lemmas take
  about 8 minutes.
* The first version of the script counted a statement as kept when its Lean process died before reaching it
  ([A5.md](A5.md) §9). With the corrected script, `exact?` still proves none of the 27 A4 lemmas and none of
  the 17 D1 lemmas kept below (2026-12-26).

## How it is tested

There is no test of its own in CI. Each proof that `exact?` finds is compiled by itself before it counts, so a lemma is never taken out for a wrong reason. In the other direction a mistake can happen: the first
version of the script counted a statement as kept when its process died, and the 44 lemmas kept until then were checked again with the corrected one.

The lemmas on which `exact?` had run out of time in one run were looked for again with a small budget for each candidate, and nothing was found ([existing-tools.md](existing-tools.md) §6).

## What it can't do yet

The rule is a floor. A lemma one short step from Mathlib passes it when `exact?` does not find that
step, as `(0 : ℝ) < 2 ^ n` did, which is `pow_pos two_pos n`. Some of the 27 A4 lemmas also had a repeated
hypothesis or an implication as a hypothesis, which come from how the antiunifier reads `have` steps.

`exact?` has one time budget for all of its candidates, and a few on suprema can use it up. Giving each candidate its own small budget worked better in a trial ([existing-tools.md](existing-tools.md) §6), and is not built in yet.

The antiunifier does not apply the rule by itself: it catches a Mathlib theorem only when the naming tool suggests its name. So the rule is run afterwards. The lemmas that A4 placed in the corpus files have not been checked.

## Results

| Lemmas | Checked | Proved by `exact?` | Kept |
|---|---|---|---|
| Already in `Paclib/` (D1: `Paclib.Algebra.Order.Floor.Div`, `Paclib.Probability.Martingale.Basic`) | 27 | 10 | 17 |
| Staged by A4 in `scripts/au/a4/library` | 53 | 26 | 27 |

Later lemmas are checked on their own pages: [crypto-notes.md](crypto-notes.md) §2 (134 statements, 11 proved by `exact?`),
and [A5-library.md](A5-library.md) (341 statements from the VP ≠ VNP and ETH projects, sorted by their general form).

**D1.** The 10 lemmas that `exact?` proves are the ones D1 wrote on purpose with Mathlib's own
statements, to show that the shared part gives Mathlib's lemmas back: `floorDiv_zero`,
`ceilDiv_zero`, and `stronglyMeasurable`, `congr`, `add` and `neg` for `Submartingale` and
`Supermartingale`. `exact?` finds Mathlib's lemma of the same name each time. They are now
`example`s whose type is Mathlib's lemma (`type_of% @MeasureTheory.Submartingale.add`), so the
check stays and paclib states nothing twice. The 17 lemmas about `IsRoundedDiv` and
`AdaptedIntegrable` and the links to Mathlib (`submartingale_iff` and the others) stay; `exact?`
proves none of them.

**A4.** The 27 lemmas kept are now in `Paclib/`, in 9 modules at the paths of the Mathlib files they
can first follow (SPEC §9.1), and built in CI as the `Lemmas` library. One module,
`Paclib.Data.EReal.Basic`, had only a removed lemma and is gone. No kept lemma used a removed one.
Two lemmas timed out and are kept: `two_pow_add_one_mul` and `tsum_one_div_three_pow`.

`scripts/au/a4/library` is left as it was: it is the output of the A4 run, and the rewritten corpus
files in `scripts/au/a4/edits` call its lemmas.

## The second pass over the A4 lemmas

On 2026-12-27 the generalizer ran on all of paclib, and the A4 lemmas went through the sorting of [SPEC §9.6](../SPEC.md#96-how-mathematics-comes-in), which they had not been
through before. Of the 27, 13 are now general lemmas and 14 are out. `CaseStudies/A4/OldStatements.lean` proves the old statements
from the new ones, and it is part of the build.

**In general form.** They hold in any ordered ring, field, monoid or topological order that has what the proof uses, and hypotheses that
followed from the others are gone.

| Old lemma | Now | Module |
|---|---|---|
| `sub_sub_div_two_pos` | `sub_div_pos` | `Paclib.Algebra.Order.Field.Basic` |
| `div_two_pow_add_one_nonneg` | `div_pow_nonneg` | `Paclib.Algebra.Order.Field.Basic` |
| `mem_Ico_zero_one` | `Set.mem_Ico_of_mem_Icc_of_lt` | `Paclib.Order.Interval.Set.Defs` |
| `two_pow_add_one_mul` | `pow_add_one_mul` | `Paclib.Algebra.Group.Basic` |
| `two_pow_mul_nonneg` | `pow_mul_nonneg` | `Paclib.Algebra.Order.Ring.Defs` |
| `neg_nonneg_of_neg` | `neg_nonneg_of_neg` | `Paclib.Algebra.Order.Group.Unbundled.Basic` |
| `two_mul_floor_le_floor_two_mul` | `Nat.mul_floor_le_floor_natCast_mul` | `Paclib.Algebra.Order.Floor.Semiring` |
| `floor_two_mul_lt_two_mul_floor_add_two`, `natCast_floor_two_mul_lt` | `Nat.floor_natCast_mul_lt_mul_floor_add` | `Paclib.Algebra.Order.Floor.Semiring` |
| `div_two_pow_add_one_pos` | `EReal.div_pow_pos` | `Paclib.Data.EReal.Inv` |
| `testBit_eq_false` | `Nat.testBit_eq_false` | `Paclib.Algebra.Group.Nat.Defs` |
| `notMem_mk_sub_of_testBit_eq_false` | `Bool.not_of_eq_true_iff_of_eq_false` | `Paclib.Data.Bool.Basic` |
| `exists_pos` | `Filter.Tendsto.exists_lt` | `Paclib.Topology.Order.Basic` |
| `summable_const` | `summable_div_pow` | `Paclib.Analysis.SpecificLimits.Normed` |

**Cases of one Mathlib theorem**, which are out.

| Lemma | Theorem |
|---|---|
| `false_of_eq_of_le_and_lt` | `ne_of_lt` |
| `two_zpow_pos` | `zpow_pos` |
| `two_pow_pos`, `two_pow_add_one_pos` | `pow_pos` |
| `floor_eq_zero` | `Nat.floor_eq_zero` |
| `natCast_floor_two_mul_le_two_mul` | `Nat.floor_le` |
| `two_mul_lt_two_mul_natCast_floor_add_one` | `mul_lt_mul_of_pos_left` |
| `mem_mk_sub_of_testBit_eq_true` | `Iff.mp` |
| `lt_top_imp_eq` | `ENNReal.coe_toNNReal` |
| `not_add_lt` | `Nat.le_add_left` |
| `tsum_one_div_three_pow` | `tsum_geometric_of_lt_one` |
| `summable_one` | `summable_geometric_of_lt_one` |

## Later passes

On 2026-12-29 the tools ran on all of paclib again. Six lemmas from the VP ≠ VNP, ETH and crypto-notes projects turned out to be cases of one theorem, and
are out ([existing-tools.md](existing-tools.md), §3).

## The lemmas removed, with their Mathlib proofs

The proof is what `exact?` printed, after `intros`. `h`, `h_1`, … are the hypotheses in order.
Some proofs use a theorem about another type that unfolds to the right statement, such as
`Prod.mk_le_mk.mp h` for membership in `Set.Icc`, or `String.Pos.Raw.mk_le_mk.mp h` for `≥`. The
pattern there is the unfolding (`Set.mem_Icc.mp`, `ge_iff_le`), not that theorem.

### From A4

| Lemma | Module | Statement | Proof |
|---|---|---|---|
| `lt_ofNat_two_pow_add` | `Paclib.Algebra.Group.Nat.Defs` | `∀ {k k' : ℕ} ⦃j : Fin (OfNat.ofNat 2 ^ (k + k'))⦄, j.val < OfNat.ofNat (OfNat.ofNat 2) ^ (k + k')` | `j.isLt` |
| `lt_ofNat_two_pow_add_ofNat_zero` | `Paclib.Algebra.Group.Nat.Defs` | `∀ {k : ℕ} ⦃j : Fin (OfNat.ofNat 2 ^ k)⦄, j.val < OfNat.ofNat (OfNat.ofNat 2) ^ (k + OfNat.ofNat (OfNat.ofNat 0))` | `j.isLt` |
| `floor_two_mul_ge_two_mul_floor` | `Paclib.Algebra.Order.Archimedean.Real.Basic` | `∀ {y : ℝ}, 2 * ⌊y⌋₊ ≤ ⌊2 * y⌋₊ → ⌊2 * y⌋₊ ≥ 2 * ⌊y⌋₊` | `String.Pos.Raw.mk_le_mk.mp h` |
| `lt_natCast_floor_add_one` | `Paclib.Algebra.Order.Archimedean.Real.Basic` | `∀ {y : ℝ}, y < ↑⌊y⌋₊ + 1` | `Nat.lt_floor_add_one y` |
| `floor_two_mul` | `Paclib.Algebra.Order.Archimedean.Real.Basic` | `∀ {z : ℝ}, ⌊2 * z⌋₊ = 2 * (⌊2 * z⌋₊ / 2) + ⌊2 * z⌋₊ % 2` | `Eq.symm (Nat.div_add_mod ⌊2 * z⌋₊ 2)` |
| `floor_two_mul_lt_two_mul_floor_add_two_of_floor_two_mul_lt_two_mul_floor_add_two_of_lt_natCast_floor_add_one` | `Paclib.Algebra.Order.Archimedean.Real.Basic` | `∀ {y : ℝ}, (y < ↑⌊y⌋₊ + 1 → ⌊2 * y⌋₊ < 2 * ⌊y⌋₊ + 2) → y < ↑⌊y⌋₊ + 1 → ⌊2 * y⌋₊ < 2 * ⌊y⌋₊ + 2` | `Nat.lt_of_succ_le (h h_1)` |
| `floor_two_mul_lt_two_mul_floor_add_two_of_natCast_floor_two_mul_le_two_mul_of_floor_two_mul_lt_two_mul_floor_add_two_of_lt_natCast_floor_add_one` | `Paclib.Algebra.Order.Archimedean.Real.Basic` | `∀ {y : ℝ}, ↑⌊2 * y⌋₊ ≤ 2 * y → (y < ↑⌊y⌋₊ + 1 → ↑⌊2 * y⌋₊ ≤ 2 * y → ⌊2 * y⌋₊ < 2 * ⌊y⌋₊ + 2) → y < ↑⌊y⌋₊ + 1 → ⌊2 * y⌋₊ < 2 * ⌊y⌋₊ + 2` | `Nat.lt_of_succ_le (h_1 h_2 h)` |
| `two_mul_floor_le` | `Paclib.Algebra.Order.Archimedean.Real.Basic` | `∀ {y : ℝ}, ↑⌊y⌋₊ ≤ y → (↑⌊y⌋₊ ≤ y → 2 * ⌊y⌋₊ ≤ ⌊2 * y⌋₊) → 2 * ⌊y⌋₊ ≤ ⌊2 * y⌋₊` | `String.Pos.Raw.mk_le_mk.mp (h_1 h)` |
| `natCast_floor_le` | `Paclib.Algebra.Order.Archimedean.Real.Basic` | `∀ {y : ℝ}, 0 ≤ y → ↑⌊y⌋₊ ≤ y` | `Nat.floor_le h` |
| `le_and_le` | `Paclib.Basic.Real.Basic` | `∀ {a₁ b₁ b₂ : ℝ}, b₂ ∈ Set.Icc a₁ b₁ → a₁ ≤ b₂ ∧ b₂ ≤ b₁` | `Prod.mk_le_mk.mp h` |
| `lt_and_lt` | `Paclib.Basic.Real.Basic` | `∀ {a₁ b₁ b₂ : ℝ}, b₂ ∈ Set.Ioo a₁ b₁ → a₁ < b₂ ∧ b₂ < b₁` | `Set.mem_Ioo.mp h` |
| `mem_Ioc_of_lt` | `Paclib.Basic.Real.Basic` | `∀ {a₂ b₂ : ℝ}, a₂ < b₂ → b₂ ∈ Set.Ioc a₂ b₂` | `Set.right_mem_Ioc.mpr h` |
| `le_and_lt` | `Paclib.Basic.Real.Basic` | `∀ {b₁ a₂ b₂ : ℝ}, b₁ ∈ Set.Ico a₂ b₂ → a₂ ≤ b₁ ∧ b₁ < b₂` | `Set.mem_Ico.mp h` |
| `false_of_false_of_le_and_lt_of_eq_of_mem_Ico` | `Paclib.Basic.Real.Basic` | `∀ {b₁ a₂ b₂ : ℝ}, (b₁ = b₂ → a₂ ≤ b₁ ∧ b₁ < b₂ → False) → (b₁ ∈ Set.Ico a₂ b₂ → a₂ ≤ b₁ ∧ b₁ < b₂) → b₁ = b₂ → b₁ ∈ Set.Ico a₂ b₂ → False` | `(iff_false_intro (h h_2)).mp (h_1 (h_1 h_3))` |
| `mem_Icc_of_le` | `Paclib.Basic.Real.Basic` | `∀ {a₂ b₂ : ℝ}, a₂ ≤ b₂ → a₂ ∈ Set.Icc a₂ b₂` | `Set.left_mem_Icc.mpr h` |
| `mem_of_le` | `Paclib.Basic.Real.Basic` | `∀ {a₂ b₂ : ℝ}, a₂ ≤ b₂ → b₂ ∈ Set.Icc a₂ b₂` | `Set.right_mem_Icc.mpr h` |
| `le_and` | `Paclib.Basic.Real.Basic` | `∀ {b₁ a₂ b₂ : ℝ}, b₁ ∈ Set.Icc a₂ b₂ → a₂ ≤ b₁ ∧ b₁ ≤ b₂` | `Prod.mk_le_mk.mp h` |
| `neg_le_and_le` | `Paclib.Basic.Real.Basic` | `∀ {f : ℝ → ℝ} (M x : ℝ), \|f x\| ≤ M → -M ≤ f x ∧ f x ≤ M` | `abs_le.mp h` |
| `two_pow_ne_zero` | `Paclib.Basic.Real.Basic` | `∀ (n : ℕ), (2 : ℝ) ^ n ≠ (0 : ℝ)` | `Ne.symm (NeZero.ne' (2 ^ n))` |
| `div_two_pos` | `Paclib.Basic.Real.Basic` | `∀ (ε : ℝ), 0 < ε → 0 < ε / 2` | `half_pos h` |
| `two_pow_add_one` | `Paclib.Basic.Real.Basic` | `∀ (n : ℕ), (2 : ℝ) ^ (n + (1 : ℕ)) = (2 : ℝ) * (2 : ℝ) ^ n` | `pow_succ' 2 n` |
| `mem_Icc_zero_one` | `Paclib.Basic.Real.Basic` | `(0 : ℝ) ∈ Set.Icc (0 : ℝ) (1 : ℝ)` | `unitInterval.zero_mem` |
| `two_pow_add_one_nonneg` | `Paclib.Basic.Real.Basic` | `∀ (k : ℕ), (0 : ℝ) < (2 : ℝ) ^ (k + (1 : ℕ)) → (0 : ℝ) ≤ (2 : ℝ) ^ (k + (1 : ℕ))` | `Std.le_of_lt h` |
| `pos_of_pos` | `Paclib.Data.EReal.Basic` | `∀ (r : ℝ), r.toEReal > OfNat.ofNat 0 → OfNat.ofNat 0 < r` | `EReal.coe_pos.mp h` |
| `val_lt_2` | `Paclib.Init.Prelude` | `∀ {d₂ : ℕ} (j : Fin d₂), ↑j < d₂` | `j.isLt` |
| `Filter.Tendsto.le` | `Paclib.Topology.Order.Real` | `∀ {y : ℕ → ENNReal} {y₀ : ENNReal}, Filter.Tendsto y Filter.atTop (nhds y₀) → Monotone y → ∀ (n : ℕ), y n ≤ y₀` | `Monotone.ge_of_tendsto h_1 h n` |

### From D1

| Lemma | Proof |
|---|---|
| `Paclib.floorDiv_zero` | `floorDiv_zero b` |
| `Paclib.ceilDiv_zero` | `ceilDiv_zero b` |
| `Paclib.Submartingale.stronglyMeasurable` | `Submartingale.stronglyMeasurable hf i` |
| `Paclib.Supermartingale.stronglyMeasurable` | `Supermartingale.stronglyMeasurable hf i` |
| `Paclib.Submartingale.congr` | `Submartingale.congr hf hg h_eq` |
| `Paclib.Supermartingale.congr` | `Supermartingale.congr hf hg h_eq` |
| `Paclib.Submartingale.add` | `Submartingale.add hf hg` |
| `Paclib.Supermartingale.add` | `Supermartingale.add hf hg` |
| `Paclib.Submartingale.neg` | `Submartingale.neg hf` |
| `Paclib.Supermartingale.neg` | `Supermartingale.neg hf` |
