# The 341 repeated statements of the VP ≠ VNP and ETH projects

[A5](A5.md) listed the statements that occur at least twice in the VP ≠ VNP and ETH projects of
[anthropics/formal-math](https://github.com/anthropics/formal-math) (commit `6bb031d`) and
[openai/math](https://github.com/openai/math) (commit `25d68c0`), and that mention only Lean and Mathlib. `exact?` did not
prove 341 of them ([A5-lemmas.md](A5-lemmas.md)). This page says where each one went. Both repositories are under the Apache 2.0 licence, as paclib is.

| | Statements |
|---|---|
| Cases of a lemma that is new in paclib (151 lemmas, in 54 modules) | 199 |
| Cases of a lemma that paclib already had (`Real.log_two_pos`) | 2 |
| Cases of a Mathlib theorem (62 theorems) | 122 |
| Left out | 18 |
| **All** | **341** |

`CaseStudies/A5/Repeats.lean` proves the 323 statements of the first three rows as they stood in the projects, each from the lemma it
is a case of. It is part of the build.

## How it was done

**Again in paclib's Mathlib.** The projects are on Lean 4.33.1 and 4.34.1, and paclib is on 4.36.0. All 341 statements still make sense
there. `exact?` now proves two of them (62 and 107), so 339 were still open.

**General forms.** Most statements are cases of something simpler. `K ≤ K ^ 8`, `h ≤ h ^ 3` and thirteen more are cases of `m ≤ m ^ n`. So
each statement was first put in general form, by these steps:

* numbers and other constants become variables, and a property the proof uses becomes a hypothesis;
* hypotheses that are not needed go, and so do conclusions weaker than what holds;
* an equation such as `E = 2 ^ (δ / 2 * n)` is substituted;
* for natural numbers, `1 ≤ n` is written `0 < n`, and `m + 1 ≤ n` is written `m < n`, as in Mathlib.

28 of the 151 lemmas cover two or more of the statements, 76 in all.

**The exact? rule on the general form.** If the general form is a theorem of Mathlib, the statement is a case of a pattern that Mathlib has, and it is
not in paclib. That is the third row of the table. The project owner settled this on 2026-12-27, and it is now part of the rule
(SPEC §9.1). `Repeats.lean` proves the 122 statements from those theorems.

`exact?` was also run on the general lemmas ([a5-library.json](../scripts/exact/a5-library.json)). It proved two, and those are not in
paclib: `p a` from `a ∈ s.filter p`, and `1 ≤ a * r` from `1 / a ≤ r`. Seven of the others timed out, which counts as not proved.

**Places.** Each lemma is at the path of the last Mathlib module that its statement or its proof needs, found with `scripts/corpora/Home.lean`. Where two
modules fit and neither imports the other, we chose. When a proof uses another new lemma, its file imports that lemma's file.

**Proofs.** The proofs are new. A5 kept the statements only, so they were not compared with the ones in the projects. They are in H-form (`scripts/hform/run.py --check`, also in CI) and
use only Lean's three standard axioms.

**Left out.** Twelve statements have constants or hypotheses that only make sense inside one proof, such as
`40 * (n + 1) ^ 4 ≤ n ^ 700 + 700`. Six are arithmetic with fixed numbers, such as `3 / 2 = 1 + 1 / 2`. They are the last table. This was our
choice, and SPEC §2 asks for no selection by quality, so say if any of them should go in.

**Changed since** (2026-12-27). `PNat.natCast_sub_one` and `two_pow_pos` turned out to be cases of `Nat.cast_pred` and `pow_pos`, so they are
out, and the table counts their statements under Mathlib. `List.sum_map_le_mul_sum_map` now holds in any ordered semiring.
On 2026-12-29 four more turned out to be cases of `Finset.notMem_union`, `Fintype.card_pos_iff`, `Finset.sum_le_card_nsmul` and `iteInduction`, and
`Real.sum_one_div_natCast_sq_le` now holds for any finite set in place of `Finset.Ioc 0 n` ([existing-tools.md](existing-tools.md)).

## How to run it again

```sh
python3 scripts/exact/check.py --out scripts/au/a5/recheck.json FILE     # the 341 statements, one theorem per line, named L1 to L341
python3 scripts/au/a5/library.py                                       # Repeats.lean and the tables below
lake build Lemmas CaseStudies
```

`scripts/au/a5/library.txt` has the lemma and the proof for each statement.

The numbers in the tables are places in the list of [A5-lemmas.md](A5-lemmas.md), and in `recheck.json`. Occurrences are counted as there: theorems and `have` steps
in Anthropic's projects, and theorems only in OpenAI's.

<!-- tables -->

## New in paclib

| Lemma | Module | Statements | Occurrences |
|---|---|---|---|
| `Multiset.sum_sub_add` | `Paclib.Algebra.Order.BigOperators.Group.Multiset` | 1 | 24 |
| `Real.natCast_le_logb` | `Paclib.Analysis.SpecialFunctions.Log.Base` | 17, 30, 31, 37, 57, 329 | 22 |
| `Function.extend_eq` | `Paclib.Logic.Function.Basic` | 10, 26, 78, 237 | 15 |
| `Nat.mul_pow_le_pow_add` | `Paclib.Algebra.Ring.Nat` | 12, 50, 51, 114 | 14 |
| `List.sum_map_le_length_mul` | `Paclib.Algebra.Order.BigOperators.Group.List` | 9, 47, 245, 253 | 13 |
| `Nat.mul_add_lt_mul` | `Paclib.Data.Nat.Basic` | 15, 197, 224, 225, 232 | 13 |
| `Nat.natCast_factorial_ne_zero` | `Paclib.Data.Nat.Factorial.Cast` | 4, 184, 185 | 13 |
| `mul_pow_pos` | `Paclib.Algebra.Order.Ring.Defs` | 72, 176, 193, 196, 221, 267 | 13 |
| `Nat.size_le_self` | `Paclib.Data.Nat.Size` | 3, 211 | 11 |
| `Fintype.natCast_card_pos` | `Paclib.Data.Fintype.Card` | 7, 273 | 10 |
| `mul_natCast_nonneg` | `Paclib.Data.Nat.Cast.Order.Ring` | 38, 177, 213 | 8 |
| `Nat.add_mul_div_eq_of_lt` | `Paclib.Data.Nat.Basic` | 43, 188, 227 | 7 |
| `Nat.natCast_lt_two_pow` | `Paclib.Data.Nat.Cast.Order.Ring` | 23, 79 | 7 |
| `Real.one_div_two_lt_log_two` | `Paclib.Analysis.Complex.ExponentialBounds` | 39, 53 | 7 |
| `List.any_false` | `Paclib.Data.List.Basic` | 11 | 6 |
| `Nat.pos_of_pos_of_pow_le` | `Paclib.Data.Nat.Basic` | 58, 87 | 6 |
| `Nat.size_mul_le` | `Paclib.Data.Nat.Size` | 19, 131 | 6 |
| `List.length_flatten_of_length_eq` | `Paclib.Algebra.BigOperators.Group.List.Basic` | 76, 251 | 5 |
| `List.map_val_finRange` | `Paclib.Data.List.FinRange` | 75, 223 | 5 |
| `Nat.size_le_two_mul_sqrt_add_two` | `Paclib.Data.Nat.Size` | 85, 202 | 5 |
| `div_mul_le_one_div` | `Paclib.Algebra.Order.Field.Basic` | 18 | 5 |
| `Fin.ne_of_le_of_lt` | `Paclib.Data.Fin.Basic` | 28 | 4 |
| `Fin.not_exists_castAdd_eq_of_le` | `Paclib.Data.Fin.Basic` | 259, 260 | 4 |
| `Fin.ofNat_add_one` | `Paclib.Algebra.Group.Fin.Basic` | 226, 229 | 4 |
| `Fin.update_append_castAdd` | `Paclib.Data.Fin.Tuple.Basic` | 21 | 4 |
| `Fin.update_append_natAdd` | `Paclib.Data.Fin.Tuple.Basic` | 22 | 4 |
| `Finset.two_mul_card_filter_lt_add_card` | `Paclib.Data.Fintype.Prod` | 134, 302 | 4 |
| `Int.natAbs_le_of_abs_le_natCast` | `Paclib.Algebra.Order.Group.Unbundled.Int` | 137, 167 | 4 |
| `List.exists_map_eq` | `Paclib.Data.List.Basic` | 27 | 4 |
| `List.replicate_append_cons` | `Paclib.Data.List.Basic` | 103, 252 | 4 |
| `Nat.mul_le_mul_comm` | `Paclib.Algebra.Ring.Nat` | 35 | 4 |
| `Nat.mul_mul_sub` | `Paclib.Algebra.Ring.Nat` | 34 | 4 |
| `Nat.natCast_le_natCast_mul_natCast` | `Paclib.Data.Nat.Cast.Order.Ring` | 117, 154 | 4 |
| `Nat.pow_le_two_pow_mul` | `Paclib.Data.Nat.Basic` | 161, 187 | 4 |
| `Nat.sub_add_one_eq_of_sub_add_one_eq` | `Paclib.Data.Nat.Basic` | 298, 299 | 4 |
| `Real.logb_two_two_mul_natCast_le` | `Paclib.Analysis.SpecialFunctions.Log.Base` | 33 | 4 |
| `Real.rpow_mul_rpow` | `Paclib.Analysis.SpecialFunctions.Pow.Real` | 166, 178 | 4 |
| `pow_pos_of_pos_of_le` | `Paclib.Algebra.Order.Ring.Defs` | 190, 305 | 4 |
| `Finsupp.degree_sub_single_one_add_one` | `Paclib.Data.Finsupp.Weight` | 82 | 3 |
| `List.length_flatMap_le_length_mul` | `Paclib.Algebra.Order.BigOperators.Group.List` | 40 | 3 |
| `List.sum_map_div` | `Paclib.Algebra.BigOperators.Ring.List` | 77 | 3 |
| `Multiset.sum_erase_le` | `Paclib.Algebra.Order.BigOperators.Group.Multiset` | 55 | 3 |
| `Nat.cast_le_mul_cast_div_add_one` | `Paclib.Data.Nat.Cast.Order.Ring` | 74 | 3 |
| `Nat.clog_le` | `Paclib.Data.Nat.Log` | 44 | 3 |
| `Nat.eq_and_eq_of_mul_add_eq_mul_add` | `Paclib.Data.Nat.Basic` | 46 | 3 |
| `Nat.le_mul_pow` | `Paclib.Data.Nat.Basic` | 64 | 3 |
| `Nat.le_of_pow_le` | `Paclib.Data.Nat.Basic` | 92 | 3 |
| `Nat.natCast_factorial_pos` | `Paclib.Data.Nat.Factorial.Cast` | 54 | 3 |
| `Nat.natCast_sub_natCast_nonneg` | `Paclib.Algebra.Order.Field.Basic` | 70 | 3 |
| `Nat.pow_le_two_pow_mul_size` | `Paclib.Data.Nat.Size` | 52 | 3 |
| `Nat.size_le_mul_size` | `Paclib.Data.Nat.Size` | 93 | 3 |
| `Nat.two_mul_mul_sub_one_div_two` | `Paclib.Algebra.Group.Nat.Even` | 89 | 3 |
| `div_add_one_pos` | `Paclib.Algebra.Order.Field.Basic` | 49 | 3 |
| `one_add_mul_natCast_pos` | `Paclib.Data.Nat.Cast.Order.Ring` | 69 | 3 |
| `Equiv.extend_eq_symm` | `Paclib.Logic.Equiv.Defs` | 256 | 2 |
| `Fin.coe_finRotate_symm_zero` | `Paclib.Logic.Equiv.Fin.Rotate` | 234 | 2 |
| `Fin.finRotate_ne` | `Paclib.GroupTheory.Perm.Fin` | 230 | 2 |
| `Fin.sub_one_ne_left` | `Paclib.Algebra.Group.Fin.Basic` | 110 | 2 |
| `Finset.sum_div_const_le_sum_div` | `Paclib.Algebra.Order.BigOperators.Group.Finset` | 108 | 2 |
| `Finset.sum_mul_le_sum_mul_mul` | `Paclib.Algebra.Order.BigOperators.Group.Finset` | 206 | 2 |
| `Finset.sum_powerset_const_pow_card` | `Paclib.Algebra.BigOperators.Ring.Finset` | 143 | 2 |
| `Finset.sum_sq_nonneg` | `Paclib.Algebra.Order.BigOperators.Group.Finset` | 272 | 2 |
| `Fintype.card_prod_le_sq` | `Paclib.Data.Fintype.Prod` | 285 | 2 |
| `Function.ne_of_not_exists_eq` | `Paclib.Logic.Function.Basic` | 271 | 2 |
| `Int.ediv_natCast_eq_ite` | `Paclib.Algebra.EuclideanDomain.Int` | 120 | 2 |
| `Int.emod_natCast_eq_ite` | `Paclib.Algebra.EuclideanDomain.Int` | 142 | 2 |
| `Int.natCast_natAbs_lt` | `Paclib.Algebra.Order.Group.Unbundled.Int` | 160 | 2 |
| `List.IsPrefix.getD_congr` | `Paclib.Data.List.GetD` | 119 | 2 |
| `List.Nodup.sum_map` | `Paclib.Algebra.BigOperators.Group.Finset.Basic` | 241 | 2 |
| `List.decide_drop_length_sub_ne_nil` | `Paclib.Data.List.Basic` | 276 | 2 |
| `List.foldl_headD_or` | `Paclib.Data.List.Basic` | 255 | 2 |
| `List.length_eq_card` | `Paclib.Data.Fintype.Card` | 239 | 2 |
| `List.length_flatMap_of_length_eq` | `Paclib.Algebra.BigOperators.Group.List.Basic` | 248 | 2 |
| `List.length_flatten_ofFn` | `Paclib.Algebra.BigOperators.Fin` | 322 | 2 |
| `List.lookup_cons_prodMk_of_ne` | `Paclib.Data.List.Basic` | 254 | 2 |
| `List.mem_flatten_of_mem_getD_nil` | `Paclib.Data.List.GetD` | 136 | 2 |
| `List.ofFn_eq_flatten` | `Paclib.Data.List.OfFn` | 102 | 2 |
| `List.replicate_eq_replicate_iff` | `Paclib.Data.List.Basic` | 249 | 2 |
| `List.sum_map_flatMap` | `Paclib.Algebra.BigOperators.Group.List.Basic` | 128 | 2 |
| `List.sum_map_le_mul_sum_map` | `Paclib.Algebra.Order.BigOperators.Group.List` | 296 | 2 |
| `List.sum_map_le_sum` | `Paclib.Algebra.Order.BigOperators.Group.List` | 311 | 2 |
| `List.sum_map_product` | `Paclib.Algebra.BigOperators.Group.List.Basic` | 242 | 2 |
| `List.take_append_append_of_length_eq` | `Paclib.Data.List.Basic` | 265 | 2 |
| `List.zipWith_ofFn_ofFn` | `Paclib.Data.List.OfFn` | 246 | 2 |
| `Multiset.toFinsupp_erase` | `Paclib.Data.Finsupp.Multiset` | 129 | 2 |
| `MvPolynomial.finSuccEquiv_rename_succ` | `Paclib.Algebra.MvPolynomial.Equiv` | 231 | 2 |
| `Nat.add_mul_mod_eq_of_lt` | `Paclib.Data.Nat.Basic` | 228 | 2 |
| `Nat.cast_choose_mul_factorial_mul_factorial` | `Paclib.Data.Nat.Choose.Basic` | 186 | 2 |
| `Nat.clog_two` | `Paclib.Data.Nat.Log` | 141 | 2 |
| `Nat.clog_two_of_one_lt` | `Paclib.Data.Nat.Log` | 247 | 2 |
| `Nat.digits_two` | `Paclib.Data.Nat.Digits.Lemmas` | 257 | 2 |
| `Nat.factorial_le_two_pow_mul_self` | `Paclib.Data.Nat.Factorial.Basic` | 313 | 2 |
| `Nat.length_bits_le` | `Paclib.Data.Nat.Size` | 100 | 2 |
| `Nat.lt_div_add_one_mul` | `Paclib.Algebra.Ring.Nat` | 152 | 2 |
| `Nat.lt_of_add_add_one_eq` | `Paclib.Data.Nat.Basic` | 111 | 2 |
| `Nat.mod_four` | `Paclib.Data.Nat.Basic` | 287 | 2 |
| `Nat.mul_add_mul_mul_le_two_mul_mul` | `Paclib.Algebra.Ring.Nat` | 153 | 2 |
| `Nat.mul_add_one_pos` | `Paclib.Data.Nat.Basic` | 204 | 2 |
| `Nat.mul_add_two_mul_le` | `Paclib.Algebra.Ring.Nat` | 283 | 2 |
| `Nat.mul_pow_mono` | `Paclib.Data.Nat.Basic` | 220 | 2 |
| `Nat.natCast_mul_natCast_mono` | `Paclib.Data.Nat.Cast.Order.Ring` | 116 | 2 |
| `Nat.natCast_pow_le_natCast` | `Paclib.Data.Nat.Cast.Order.Ring` | 310 | 2 |
| `Nat.pos_and_pos_of_lt_div` | `Paclib.Algebra.Order.Field.Basic` | 205 | 2 |
| `Nat.pow_add_pow_lt_pow` | `Paclib.Algebra.Ring.Nat` | 238 | 2 |
| `Nat.pow_le_mul` | `Paclib.Data.Nat.Basic` | 288 | 2 |
| `Nat.size_pow_le_mul_size` | `Paclib.Data.Nat.Size` | 262 | 2 |
| `Nat.size_two_pow_mul_le` | `Paclib.Data.Nat.Size` | 290 | 2 |
| `Nat.sub_add_one_eq_of_sub_eq_add_one` | `Paclib.Data.Nat.Basic` | 297 | 2 |
| `Nat.sub_eq_sub_succ_add_one` | `Paclib.Data.Nat.Basic` | 300 | 2 |
| `Nat.sub_lt_of_pos_of_pos_of_le` | `Paclib.Data.Nat.Basic` | 210 | 2 |
| `Nat.two_mul_le_two_pow` | `Paclib.Algebra.Ring.Nat` | 181 | 2 |
| `Nat.two_mul_sum_Icc_one_id` | `Paclib.Algebra.BigOperators.Intervals` | 292 | 2 |
| `Nat.two_pow_size_le_two_mul` | `Paclib.Data.Nat.Size` | 122 | 2 |
| `Nat.two_pow_size_sub_one_le` | `Paclib.Data.Nat.Size` | 121 | 2 |
| `Option.map_snd_eq_some_iff` | `Paclib.Data.Option.Basic` | 233 | 2 |
| `Polynomial.eq_C_coeff_zero_add_X_mul_divX` | `Paclib.Algebra.Polynomial.Inductions` | 278 | 2 |
| `Rat.le_of_ratCast_lt_min_ratCast` | `Paclib.Data.Rat.Cast.Order` | 168 | 2 |
| `Rat.natCast_natAbs_num_div_natCast_den` | `Paclib.Data.Rat.Cast.Order` | 244 | 2 |
| `Real.exists_add_two_pow_le_mul_two_rpow` | `Paclib.Analysis.SpecialFunctions.Pow.Real` | 217 | 2 |
| `Real.exp_one_le_three` | `Paclib.Analysis.Complex.ExponentialBounds` | 199 | 2 |
| `Real.logb_self_pow` | `Paclib.Analysis.SpecialFunctions.Log.Base` | 207 | 2 |
| `Real.logb_two_natCast_add_two_pow_le` | `Paclib.Analysis.SpecialFunctions.Log.Base` | 124 | 2 |
| `Real.logb_two_rpow_div_le` | `Paclib.Analysis.SpecialFunctions.Log.Base` | 320 | 2 |
| `Real.natCast_clog_two_ceil_lt` | `Paclib.Analysis.SpecialFunctions.Log.Base` | 327 | 2 |
| `Real.natCast_le_logb_two_natCast_mul_natCast` | `Paclib.Analysis.SpecialFunctions.Log.Base` | 306 | 2 |
| `Real.natCast_size_le_two_mul_logb_two_natCast` | `Paclib.Analysis.SpecialFunctions.Log.Base` | 127 | 2 |
| `Real.natCast_size_pow_le` | `Paclib.Analysis.SpecialFunctions.Log.Base` | 334 | 2 |
| `Real.rpow_mul_rpow_le_rpow` | `Paclib.Analysis.SpecialFunctions.Pow.Real` | 215 | 2 |
| `Real.rpow_one_div_natCast_pow` | `Paclib.Analysis.SpecialFunctions.Pow.Real` | 307 | 2 |
| `Real.sq_pi_div_six_sub_one_div_natCast_le` | `Paclib.NumberTheory.ZetaValues` | 293 | 2 |
| `Real.sum_one_div_natCast_sq_le` | `Paclib.NumberTheory.ZetaValues` | 294 | 2 |
| `Real.sum_range_add_one_natCast_choose_le` | `Paclib.Analysis.Complex.ExponentialBounds` | 144 | 2 |
| `Real.tendsto_logb_natCast_atTop_atTop` | `Paclib.Analysis.SpecialFunctions.Log.Base` | 118 | 2 |
| `ZMod.card_eq_pow_of_linearEquiv` | `Paclib.Algebra.Field.ZMod` | 219 | 2 |
| `ZMod.ne_one_iff` | `Paclib.Data.ZMod.Defs` | 236 | 2 |
| `abs_ite_one_zero_le` | `Paclib.Algebra.Order.Ring.Abs` | 135 | 2 |
| `eq_zero_of_eq_neg` | `Paclib.Algebra.Ring.Defs` | 243 | 2 |
| `isJacobsonRing_int` | `Paclib.RingTheory.Jacobson.Ring` | 264 | 2 |
| `le_left_of_lt_min` | `Paclib.Order.Lattice` | 169 | 2 |
| `le_of_max_max_le` | `Paclib.Order.Lattice` | 281 | 2 |
| `mul_add_one_mul` | `Paclib.Algebra.Ring.Defs` | 151 | 2 |
| `mul_div_add_one_le` | `Paclib.Algebra.Order.Field.Basic` | 112 | 2 |
| `mul_mul_pow_pow` | `Paclib.Algebra.Group.Basic` | 341 | 2 |
| `mul_sq_add_sq_nonneg` | `Paclib.Algebra.Order.Field.Basic` | 280 | 2 |
| `natCast_add_pos` | `Paclib.Data.Nat.Cast.Order.Ring` | 340 | 2 |
| `neg_sub_add` | `Paclib.Algebra.Group.Basic` | 315 | 2 |
| `nonneg_of_one_div_le` | `Paclib.Algebra.Order.Field.Basic` | 123 | 2 |
| `one_div_mul_le` | `Paclib.Algebra.Order.Field.Basic` | 216 | 2 |
| `one_div_pow_add_one` | `Paclib.Algebra.Field.Defs` | 173 | 2 |
| `sub_add_sub_add` | `Paclib.Algebra.Group.Basic` | 314 | 2 |
| `sub_ne_sub_left` | `Paclib.Algebra.Group.Basic` | 277 | 2 |

## Already in paclib

| Lemma | Module | Statements | Occurrences |
|---|---|---|---|
| `Real.log_two_pos` | `Paclib.Analysis.SpecialFunctions.Log.Basic` | 8, 208 | 8 |

## Cases of a Mathlib theorem

| Theorem | Statements | Occurrences | The first of them |
|---|---|---|---|
| `Nat.le_self_pow` | 13, 16, 41, 61, 90, 95, 96, 99, 101, 138, 148, 218, 321, 323, 335 | 40 | `∀ {h : ℕ}, h ≤ h ^ 3` |
| `Nat.cast_pos` | 6, 88, 146, 147, 163, 222, 309 | 21 | `∀ {T : ℕ}, (2 : ℕ) ≤ T → (0 : ℝ) < ↑T` |
| `lt_of_lt_of_le` | 42, 48, 81, 84, 105, 155, 156, 330 | 20 | `∀ {n : ℕ}, (1 : ℝ) ≤ ↑n → (0 : ℝ) < ↑n` |
| `Nat.lt_two_pow_self` | 2 | 13 | `∀ (β : ℕ), β + 1 ≤ 2 ^ β` |
| `Nat.pow_le_pow_right` | 20, 104, 109, 113, 269 | 12 | `∀ (P : ℕ), 1 ≤ P → P ^ 2 ≤ P ^ 3` |
| `le_trans` | 5, 157, 195 | 12 | `∀ (T : ℝ), 1 ≤ T → 0 ≤ T` |
| `Real.one_le_rpow` | 67, 179, 198, 212, 214 | 11 | `∀ {δ : ℝ} (n : ℕ) (E : ℝ), E = 2 ^ (δ / 2 * ↑n) → 0 < δ → 1 ≤ E` |
| `Real.logb_nonneg` | 73, 80, 97, 98 | 10 | `∀ (lam : ℕ), 1 ≤ lam → 0 ≤ Real.logb 2 (2 * ↑lam)` |
| `Subtype.prop` | 14, 279 | 8 | `∀ {I : Type} (q : I) (j : { j // id j = q }), q = ↑j` |
| `Finset.mem_filter` | 91, 275, 289 | 7 | `∀ {E v k : ℕ} (π : E.Partition), Membership.mem (γ := Finset E.Partition) {π \| k ≤ Multiset.count v π.parts} π → Multiset.replicate k v ≤ π.parts` |
| `Real.sqrt_pos` | 83, 316, 339 | 7 | `0 < √2` |
| `div_pos` | 65, 174, 192 | 7 | `∀ (a b : ℕ), (0 : ℕ) < b → (0 : ℕ) < a → (0 : ℝ) < ↑a / ↑b` |
| `pow_add` | 56, 133, 235 | 7 | `∀ (x₀ l : ℕ), 8 * 2 ^ (3 * l + x₀) = 2 ^ (3 * (l + 1) + x₀)` |
| `Nat.lt_mul_div_succ` | 24, 126 | 6 | `∀ (n s : ℕ), n < 2 ^ s * (n / 2 ^ s + 1)` |
| `Nat.cast_le` | 59, 191 | 5 | `∀ (A1 A2 : ℕ), LE.le (α := ℝ) ↑A1 ↑(max A1 A2)` |
| `Rat.cast_le` | 86, 336 | 5 | `∀ {ε : ℚ}, ε ≤ (1 : ℚ) → ↑ε ≤ (1 : ℝ)` |
| `Real.rpow_le_rpow_of_exponent_le` | 68, 172 | 5 | `∀ {δ δ' : ℝ} (n : ℕ), δ ≤ δ' → (2 : ℝ) ^ (δ * ↑n) ≤ (2 : ℝ) ^ (δ' * ↑n)` |
| `Finset.notMem_union` | 258, 261 | 4 | `∀ {R : Type} [DecidableEq R] {i : R} {left right : Finset R}, i ∉ right → i ∉ left → i ∉ left ∪ right` |
| `Nat.cast_ne_zero` | 304, 308 | 4 | `∀ (K : ℕ), (0 : ℕ) < K → ↑K ≠ (0 : ℝ)` |
| `Nat.lt_size_self` | 200, 201 | 4 | `∀ (n : ℕ), n + 1 ≤ 2 ^ n.size` |
| `Nat.one_le_two_pow` | 29 | 4 | `∀ (a L : ℕ), L = 2 ^ a → 1 ≤ L` |
| `Nat.pow_le_pow_left` | 132, 159 | 4 | `∀ (c lam X Y : ℕ), 2 * lam ≤ X → Y = X ^ c → (2 * lam) ^ c ≤ Y` |
| `Nat.size_pos` | 32 | 4 | `∀ {m : ℕ}, 1 ≤ m → 1 ≤ m.size` |
| `lt_min` | 170, 171 | 4 | `∀ (δ : ℝ), 0 < δ → 0 < min (δ / 2) 1` |
| `one_le_pow₀` | 25 | 4 | `∀ (n : ℕ), (1 : ℤ) ≤ (2 : ℤ) ^ n` |
| `one_lt_pow₀` | 183, 263 | 4 | `∀ {c : ℕ} (lam : ℕ), (1 : ℕ) ≤ lam → (1 : ℤ) < (2 : ℤ) ^ ((2 : ℕ) * lam) ^ c` |
| `rfl` | 106, 107 | 4 | `∀ {p : ℝ} (n : ℕ), let E := ⌊p ^ 2 * ↑n⌋₊; E = ⌊p ^ 2 * ↑n⌋₊` |
| `Fintype.card_pos_iff` | 45 | 3 | `∀ {J : Type u_1} [Fintype J] (a : J), 0 < Fintype.card J` |
| `Nat.floor_le` | 71 | 3 | `∀ (c : ℕ) (E : ℝ), 1 ≤ E → ↑⌊↑c * E⌋₊ ≤ ↑c * E` |
| `Rat.cast_pos` | 62 | 3 | `∀ (q : ℚ), (0 : ℝ) < ↑q → (0 : ℚ) < q` |
| `div_le_one_of_le₀` | 66 | 3 | `∀ (a b : ℕ), (0 : ℕ) < b → a ≤ b → ↑a / ↑b ≤ (1 : ℝ)` |
| `pow_le_pow_right₀` | 60 | 3 | `∀ (A1 A2 P B : ℕ), (1 : ℝ) ≤ HAdd.hAdd (α := ℝ) ↑P ↑B → HAdd.hAdd (α := ℝ) ↑P ↑B ^ A1 ≤ HAdd.hAdd (α := ℝ) ↑P ↑B ^ max A1 A2` |
| `pow_pos` | 63 | 3 | `∀ {s : ℕ}, (0 : ℝ) < (2 : ℝ) ^ s` |
| `Fin.isLt` | 284 | 2 | `∀ {Inp : Type} {D D' : ℕ} (hD : D ≤ D') (fn : ℕ → Inp → Fin D), let cast : Fin D → Fin D' := fun a => ⟨↑a, lt_of_lt_of_le a.isLt hD⟩; ∀ (j : ℕ) (x : Inp), ↑(cast (fn j x)) < D` |
| `Finset.sum_le_card_nsmul` | 301 | 2 | `∀ {g : ℕ} {c : Fin g → Fin g → ℕ} {P : ℕ}, (∀ (a : Fin g), ∑ b ∈ Finset.univ.erase a, c a b ≤ P) → ∑ a, ∑ b ∈ Finset.univ.erase a, c a b ≤ g * P` |
| `Int.natAbs_of_nonneg` | 337 | 2 | `∀ (z w : ℤ), ¬w < 0 → ↑w.natAbs = w` |
| `Int.ofNat_natAbs_of_nonpos` | 338 | 2 | `∀ (z w : ℤ), w < 0 → ↑w.natAbs = -w` |
| `List.eq_of_mem_singleton` | 291 | 2 | `∀ {e : ℕ}, ∀ x ∈ [e], x = e` |
| `List.length_product` | 240 | 2 | `∀ {A : Type u_6} {B : Type u_7} (xs : List A) (ys : List B), (xs.product ys).length = xs.length * ys.length` |
| `Nat.cast_pred` | 312 | 2 | `∀ (n : ℕ+), ↑↑n - (1 : ℤ) = ↑(↑n - (1 : ℕ))` |
| `Nat.clog_mono_right` | 145 | 2 | `∀ {Δ : ℕ}, 2 ≤ Δ → Nat.clog 2 (2 ^ 2) ≤ Nat.clog 2 (2 * Δ)` |
| `Nat.le_pow_clog` | 140 | 2 | `∀ (n : ℕ), n ≤ 2 ^ Nat.clog 2 n` |
| `Nat.lt_sub_iff_add_lt` | 274 | 2 | `∀ {h p n j : ℕ}, p ≤ j → j + 2 ≤ p + n → p + n ≤ h → j < h - 1` |
| `Nat.mul_le_mul_right` | 158 | 2 | `∀ {K lam : ℕ}, (K - 1) * lam ≤ K * lam` |
| `Nat.pow_pos` | 164 | 2 | `∀ (K P : ℕ) (c : Fin (3 * K ^ 8) → Fin (3 * K ^ 8) → ℕ) (γ γ' : Fin K), 2 ≤ K → 0 < K ^ 6` |
| `Nat.size_le_size` | 203 | 2 | `∀ {α : Type} {N : α → ℕ} {a : α}, ∀ y ∈ List.range (N a), y.size ≤ (N a).size` |
| `Nat.sub_eq_zero_of_le` | 139 | 2 | `∀ n < 2, n - 1 = 0` |
| `Option.map_none` | 332 | 2 | `∀ {σ ρ : Type} {s₁ : σ → Option (σ × σ)} {s₂ : ρ → Option (ρ × ρ)} {f : σ → ρ} (x : σ), (∀ (x : σ), s₂ (f x) = Option.map (fun lh ↦ (f lh.1, f lh.2)) (s₁ x)) → s₁ x = none → s₂ (f x) = none` |
| `Option.map_some` | 333 | 2 | `∀ {σ ρ : Type} {s₁ : σ → Option (σ × σ)} {s₂ : ρ → Option (ρ × ρ)} {f : σ → ρ} (x : σ) (lh : σ × σ), s₁ x = some lh → (∀ (x : σ), s₂ (f x) = Option.map (fun lh ↦ (f lh.1, f lh.2)) (s₁ x)) → s₂ (f x) = some (f lh.1, f lh.2)` |
| `Real.exp_lt_one_iff` | 295 | 2 | `∀ {y : ℝ}, 0 < y → Real.exp (-y) < 1` |
| `Real.le_sqrt_of_sq_le` | 331 | 2 | `∀ {x : ℝ}, 128 ≤ x → 11 ≤ √x` |
| `Real.log_le_sub_one_of_pos` | 209 | 2 | `∀ {y : ℝ}, 0 < y → Real.log (y / 2) ≤ y / 2 - 1` |
| `Real.logb_le_logb_of_le` | 182 | 2 | `∀ {lam : ℕ}, (0 : ℝ) < (2 : ℝ) * ↑lam → (2 : ℕ) * lam ≤ (2 : ℕ) ^ lam → Real.logb (2 : ℝ) ((2 : ℝ) * ↑lam) ≤ Real.logb (2 : ℝ) ((2 : ℝ) ^ lam)` |
| `Real.mul_self_sqrt` | 189 | 2 | `√2 * √2 = 2` |
| `Real.rpow_nonneg` | 180 | 2 | `∀ (δ : ℝ) (n : ℕ), (0 : ℝ) ≤ (2 : ℝ) ^ (δ * ↑n)` |
| `div_le_iff₀'` | 125 | 2 | `∀ {c m : ℕ} {r : ℝ}, 1 / (↑c * Real.logb 2 (↑m + 2) ^ c) ≤ r → 1 ≤ c → 1 ≤ Real.logb 2 (↑m + 2) → 1 ≤ ↑c * Real.logb 2 (↑m + 2) ^ c * r` |
| `div_mul_cancel₀` | 326 | 2 | `∀ (a : ℕ) (δ : ℝ), (0 : ℝ) < ↑a + (1 : ℝ) → δ / (↑a + (1 : ℝ)) * (↑a + (1 : ℝ)) ≤ δ` |
| `div_nonneg` | 94 | 2 | `∀ {x B : ℝ}, 0 < x → 0 ≤ B → 0 ≤ B / x` |
| `iteInduction` | 250 | 2 | `∀ (P : Prop) [Decidable P] (x y : List Bool) (M : ℕ), y.length ≤ M → x.length ≤ M → (if P then x else y).length ≤ M` |
| `le_add_of_nonneg_of_le` | 194 | 2 | `∀ (n B : ℕ), (1 : ℕ) ≤ n → (1 : ℝ) ≤ ↑B + ↑n` |
| `mul_pow` | 318 | 2 | `∀ {K : ℕ}, (2 * K) ^ 3 = 8 * K ^ 3` |
| `one_div_pos` | 282 | 2 | `∀ {T : ℕ}, let θ := (1 : ℝ) / ↑T; (2 : ℕ) ≤ T → (0 : ℝ) < θ` |

## Left out

| Number | Why | Statement |
|---|---|---|
| 36 | arithmetic with fixed numbers | `(3 / 2 : ℝ) = (1 : ℝ) + (1 / 2 : ℝ)` |
| 115 | constants of one proof | `∀ (n : ℕ), 40 * (n + 1) ^ 4 ≤ n ^ 700 + 700` |
| 130 | constants of one proof | `∀ (x₀ : ℕ), 18 ≤ x₀ → 2 ^ 10 * (3 * x₀ + 6) ≤ 2 ^ x₀` |
| 149 | constants of one proof | `∀ {n : ℕ}, n * (n * (n + 1 + 1) + 1 + 1) ≤ (n + 2) ^ 3` |
| 150 | arithmetic with fixed numbers | `∀ {w n : ℕ}, (4 * w + 12) * (n + 2) ^ 3 = (4 * w + 4) * (n + 2) ^ 3 + 8 * (n + 2) ^ 3` |
| 162 | constants of one proof | `∀ (g a A Rn : ℕ), ∃ A2, ∀ (sc B lam M P B' : ℕ), 1 ≤ lam → M ≤ 2 * Rn * lam → P ≤ g ^ 3 * lam → B' ≤ (g + 2 * g ^ 2) * (B + lam) → 2 * sc + 2 * M + g * (P + B') + g * g * B' + 20 + a * (sc + B + lam) ^ a + A * (sc + (M + 1) + P + B') ^ A ≤ A2 * (sc + B + lam) ^ A2` |
| 165 | constants of one proof | `∀ (K : ℕ), 2 ≤ K → 3 * Finset.card (α := Fin (3 * K ^ 8) → Fin K) {χ \| ∃ γ, 2 * (3 * K ^ 8) < K * Finset.card (α := Fin (3 * K ^ 8)) {a \| χ a = γ}} < K ^ (3 * K ^ 8)` |
| 175 | constants of one proof | `∀ (c : ℕ), 1 ≤ (3 * 2 ^ 3 + 1) ^ c → c ≤ c * (3 * 2 ^ 3 + 1) ^ c + (3 + 1) * c` |
| 266 | arithmetic with fixed numbers | `∀ (C : ℝ) (n : ℕ), n ≠ 0 → 2 * C * (1 / ↑n) * (2 * ↑n ^ 3) = 4 * C * ↑n ^ 2` |
| 268 | arithmetic with fixed numbers | `∀ {X Lc : ℕ}, X * (8 * Lc + 9 + 1) = 8 * (X * Lc) + 10 * X` |
| 270 | arithmetic with fixed numbers | `∀ {X Lc : ℕ}, X * (X * (4 * Lc + 2) + 2) = X * X * (4 * Lc + 2) + 2 * X` |
| 286 | constants of one proof | `∀ {cE c₀ a₀ G m n Nv : ℕ}, n ≤ c₀ * (m + 1) → Nv ≤ 3 * n + a₀ * (m + 1) + G → m + 1 + (m + n + 1 + n * (4 + 2 * (m + n))) + cE * (Nv + 2) ^ cE + 1 ≤ (8 + cE) * (3 * c₀ + a₀ + G + 2) ^ (cE + 2) * (m + 2) ^ (cE + 2)` |
| 303 | constants of one proof | `∀ {δ' : ℝ} {K U g P m : ℕ}, 72 / δ' ≤ ↑K → δ' ≤ 1 → 0 < δ' → U < 6 * m → g * P ≤ 6 * (m + g) → δ' / 12 * (↑U + ↑g * ↑P / ↑K) + 2 * ↑g * ↑P / ↑K < 97 / 144 * δ' * ↑m + 25 / 144 * δ' * ↑g` |
| 317 | constants of one proof | `∀ {s : ℕ}, 8963 ^ 19 * (8 * (s + 3 + 2 ^ 15) ^ 6) ≤ 10000 ^ 19 * (s + 2 ^ 15) ^ 6` |
| 319 | constants of one proof | `∀ (s : ℕ), 4 * (s + 8) ^ 6 ≤ 2 ^ (6 * s + 20)` |
| 324 | arithmetic with fixed numbers | `∀ (n : ℕ), (n + 2) ^ 2 = n * n + 4 * n + 4` |
| 325 | constants of one proof | `∀ {δ' : ℝ} {K U g P m : ℕ}, 72 / δ' ≤ ↑K → δ' ≤ 1 → U ≤ 6 * m → 0 < δ' → g * P ≤ 6 * (m + g) → δ' / 12 * (↑U + ↑g * ↑P / ↑K) + 2 * ↑g * ↑P / ↑K ≤ 97 / 144 * δ' * ↑m + 25 / 144 * δ' * ↑g` |
| 328 | constants of one proof | `∀ {x : ℝ}, 128 ≤ x → Real.logb 2 x ≤ √x - 9 / 8` |
