# Every shape that recurs

Written by `scripts/patterns/run.py list --full`. [patterns.md](patterns.md) says what this is.

## Two moves or more (498)

| | Theorems | Files | Moves | Shape | For example |
|---|---|---|---|---|---|
| 1 | 110 | 61 | 2 | `⟨○, _, _⟩` | `Paclib.ReducibleBy.refl` |
| 2 | 62 | 51 | 2 | `fun … ↦ _ _` | `Paclib.Function.ne_of_not_exists_eq` |
| 3 | 31 | 21 | 3 | `obtain ⟨_, _⟩ := _; exact ⟨○, _, _⟩` | `Paclib.Finpartition.bind_le` |
| 4 | 30 | 23 | 3 | `⟨fun … ↦ _, fun … ↦ _⟩` | `Paclib.Pairwise.disjoint_iff_ne` |
| 5 | 46 | 34 | 2 | `obtain ⟨_, _⟩ := _; exact ⟨○, _⟩` | `Paclib.exists_isCompl_finset_sup_of_isAtom` |
| 6 | 43 | 31 | 2 | `⟨_, fun … ↦ _⟩` | `Paclib.reducibleBy_eq_true_iff` |
| 7 | 42 | 33 | 2 | `⟨fun … ↦ _, _⟩` | `Paclib.Relation.wellFounded_transGen_iff` |
| 8 | 20 | 15 | 3 | `fun … ↦ ⟨○, _, _⟩` | `Paclib.reducibleBy_eq_true_iff` |
| 9 | 38 | 26 | 2 | `⟨_, fun … ↦ _⟩` | `Paclib.ReducibleBy.refl` |
| 10 | 37 | 31 | 2 | `Iff.mpr _ (fun … ↦ _)` | `Paclib.leastCard_le_leastCard` |
| 11 | 37 | 27 | 2 | `Iff.mpr _ ⟨_, _⟩` | `Paclib.Finset.notMem_union_of_notMem_of_notMem` |
| 12 | 18 | 12 | 3 | `⟨○, _, _, _⟩` | `Paclib.StrictMono.exists_strictMono_nat_extension` |
| 13 | 17 | 11 | 3 | `⟨○, _, fun … ↦ _⟩` | `Paclib.ReducibleBy.refl` |
| 14 | 11 | 9 | 4 | `obtain ⟨_, _⟩ := _; obtain ⟨_, _⟩ := _; exact ⟨○, _, _⟩` | `Paclib.Relation.Square.comp_left` |
| 15 | 30 | 23 | 2 | `fun … ↦ ⟨○, _⟩` | `Paclib.reducibleBy_eq_true_iff` |
| 16 | 30 | 15 | 2 | `funext (fun … ↦ _)` | `Paclib.Fin.append_comp_swap_castAdd` |
| 17 | 28 | 21 | 2 | `⟨_, _, _⟩` | `Paclib.StrictMono.exists_strictMono_nat_extension` |
| 18 | 14 | 11 | 3 | `⟨○, _, rfl⟩` | `Paclib.StraightLine.straightLine_one` |
| 19 | 9 | 7 | 4 | `⟨fun … ↦ ⟨_, _⟩, fun … ↦ _⟩` | `Paclib.martingale_iff` |
| 20 | 13 | 12 | 3 | `Finset.sum_congr rfl (fun … ↦ _)` | `Paclib.Fintype.sum_sum_eq_two_nsmul_sum_sym2` |
| 21 | 13 | 10 | 3 | `⟨○, ○, _, _⟩` | `Paclib.StrictMono.exists_strictMono_nat_extension` |
| 22 | 13 | 11 | 3 | `obtain ⟨_, _⟩ := _; obtain ⟨_, _⟩ := _; exact ⟨○, _⟩` | `Paclib.Relation.Square.comp_left` |
| 23 | 24 | 20 | 2 | `fun … ↦ Iff.mpr _ _` | `Paclib.Fin.orderSucc_eq_self_of_not_lt` |
| 24 | 12 | 8 | 3 | `fun ⟨_, _⟩ ↦ ⟨○, _, _⟩` | `Paclib.Relation.comp_mono` |
| 25 | 8 | 6 | 4 | `⟨○, _, ○, _, _⟩` | `Paclib.Relation.Square.comp_left` |
| 26 | 23 | 18 | 2 | `fun … ↦ by rw […]` | `Paclib.Nat.cast_eq_zero_iff_of_subsingleton_addUnits` |
| 27 | 22 | 19 | 2 | `⟨_, fun ⟨_, _⟩ ↦ _⟩` | `Paclib.Matrix.le_rank_iff_exists_submatrix_det_ne_zero` |
| 28 | 11 | 8 | 3 | `⟨○, Iff.mpr _ _, _⟩` | `Paclib.Finpartition.bind_mono` |
| 29 | 21 | 19 | 2 | `fun … ↦ by rw […]; …` | `Paclib.Finpartition.sum_parts_sq_card_le_mul_card` |
| 30 | 21 | 12 | 2 | `fun ⟨_, _⟩ ↦ ⟨○, _⟩` | `Paclib.Relation.comp_mono` |
| 31 | 21 | 18 | 2 | `… <;> simp […]` | `Paclib.Encodable.encode_encode_map` |
| 32 | 7 | 4 | 4 | `obtain ⟨_, _⟩ := _; exact ⟨○, _, fun … ↦ _⟩` | `Paclib.StraightLine.leaf_of_gate` |
| 33 | 20 | 18 | 2 | `And.right (Iff.mp _ _)` | `Paclib.Rat.le_of_ratCast_lt_min_ratCast` |
| 34 | 20 | 15 | 2 | `⟨○, _, _⟩` | `Paclib.StrictMono.exists_strictMono_nat_extension` |
| 35 | 10 | 8 | 3 | `⟨_, ○, _, _⟩` | `Paclib.isDerivation_cons` |
| 36 | 10 | 9 | 3 | `⟨fun … ↦ _, fun ⟨_, _⟩ ↦ _⟩` | `Paclib.Multiset.rel_iff_exists` |
| 37 | 10 | 8 | 3 | `⟨fun … ↦ ⟨_, _⟩, _⟩` | `Paclib.martingale_iff` |
| 38 | 10 | 8 | 3 | `⟨○, _, ○, _⟩` | `Paclib.Relation.Square.comp_left` |
| 39 | 5 | 3 | 5 | `⟨fun … ↦ ⟨_, _⟩, fun … ↦ ⟨_, _⟩⟩` | `Paclib.martingale_iff` |
| 40 | 5 | 5 | 5 | `obtain ⟨_, _⟩ := _; obtain ⟨_, _⟩ := _; exact ⟨○, _, ○, _⟩` | `Paclib.Relation.Square.comp_left` |
| 41 | 4 | 1 | 6 | `Language.IsRegular.of_finite_range_leftQuotient (Set.Finite.subset _ (Iff.mpr Set.range_subset_iff (fun … ↦ ⟨○, _⟩)))` | `Paclib.Language.IsRegular.preimage` |
| 42 | 4 | 2 | 6 | `Or.imp _ _ (fun ⟨_, _⟩ ↦ ⟨○, ○, _, _, _⟩)` | `Paclib.StraightLine.map`, `made` |
| 43 | 4 | 4 | 6 | `obtain ⟨_, _⟩ := _; obtain ⟨_, _⟩ := _; exact ⟨○, _, ○, _, _⟩` | `Paclib.Relation.Square.comp_left` |
| 44 | 19 | 16 | 2 | `And.left (Iff.mp _ _)` | `Paclib.le_left_of_lt_min` |
| 45 | 18 | 15 | 2 | `fun … ↦ ⟨_, _⟩` | `Paclib.HasCostLE.mono` |
| 46 | 18 | 15 | 2 | `obtain ⟨_, _⟩ := _; obtain ⟨_, _⟩ := _; …` | `Paclib.Relation.Square.comp_left` |
| 47 | 9 | 8 | 3 | `fun … ↦ Exists.elim _ (fun … ↦ _)` | `Paclib.isMaxOn_univ_iff_eq` |
| 48 | 9 | 9 | 3 | `fun … ↦ _ (Iff.mpr _ _)` | `Paclib.Multipliable.tendsto_tprod_one` |
| 49 | 6 | 1 | 4 | `Language.IsRegular.of_finite_range_leftQuotient (Set.Finite.subset _ (Iff.mpr Set.range_subset_iff _))` | `Paclib.Language.IsRegular.kstar` |
| 50 | 6 | 4 | 4 | `⟨fun … ↦ _, fun … ↦ ⟨_, _⟩⟩` | `Paclib.martingale_iff` |
| 51 | 6 | 4 | 4 | `⟨○, ○, _, _, _⟩` | `Paclib.StrictMono.exists_strictMono_nat_extension` |
| 52 | 6 | 6 | 4 | `rw […]; exact Finset.sum_congr rfl (fun … ↦ _)` | `Paclib.MvPolynomial.IsHomogeneous.aeval_div` |
| 53 | 3 | 2 | 7 | `Or.imp _ id (fun ⟨_, _⟩ ↦ ⟨○, ○, _, _, _⟩)` | `Paclib.StraightLine.mono`, `ge` |
| 54 | 17 | 13 | 2 | `cases eq_or_ne; · …; · …` | `Paclib.Fin.injective_comp_succAbove_of_eq` |
| 55 | 16 | 11 | 2 | `Iff.mpr _ ⟨○, _⟩` | `Paclib.Finpartition.part_bot` |
| 56 | 16 | 12 | 2 | `⟨_, rfl⟩` | `Paclib.StraightLine.straightLine_one` |
| 57 | 16 | 13 | 2 | `⟨○, ○, _⟩` | `Paclib.StrictMono.exists_strictMono_nat_extension` |
| 58 | 16 | 14 | 2 | `ext; simp […]` | `Paclib.Fin.ofNat_add_one` |
| 59 | 8 | 6 | 3 | `Iff.mpr Finset.mem_filter ⟨_, _⟩` | `Paclib.Finset.exists_right_gap` |
| 60 | 4 | 1 | 5 | `Set.Finite.subset _ (Iff.mpr Set.range_subset_iff (fun … ↦ ⟨○, _⟩))` | `Paclib.Language.IsRegular.preimage` |
| 61 | 4 | 2 | 5 | `fun ⟨_, _⟩ ↦ ⟨○, ○, _, _, _⟩` | `Paclib.StraightLine.map`, `made` |
| 62 | 4 | 4 | 5 | `obtain ⟨_, _⟩ := _; exact ⟨○, _, ○, _, _⟩` | `Paclib.Relation.Square.comp_left` |
| 63 | 15 | 13 | 2 | `Exists.elim _ (fun … ↦ _)` | `Paclib.isMaxOn_univ_iff_eq` |
| 64 | 15 | 15 | 2 | `fun … ↦ Iff.mp _ _` | `Paclib.AdaptedIntegrable.congr` |
| 65 | 15 | 14 | 2 | `fun … ↦ by simp […]` | `Paclib.MvPolynomial.IsWeightedHomogeneous.smul_const` |
| 66 | 15 | 15 | 2 | `rw […]; simp […]` | `Paclib.MeasureTheory.integral_ite_one_zero` |
| 67 | 5 | 2 | 4 | `Set.Finite.subset _ (Iff.mpr Set.range_subset_iff (fun … ↦ _))` | `Paclib.MulAction.finite_orbit_pi` |
| 68 | 5 | 5 | 4 | `obtain ⟨_, _⟩ := _; exact ⟨○, _, ○, _⟩` | `Paclib.Relation.Square.comp_left` |
| 69 | 3 | 1 | 6 | `⟨fun … ↦ ⟨⟨_, _⟩, _⟩, fun … ↦ ⟨_, _⟩⟩` | `Paclib.martingale_iff` |
| 70 | 3 | 2 | 6 | `⟨⟨○, _, ○, _, rfl⟩, _⟩` | `Paclib.Language.leftQuotient_mul` |
| 71 | 14 | 13 | 2 | `_` | `Paclib.exists_trans_eq` |
| 72 | 14 | 11 | 2 | `⟨Iff.mpr _ _, _⟩` | `Paclib.Set.mem_Icc_update_left` |
| 73 | 14 | 12 | 2 | `⟨fun … ↦ _, _⟩` | `Paclib.StrictMono.exists_strictMono_nat_extension` |
| 74 | 14 | 11 | 2 | `⟨○, fun … ↦ _⟩` | `Paclib.exists_equiv_nat_monotone_comp` |
| 75 | 14 | 13 | 2 | `ext; simp only […]; …` | `Paclib.Fin.succAbove_natAdd_natAdd` |
| 76 | 14 | 11 | 2 | `obtain ⟨_, _⟩ := Iff.mp _ _; …` | `Paclib.Finpartition.bind_le` |
| 77 | 7 | 6 | 3 | `choose ○ _ using _; …` | `Paclib.exists_trans_eq` |
| 78 | 7 | 6 | 3 | `And.right (Iff.mp Finset.mem_filter _)` | `Paclib.Finpartition.biUnion_filter_subset_eq_of_le` |
| 79 | 7 | 4 | 3 | `Iff.mpr _ ⟨○, _, _⟩` | `Paclib.Finpartition.part_bot` |
| 80 | 7 | 3 | 3 | `Or.imp _ _ (fun ⟨_, _⟩ ↦ ⟨○, _⟩)` | `Paclib.Available.comp` |
| 81 | 7 | 2 | 3 | `Set.Finite.subset _ (Iff.mpr Set.range_subset_iff _)` | `Paclib.Language.IsRegular.kstar` |
| 82 | 7 | 5 | 3 | `fun … ⟨_, _⟩ ↦ ⟨○, _⟩` | `Paclib.Relation.comp_mono` |
| 83 | 7 | 6 | 3 | `⟨○, fun … ↦ _, _⟩` | `Paclib.Matrix.IsHermitian.exists_polynomial_cfc` |
| 84 | 7 | 4 | 3 | `⟨○, ⟨○, _⟩, _⟩` | `Paclib.Nat.exists_dvd_between_of_pos` |
| 85 | 13 | 11 | 2 | `Eq.trans _ (Eq.symm _)` | `Paclib.Multiset.Nodup.coe_injective` |
| 86 | 13 | 11 | 2 | `Iff.mp _ (fun … ↦ _)` | `Paclib.IsRoundedDiv.pos_of_ne_zero` |
| 87 | 13 | 11 | 2 | `_ (Iff.mpr _ _)` | `Paclib.MvPolynomial.IsWeightedHomogeneous.of_support_subset` |
| 88 | 13 | 12 | 2 | `obtain ⟨rfl, _⟩ := Iff.mp _ _; …` | `Paclib.Valuation.lt_of_mem_span` |
| 89 | 13 | 10 | 2 | `split_ifs <;> …` | `Paclib.abs_ite_one_zero_le` |
| 90 | 12 | 11 | 2 | `fun … ↦ Eq.trans _ _` | `Paclib.Equiv.extend_eq_symm` |
| 91 | 12 | 8 | 2 | `fun … ↦ by obtain ⟨_, _⟩ := _; …` | `Paclib.le_leastCard_iff` |
| 92 | 6 | 5 | 3 | `by_cases <;> simp […]` | `Paclib.Turing.initList_def` |
| 93 | 6 | 6 | 3 | `Iff.mp Classical.not_not (fun … ↦ _)` | `Paclib.Finset.eq_zero_of_notMem_of_mem_piAntidiag` |
| 94 | 6 | 3 | 3 | `Iff.mpr Set.range_subset_iff (fun … ↦ _)` | `Paclib.MulAction.finite_orbit_pi` |
| 95 | 6 | 3 | 3 | `Iff.mpr _ (fun … ↦ ⟨○, _⟩)` | `Paclib.Filter.tendsto_finset_sigma_univ_atTop` |
| 96 | 6 | 4 | 3 | `Iff.mpr _ ⟨_, fun … ↦ _⟩` | `Paclib.Set.mem_Icc_update_left` |
| 97 | 6 | 5 | 3 | `fun … ↦ _ (Iff.mp _ _)` | `Paclib.MvPolynomial.IsWeightedHomogeneous.of_support_subset` |
| 98 | 6 | 4 | 3 | `fun … ↦ by obtain ⟨_, _⟩ := _; exact ⟨○, _⟩` | `Paclib.Finpartition.le_iff_forall_part_subset` |
| 99 | 6 | 6 | 3 | `fun … ↦ by obtain ⟨rfl, _⟩ := Iff.mp _ _; …` | `Paclib.Sym.mem_range_map_iff` |
| 100 | 6 | 5 | 3 | `fun … ↦ by … <;> simp […]` | `Paclib.Fin.removeNth_succ_cons` |
| 101 | 6 | 6 | 3 | `⟨_, _, fun … ↦ _⟩` | `Paclib.Set.InjOn.union_of_disjoint_image` |
| 102 | 6 | 5 | 3 | `⟨fun … ↦ _, fun … ↦ _⟩` | `Paclib.Equiv.bijOn_of_coe_eq` |
| 103 | 6 | 5 | 3 | `⟨fun ⟨_, _⟩ ↦ _, fun ⟨_, _⟩ ↦ _⟩` | `Paclib.RelSeries.mem_map` |
| 104 | 6 | 2 | 3 | `⟨○, _, Eq.symm _⟩` | `Paclib.Nat.image_const_mul_Iio_add_sub_one_div` |
| 105 | 6 | 6 | 3 | `⟨○, ⟨_, _⟩, _⟩` | `Paclib.IsDerivationOf.simulate` |
| 106 | 6 | 5 | 3 | `obtain ⟨_, _⟩ := Iff.mp _ _; obtain ⟨_, _⟩ := _; …` | `Paclib.Finpartition.bind_mono` |
| 107 | 6 | 3 | 3 | `split_ifs <;> omega` | `Paclib.Fin.succAbove_natAdd_natAdd` |
| 108 | 4 | 4 | 4 | `choose ○ _ using _; exact ⟨○, _⟩` | `Paclib.exists_trans_eq` |
| 109 | 4 | 1 | 4 | `Iff.mpr Set.range_subset_iff (fun … ↦ ⟨○, _⟩)` | `Paclib.Language.IsRegular.preimage` |
| 110 | 4 | 2 | 4 | `Iff.mpr _ ⟨○, _, rfl⟩` | `Paclib.Finpartition.part_bot` |
| 111 | 4 | 2 | 4 | `Or.imp _ id (fun ⟨_, _⟩ ↦ ⟨○, _⟩)` | `Paclib.Available.reindex` |
| 112 | 4 | 4 | 4 | `fun … ↦ _ (Iff.mpr _ ⟨_, _⟩)` | `Paclib.Nat.sum_range_descFactorial_mul_choose_mul_choose`, `h_lt` |
| 113 | 4 | 4 | 4 | `fun … ↦ ⟨○, _, by simp⟩` | `Paclib.reducibleBy_eq_true_iff` |
| 114 | 4 | 4 | 4 | `fun … ⟨_, _⟩ ↦ ⟨○, _, _⟩` | `Paclib.Relation.comp_mono` |
| 115 | 4 | 3 | 4 | `funext (fun … ↦ by … <;> simp […])` | `Paclib.Fin.removeNth_succ_cons` |
| 116 | 4 | 4 | 4 | `⟨_, fun … ↦ ⟨○, _, _⟩⟩` | `Paclib.reducibleBy_eq_true_iff` |
| 117 | 4 | 4 | 4 | `⟨fun … ↦ Exists.elim _ (fun … ↦ _), _⟩` | `Paclib.isMaxOn_univ_iff_eq` |
| 118 | 4 | 4 | 4 | `⟨fun ⟨_, _⟩ ↦ ⟨○, _⟩, fun ⟨_, _⟩ ↦ _⟩` | `Paclib.RelSeries.mem_map` |
| 119 | 4 | 3 | 4 | `⟨○, ⟨○, rfl⟩, _⟩` | `Paclib.Nat.exists_dvd_between_of_pos` |
| 120 | 3 | 3 | 5 | `fun … ↦ ⟨○, _, ○, _, _⟩` | `Paclib.Finset.range_add_one_add_range_add_one` |
| 121 | 3 | 2 | 5 | `funext (fun … ↦ by by_cases <;> simp […])` | `Paclib.Turing.initList_def` |
| 122 | 3 | 3 | 5 | `⟨fun … ↦ Exists.elim _ (fun … ↦ _), fun ⟨_, _⟩ ↦ _⟩` | `Paclib.StateTransition.dom_eval_iff` |
| 123 | 3 | 1 | 5 | `⟨○, _, ○, _, Eq.symm _⟩` | `Paclib.Language.IsRegular.mul` |
| 124 | 3 | 2 | 5 | `⟨○, _, ○, _, rfl⟩` | `Paclib.Language.leftQuotient_mul` |
| 125 | 3 | 1 | 5 | `ext; rw […]; split_ifs <;> omega` | `Paclib.Fin.finRotate_rev_finRotate_rev` |
| 126 | 3 | 3 | 5 | `rw […]; exact Finset.sum_congr rfl (fun … ↦ by rw […]; …)` | `Paclib.MvPolynomial.IsHomogeneous.aeval_div` |
| 127 | 3 | 1 | 5 | `rw […]; exact ⟨by simp, funext (fun … ↦ _)⟩` | `Paclib.Fin.insertNth_cast_castAdd_append` |
| 128 | 11 | 9 | 2 | `Exists.imp _ (fun … ↦ _)` | `Paclib.HasCostLE.mono` |
| 129 | 11 | 8 | 2 | `Iff.mp Finset.mem_filter _` | `Paclib.Finpartition.card_filter_eq_card_parts` |
| 130 | 11 | 6 | 2 | `Iff.mpr Set.range_subset_iff _` | `Paclib.Fin.range_comp_succAbove_of_eq` |
| 131 | 11 | 10 | 2 | `fun … ↦ by simpa […] using _` | `Paclib.Matrix.isNilpotent_of_mulVec_mem` |
| 132 | 11 | 6 | 2 | `fun … ⟨_, _⟩ ↦ _` | `Paclib.Relation.comp_mono` |
| 133 | 11 | 9 | 2 | `⟨_, ○, _⟩` | `Paclib.isDerivation_cons` |
| 134 | 11 | 10 | 2 | `⟨○, rfl⟩` | `Paclib.Nat.exists_dvd_between_of_pos` |
| 135 | 11 | 9 | 2 | `rw […]; exact rfl` | `Paclib.Finsupp.card_toMultiset_eq_degree` |
| 136 | 10 | 10 | 2 | `Eq.trans (congrArg _) _` | `Paclib.Equiv.extend_eq_symm` |
| 137 | 10 | 9 | 2 | `fun … ↦ Eq.symm _` | `Paclib.Set.eqOn_update` |
| 138 | 10 | 9 | 2 | `fun … ↦ Exists.elim _ _` | `Paclib.isMaxOn_univ_iff_eq` |
| 139 | 10 | 9 | 2 | `fun ⟨_, _⟩ ↦ _ ▸ _` | `Paclib.Language.isRegular_iff_exists_monoidHom` |
| 140 | 10 | 10 | 2 | `rw […]; simp` | `Paclib.SimpleGraph.Subgraph.IsMatching.two_mul_ncard_edgeSet` |
| 141 | 10 | 8 | 2 | `rw […]; simp only […]; …` | `Paclib.Finset.sum_antidiagonal_choose_succ_nsmul_nsmul` |
| 142 | 10 | 9 | 2 | `simp only […]; exact ⟨_, _⟩` | `Paclib.Finsupp.toLex_mapDomain_lt_toLex_mapDomain_iff` |
| 143 | 5 | 4 | 3 | `Exists.elim _ (fun … ⟨_, _⟩ ↦ _)` | `Paclib.Matrix.rank_le_iff` |
| 144 | 5 | 5 | 3 | `Exists.imp _ (fun … ↦ ⟨_, _⟩)` | `Paclib.HasCostLE.mono` |
| 145 | 5 | 4 | 3 | `Finset.prod_congr rfl (fun … ↦ _)` | `Paclib.Fintype.card_filter_forall_eq_piFinset` |
| 146 | 5 | 5 | 3 | `Iff.mpr _ ⟨_, _, _⟩` | `Paclib.Nat.minFac_mem_primeFactors` |
| 147 | 5 | 5 | 3 | `fun … ↦ Eq.trans (congrArg _) _` | `Paclib.Equiv.extend_eq_symm` |
| 148 | 5 | 4 | 3 | `fun … ↦ Iff.mpr _ ⟨_, _⟩` | `Paclib.Matrix.PosDef.of_re_dotProduct_pos` |
| 149 | 5 | 1 | 3 | `funext (fun … ↦ Fin.addCases _ _)` | `Paclib.Fin.append_comp_swap_castAdd` |
| 150 | 5 | 5 | 3 | `lt_of_not_ge (fun … ↦ _ _)` | `Paclib.SimpleGraph.cliqueNum_lt_iff` |
| 151 | 5 | 4 | 3 | `⟨Iff.mpr _ ⟨_, _⟩, _⟩` | `Paclib.Set.mem_Icc_update_left` |
| 152 | 5 | 4 | 3 | `⟨_, fun … ↦ _ _⟩` | `Paclib.Filter.HasBasis.pi_self_of_finite` |
| 153 | 5 | 5 | 3 | `⟨_, fun ⟨_, _⟩ ↦ _ ▸ _⟩` | `Paclib.Language.isRegular_iff_exists_monoidHom` |
| 154 | 5 | 5 | 3 | `⟨fun ⟨_, _⟩ ↦ ⟨○, _⟩, _⟩` | `Paclib.RelSeries.mem_map` |
| 155 | 5 | 4 | 3 | `⟨○, _ ▸ _, _⟩` | `Paclib.Language.leftQuotient_kstar`, `h_exists_append_nil` |
| 156 | 5 | 5 | 3 | `⟨○, _, by simp⟩` | `Paclib.reducibleBy_eq_true_iff` |
| 157 | 5 | 4 | 3 | `⟨⟨○, _, _⟩, _⟩` | `Paclib.Language.leftQuotient_mul` |
| 158 | 5 | 5 | 3 | `obtain ⟨_, _⟩ := _; obtain ⟨_, _⟩ := Iff.mp _ _; …` | `Paclib.SimpleGraph.Preconnected.exists_adj_of_nonempty_of_ne_univ` |
| 159 | 5 | 3 | 3 | `rw […]; split_ifs <;> …` | `Paclib.Function.update_id_apply_eq_iff` |
| 160 | 5 | 4 | 3 | `simp only […]; exact ⟨_, fun … ↦ _⟩` | `Paclib.Finset.range_add_one_add_range_add_one` |
| 161 | 9 | 6 | 2 | `cases <;> …` | `Paclib.Option.unattach_mk_map` |
| 162 | 9 | 7 | 2 | `_ (Iff.mp _ _)` | `Paclib.MvPolynomial.IsWeightedHomogeneous.of_support_subset` |
| 163 | 9 | 8 | 2 | `fun … ↦ by obtain ⟨rfl, _⟩ := _; …` | `Paclib.MvPolynomial.IsWeightedHomogeneous.rename` |
| 164 | 9 | 8 | 2 | `fun … ↦ by simpa using _` | `Paclib.hammingNorm_le_card` |
| 165 | 9 | 7 | 2 | `fun … ↦ by … <;> …` | `Paclib.Primrec.of_natCast_of_negSucc` |
| 166 | 9 | 8 | 2 | `fun … ↦ rfl` | `Paclib.Equiv.trans_piCongrLeft_piCongrLeft` |
| 167 | 9 | 8 | 2 | `⟨fun ⟨_, _⟩ ↦ _, _⟩` | `Paclib.RelSeries.mem_map` |
| 168 | 9 | 6 | 2 | `⟨⟨○, _⟩, _⟩` | `Paclib.Nat.exists_dvd_between_of_pos` |
| 169 | 9 | 6 | 2 | `rw […]; exact ⟨_, _⟩` | `Paclib.Module.Basis.exists_subset_range_subset` |
| 170 | 9 | 6 | 2 | `simp only […]; omega` | `Paclib.Finset.even_card_symmDiff_iff` |
| 171 | 9 | 8 | 2 | `subst _; …` | `Paclib.List.take_append_append_of_length_eq` |
| 172 | 3 | 3 | 4 | `choose ○ _ using (fun … ↦ _); …` | `Paclib.Filter.exists_tendsto_atTop_eventually` |
| 173 | 3 | 3 | 4 | `Eq.trans (Eq.symm _) (Eq.trans (congrArg _) _)` | `Paclib.Nat.finsuppProd_prime_pow_injective` |
| 174 | 3 | 3 | 4 | `Exists.elim _ (fun … ⟨_, _⟩ ↦ ⟨○, _⟩)` | `Paclib.Matrix.rank_le_iff` |
| 175 | 3 | 3 | 4 | `Finset.sum_congr rfl (fun … ↦ by rw […])` | `Paclib.Nat.factorization_prod_pow_apply` |
| 176 | 3 | 3 | 4 | `Finset.sum_congr rfl (fun … ↦ by rw […]; …)` | `Paclib.MvPolynomial.IsHomogeneous.aeval_div` |
| 177 | 3 | 2 | 4 | `Iff.mpr _ ⟨○, Iff.mpr _ _, _⟩` | `Paclib.Finpartition.biUnion_filter_subset_eq_of_le`, `h_mem_biUnion_of_subset` |
| 178 | 3 | 2 | 4 | `Or.imp _ _ (fun ⟨_, _⟩ ↦ ⟨○, _, _⟩)` | `Paclib.Available.comp` |
| 179 | 3 | 3 | 4 | `fun … ↦ Exists.elim _ (fun … ↦ ⟨○, _⟩)` | `Paclib.Matrix.range_mulVecLin_le_range_mulVecLin_iff` |
| 180 | 3 | 3 | 4 | `fun … ↦ Iff.mpr _ (And.right (Iff.mp _ _))` | `Paclib.Finset.le_coe_orderEmbOfFin` |
| 181 | 3 | 2 | 4 | `fun … ↦ by by_cases <;> simp […]` | `Paclib.Turing.initList_def` |
| 182 | 3 | 2 | 4 | `fun … ↦ by obtain ⟨_, _⟩ := _; exact ⟨○, _, _⟩` | `Paclib.Finpartition.le_iff_forall_part_subset` |
| 183 | 3 | 3 | 4 | `fun … ↦ ⟨○, ⟨_, _⟩, _⟩` | `Paclib.Filter.HasBasis.pi_self_of_finite` |
| 184 | 3 | 2 | 4 | `fun … ↦ ⟨○, ⟨○, _⟩, _⟩` | `Paclib.Language.IsRegular.preimage` |
| 185 | 3 | 2 | 4 | `fun ⟨_, _⟩ ↦ ⟨○, _, ○, _⟩` | `Paclib.Nat.forall_not_dvd_choose_iff`, `h_mp` |
| 186 | 3 | 1 | 4 | `⟨_, ○, _, Eq.symm _⟩` | `Paclib.Language.IsRegular.mul` |
| 187 | 3 | 2 | 4 | `⟨_, ○, _, rfl⟩` | `Paclib.Language.leftQuotient_mul` |
| 188 | 3 | 1 | 4 | `⟨by simp, funext (fun … ↦ _)⟩` | `Paclib.Fin.insertNth_cast_castAdd_append` |
| 189 | 3 | 3 | 4 | `⟨fun … ↦ _, fun ⟨_, _⟩ ↦ _ ▸ _⟩` | `Paclib.Set.setOf_apply_eq_biUnion_iInter` |
| 190 | 3 | 3 | 4 | `⟨fun ⟨_, _⟩ ↦ _, fun ⟨_, _⟩ ↦ ⟨○, _⟩⟩` | `Paclib.RelSeries.mem_map` |
| 191 | 3 | 3 | 4 | `⟨fun ⟨_, _⟩ ↦ ⟨○, _, _⟩, _⟩` | `Paclib.RelSeries.mem_map` |
| 192 | 3 | 2 | 4 | `⟨○, Iff.mpr _ ⟨_, _⟩, _⟩` | `Paclib.Finpartition.biUnion_filter_subset_eq_of_le`, `h_mem_biUnion_of_subset` |
| 193 | 3 | 3 | 4 | `⟨○, _, _, fun … ↦ _⟩` | `Paclib.Finset.exists_right_gap` |
| 194 | 3 | 2 | 4 | `⟨○, _, by simp, _⟩` | `Paclib.IsDerivation.simulate`, `h_exists_nil` |
| 195 | 3 | 2 | 4 | `⟨○, ⟨○, _, _⟩, _⟩` | `Paclib.Language.leftQuotient_mul` |
| 196 | 3 | 3 | 4 | `obtain ⟨_, _⟩ := Iff.mp _ _; obtain ⟨_, _⟩ := Iff.mp _ _; …` | `Paclib.Nat.period_on_Icc_min_max`, `h_add_of_le_and_add_le` |
| 197 | 3 | 3 | 4 | `obtain ⟨_, _⟩ := _; exact ⟨○, _, _, _⟩` | `Paclib.Nat.exists_prime_ge_not_dvd` |
| 198 | 3 | 1 | 4 | `rw […]; split_ifs <;> omega` | `Paclib.Fin.finRotate_rev_finRotate_rev` |
| 199 | 3 | 3 | 4 | `simp only […]; exact ⟨fun … ↦ _, fun … ↦ _⟩` | `Paclib.Nat.bitIndices_eq_filter_range` |
| 200 | 8 | 8 | 2 | `(Eq.symm _) ▸ _` | `Paclib.Fin.finRotate_ne` |
| 201 | 8 | 8 | 2 | `Eq.trans _ (Eq.trans _ _)` | `Paclib.List.length_flatten_ofFn` |
| 202 | 8 | 2 | 2 | `Language.ext (fun … ↦ _)` | `Paclib.Language.sub_one_mul_self` |
| 203 | 8 | 7 | 2 | `Set.Finite.subset _ (fun … ↦ _)` | `Paclib.Set.Infinite.exists_infinite_inter_preimage` |
| 204 | 8 | 8 | 2 | `fun … ↦ _ _ _` | `Paclib.StateTransition.dom_eval_iff` |
| 205 | 8 | 6 | 2 | `fun … ↦ _ ▸ _` | `Paclib.isMaxOn_univ_iff_eq` |
| 206 | 8 | 8 | 2 | `fun … ↦ ⟨_, _⟩` | `Paclib.Language.sub_one_mul_self` |
| 207 | 8 | 5 | 2 | `⟨by simp, _⟩` | `Paclib.Fin.insertNth_cast_castAdd_append` |
| 208 | 8 | 6 | 2 | `ext; simp` | `Paclib.Finset.toLeft_filter` |
| 209 | 8 | 7 | 2 | `obtain ⟨rfl, _⟩ := _; exact ⟨○, _⟩` | `Paclib.Directed.exists_eq_iInf` |
| 210 | 4 | 4 | 3 | `Eq.trans (Eq.symm _) (Eq.trans _ _)` | `Paclib.Nat.finsuppProd_prime_pow_injective` |
| 211 | 4 | 4 | 3 | `Exists.elim _ (fun … ↦ ⟨○, _⟩)` | `Paclib.Matrix.range_mulVecLin_le_range_mulVecLin_iff` |
| 212 | 4 | 4 | 3 | `Iff.mpr _ (fun … ↦ _ _)` | `Paclib.QuadraticMap.Anisotropic.radical_eq_bot` |
| 213 | 4 | 3 | 3 | `Iff.mpr _ ⟨○, _, _⟩` | `Paclib.Finpartition.part_bind` |
| 214 | 4 | 3 | 3 | `Or.inr ⟨○, _, _⟩` | `Paclib.StraightLine.straightLine_one` |
| 215 | 4 | 4 | 3 | `_ (Iff.mpr _ ⟨_, _⟩)` | `Paclib.Nat.sum_range_descFactorial_mul_choose_mul_choose`, `h_lt` |
| 216 | 4 | 3 | 3 | `fun … ↦ Exists.imp _ (fun … ↦ _)` | `Paclib.Relation.Square.symm` |
| 217 | 4 | 4 | 3 | `fun … ↦ Iff.mp _ (fun … ↦ _)` | `Paclib.Finpartition.eq_bot_iff_forall_card_eq_one` |
| 218 | 4 | 2 | 3 | `fun … ↦ Or.elim _ id _` | `Paclib.IsChain.exists_isGreatest` |
| 219 | 4 | 4 | 3 | `fun … ↦ _ (_ ▸ _)` | `Paclib.Language.kstar_sub_one` |
| 220 | 4 | 3 | 3 | `fun … ↦ by obtain ⟨_, _⟩ := Iff.mp _ _; …` | `Paclib.Filter.map_atTop_eq_of_le_add_one` |
| 221 | 4 | 4 | 3 | `fun … ↦ ⟨_, fun … ↦ _⟩` | `Paclib.ReducibleBy.not` |
| 222 | 4 | 1 | 3 | `⟨fun … ↦ _, fun … ↦ _⟩` | `Paclib.CeilDiv.isRoundedDiv_ceilDiv` |
| 223 | 4 | 4 | 3 | `⟨○, _, _ ▸ _⟩` | `Paclib.Finpartition.le_iff_forall_part_subset` |
| 224 | 4 | 4 | 3 | `⟨○, _, ○, _⟩` | `Paclib.FiniteField.exists_finrank_eq` |
| 225 | 4 | 4 | 3 | `⟨○, ○, _, _⟩` | `Paclib.FiniteField.exists_finrank_eq` |
| 226 | 4 | 3 | 3 | `⟨⟨○, rfl⟩, _⟩` | `Paclib.Nat.exists_dvd_between_of_pos` |
| 227 | 4 | 4 | 3 | `ext; simp only […]; exact ⟨_, _⟩` | `Paclib.Finset.range_add_one_add_range_add_one` |
| 228 | 4 | 4 | 3 | `obtain ⟨_, _⟩ := _; exact ⟨○, _, _⟩` | `Paclib.Function.Embedding.exists_equiv_sum_fin` |
| 229 | 4 | 3 | 3 | `obtain ⟨rfl, _⟩ := _; exact ⟨○, _, _⟩` | `Paclib.IsCompactElement.map_orderIso` |
| 230 | 4 | 4 | 3 | `rw […]; congr 1; ext; …` | `Paclib.List.Nodup.sum_map` |
| 231 | 4 | 4 | 3 | `simp only […]; exact ⟨fun … ↦ _, _⟩` | `Paclib.Set.setOf_apply_eq_biUnion_iInter` |
| 232 | 4 | 4 | 3 | `split_ifs <;> simp […]` | `Paclib.Function.update_id_apply_eq_iff` |
| 233 | 7 | 6 | 2 | `cases Nat.eq_zero_or_pos; · …; · …` | `Paclib.Set.ncard_preimage_div_const` |
| 234 | 7 | 6 | 2 | `cases le_total; · …; · …` | `Paclib.apply_min_apply_max` |
| 235 | 7 | 6 | 2 | `Iff.mpr Nat.cast_pos _` | `Paclib.Nat.natCast_factorial_pos` |
| 236 | 7 | 2 | 2 | `Iff.mpr Nat.size_le _` | `Paclib.Nat.size_le_self` |
| 237 | 7 | 1 | 2 | `Language.IsRegular.of_finite_range_leftQuotient (Set.Finite.subset _ _)` | `Paclib.Language.IsRegular.kstar` |
| 238 | 7 | 5 | 2 | `fun … ↦ Or.elim _ _ _` | `Paclib.Relation.Square.sup_left` |
| 239 | 7 | 7 | 2 | `fun … ↦ by by_cases; · …; · …` | `Paclib.Finsupp.coe_mapDomain_eq_extend` |
| 240 | 7 | 6 | 2 | `fun … ↦ le_trans _ _` | `Paclib.ExpandsOn.of_le` |
| 241 | 7 | 3 | 2 | `⟨_, Eq.symm _⟩` | `Paclib.Nat.image_const_mul_Iio_add_sub_one_div` |
| 242 | 7 | 7 | 2 | `⟨_, _ ▸ _⟩` | `Paclib.Finpartition.le_iff_forall_part_subset` |
| 243 | 7 | 6 | 2 | `⟨⟨_, _⟩, _⟩` | `Paclib.IsDerivationOf.simulate` |
| 244 | 7 | 6 | 2 | `rw […]; exact_mod_cast _` | `Paclib.Nat.cast_div_le_one_sub_one_div` |
| 245 | 7 | 4 | 2 | `… <;> omega` | `Paclib.Fin.succAbove_natAdd_natAdd` |
| 246 | 6 | 5 | 2 | `cases le_or_gt; · …; · …` | `Paclib.Nat.cast_choose_mul_sub` |
| 247 | 6 | 6 | 2 | `Eq.trans (Eq.symm _) _` | `Paclib.Bool.not_of_eq_true_iff_of_eq_false` |
| 248 | 6 | 5 | 2 | `Filter.Eventually.mono _ (fun … ↦ _)` | `Paclib.Nat.eventually_mul_pow_le_pow` |
| 249 | 6 | 6 | 2 | `Iff.mp not_lt _` | `Paclib.Fin.orderSucc_eq_self_of_not_lt`, `h_val_le` |
| 250 | 6 | 6 | 2 | `Iff.mpr _ (Iff.mpr _ _)` | `Paclib.Nat.natCast_sub_natCast_nonneg` |
| 251 | 6 | 5 | 2 | `Or.elim _ _ (fun … ↦ _)` | `Paclib.Finset.isFixedPt_iterate_of_card_le_card_add` |
| 252 | 6 | 6 | 2 | `_ (_ ▸ _)` | `Paclib.Language.kstar_sub_one` |
| 253 | 6 | 6 | 2 | `_ (fun … ↦ _)` | `Paclib.OrderHom.nextFixed_induction` |
| 254 | 6 | 6 | 2 | `fun … ↦ by simp only […]; …` | `Paclib.Language.sub_one_kstar` |
| 255 | 6 | 6 | 2 | `le_of_eq_of_le (Eq.symm _) _` | `Paclib.Nat.mul_add_two_mul_le` |
| 256 | 6 | 6 | 2 | `le_of_le_of_eq _ (Eq.symm _)` | `Paclib.Nat.pow_le_two_pow_mul` |
| 257 | 6 | 5 | 2 | `lt_of_not_ge (fun … ↦ _)` | `Paclib.SimpleGraph.cliqueNum_lt_iff` |
| 258 | 6 | 5 | 2 | `⟨_ ▸ _, _⟩` | `Paclib.Language.leftQuotient_kstar`, `h_exists_append_nil` |
| 259 | 6 | 6 | 2 | `⟨_, Iff.mp _ _⟩` | `Paclib.Finset.exists_eq_zero_of_sum_lt_card` |
| 260 | 6 | 5 | 2 | `⟨_, by simp⟩` | `Paclib.reducibleBy_eq_true_iff` |
| 261 | 6 | 5 | 2 | `⟨○, Eq.symm _⟩` | `Paclib.Function.ne_of_not_exists_eq` |
| 262 | 6 | 6 | 2 | `rw […]; exact le_trans _ _` | `Paclib.Fin.exists_Icc_subset_Icc_castSucc_succ` |
| 263 | 6 | 6 | 2 | `rw […]; omega` | `Paclib.Nat.pow_mul_mod_pow_add_sub_one`, `h_add_one_le` |
| 264 | 6 | 4 | 2 | `rw […]; ring` | `Paclib.Nat.ascFactorial_add_mul_multichoose` |
| 265 | 6 | 6 | 2 | `… <;> simp` | `Paclib.Option.unattach_bind` |
| 266 | 3 | 3 | 3 | `cases <;> exact rfl` | `Paclib.Option.unattach_mk_map` |
| 267 | 3 | 3 | 3 | `cases <;> simp` | `Paclib.Option.unattach_bind` |
| 268 | 3 | 3 | 3 | `And.left (Iff.mp Finset.mem_filter _)` | `Paclib.Finpartition.card_filter_eq_card_parts` |
| 269 | 3 | 2 | 3 | `And.left (Iff.mp List.append_eq_nil_iff _)` | `Paclib.Language.leftQuotient_kstar`, `h_exists_nil` |
| 270 | 3 | 3 | 3 | `Eq.symm (Finset.sum_subset _ (fun … ↦ _))` | `Paclib.Nat.sub_one_mul_sum_div_pow_succ_eq_sub_sum_digits`, `h_sum` |
| 271 | 3 | 3 | 3 | `Fin.addCases (fun … ↦ _) (fun … ↦ _)` | `Paclib.Fin.comp_append` |
| 272 | 3 | 3 | 3 | `Iff.mp _ (fun … ↦ _ _)` | `Paclib.Finset.eq_zero_of_notMem_of_mem_piAntidiag` |
| 273 | 3 | 3 | 3 | `Iff.mp not_lt (fun … ↦ _)` | `Paclib.Nat.card_filter_not_dvd_choose_add_mul`, `h_le` |
| 274 | 3 | 3 | 3 | `Iff.mpr Filter.tendsto_atTop (fun … ↦ _)` | `Paclib.tendsto_of_le_pow` |
| 275 | 3 | 1 | 3 | `Iff.mpr List.forall_mem_cons ⟨_, _⟩` | `Paclib.IsDerivation.simulate`, `h_mem_of_subset_of_mem_of_mem` |
| 276 | 3 | 3 | 3 | `Iff.mpr Nat.cast_pos Nat.factorial_pos` | `Paclib.Nat.natCast_factorial_pos` |
| 277 | 3 | 1 | 3 | `Iff.mpr Nat.size_le (lt_of_lt_of_eq _ _)` | `Paclib.Nat.size_pow_le_mul_size` |
| 278 | 3 | 3 | 3 | `Iff.mpr _ (And.right (Iff.mp _ _))` | `Paclib.Finset.le_coe_orderEmbOfFin` |
| 279 | 3 | 3 | 3 | `Iff.mpr _ ⟨⟨○⟩, _⟩` | `Paclib.Nat.card_subtype_equiv_apply_eq`, `h_card_pos` |
| 280 | 3 | 3 | 3 | `Or.elim _ (fun … ↦ _) (fun … ↦ _)` | `Paclib.Nat.mul_log_sub_le_log_factorial`, `h_pow_pos` |
| 281 | 3 | 2 | 3 | `Or.elim _ id (fun … ↦ _)` | `Paclib.Finset.isFixedPt_iterate_of_card_le_card_add` |
| 282 | 3 | 3 | 3 | `Or.elim eq_or_ne (fun … ↦ _) _` | `Paclib.Fintype.sum_sum_eq_two_nsmul_sum_sym2`, `h_sum_pair` |
| 283 | 3 | 1 | 3 | `Real.natCast_le_logb one_lt_two (by exact_mod_cast _)` | `Paclib.Real.natCast_le_logb_two_natCast_mul_natCast` |
| 284 | 3 | 2 | 3 | `_ (And.left (Iff.mp _ _))` | `Paclib.QuadraticMap.Anisotropic.radical_eq_bot` |
| 285 | 3 | 3 | 3 | `_ (And.left (Iff.mp _ _)) _` | `Paclib.StateTransition.dom_eval_iff` |
| 286 | 3 | 3 | 3 | `_ (fun … ↦ _ _) _` | `Paclib.WellFounded.exists_forall_of_forall_exists` |
| 287 | 3 | 2 | 3 | `div_le_iff₀' (Iff.mpr Nat.cast_pos _)` | `Paclib.Real.logb_two_rpow_div_le`, `h3` |
| 288 | 3 | 2 | 3 | `fun … ↦ Eq.trans _ (_ _)` | `Paclib.card_filter_hammingNorm_eq_univ` |
| 289 | 3 | 3 | 3 | `fun … ↦ Iff.mpr _ (fun … ↦ _)` | `Paclib.SimpleGraph.colorable_iff_exists_induce_eq_bot` |
| 290 | 3 | 3 | 3 | `fun … ↦ by obtain ⟨_, _⟩ := _; obtain ⟨_, _⟩ := _; …` | `Paclib.IsCompact.convexHull` |
| 291 | 3 | 3 | 3 | `fun … ↦ by_contradiction (fun … ↦ _)` | `Paclib.MvPolynomial.eq_C_of_pderiv_eq_zero` |
| 292 | 3 | 3 | 3 | `fun … ↦ funext (fun … ↦ _)` | `Paclib.Equiv.trans_piCongrLeft_piCongrLeft` |
| 293 | 3 | 1 | 3 | `fun … ↦ iff_of_eq (congrArg _)` | `Paclib.Language.IsRegular.preimage`, `h_leftQuotient` |
| 294 | 3 | 3 | 3 | `fun … ↦ ne_of_lt _ (Eq.symm _)` | `Paclib.Fin.ne_of_le_of_lt` |
| 295 | 3 | 3 | 3 | `fun … ↦ ⟨fun … ↦ _, _⟩` | `Paclib.exists_forall_hasCostLE_iff_le` |
| 296 | 3 | 2 | 3 | `fun … ↦ ⟨○, Eq.symm _⟩` | `Paclib.Language.IsRegular.of_monoidHom` |
| 297 | 3 | 1 | 3 | `fun … ↦ ⟨⟨_, _⟩, _⟩` | `Paclib.martingale_iff` |
| 298 | 3 | 3 | 3 | `let := _; ⟨○, _, _⟩` | `Paclib.IsDerivationOf.simulate` |
| 299 | 3 | 3 | 3 | `⟨_, (Eq.symm _) ▸ _⟩` | `Paclib.exists_isDerivation_iff`, `h_mp` |
| 300 | 3 | 2 | 3 | `⟨_, by simp, _⟩` | `Paclib.IsDerivation.simulate`, `h_exists_nil` |
| 301 | 3 | 3 | 3 | `⟨_, fun … ↦ by rw […]⟩` | `Paclib.Nat.cast_eq_zero_iff_of_subsingleton_addUnits` |
| 302 | 3 | 3 | 3 | `⟨fun … ↦ _ _, _⟩` | `Paclib.StrictMono.exists_strictMono_nat_extension` |
| 303 | 3 | 2 | 3 | `⟨○, Matrix.ext (fun … ↦ _)⟩` | `Paclib.Matrix.exists_map_eq_of_mulVec_comp` |
| 304 | 3 | 1 | 3 | `⟨○, Or.inl _, _⟩` | `Paclib.StraightLine.straightLine_zero` |
| 305 | 3 | 3 | 3 | `⟨○, _, Iff.mpr _ _⟩` | `Paclib.Finset.flatten_map_sort_filter_eq_sort` |
| 306 | 3 | 3 | 3 | `⟨○, _, by omega⟩` | `Paclib.Finset.range_add_one_add_range_add_one` |
| 307 | 3 | 3 | 3 | `⟨○, _, by simp […]⟩` | `Paclib.Nat.exists_dvd_and_eq_mul_pow_of_dvd_factorization`, `h_zero` |
| 308 | 3 | 3 | 3 | `⟨○, ○, ○, _⟩` | `Paclib.FiniteField.exists_finrank_eq` |
| 309 | 3 | 3 | 3 | `induction <;> simp […]` | `Paclib.Encodable.encode_encode_map` |
| 310 | 3 | 3 | 3 | `obtain ⟨_, _⟩ := Iff.mp _ _; exact ⟨○, _⟩` | `Paclib.Finpartition.bind_le` |
| 311 | 3 | 3 | 3 | `obtain ⟨_, _⟩ := _; exact Iff.mpr _ ⟨○, _⟩` | `Paclib.MvPolynomial.pderiv_ne_zero_of_mem_support` |
| 312 | 3 | 3 | 3 | `obtain ⟨_, _⟩ := _; exact ⟨○, ○, _⟩` | `Paclib.Function.Embedding.exists_equiv_sum_fin` |
| 313 | 3 | 3 | 3 | `obtain ⟨rfl, _⟩ := Iff.mp List.mem_map _; …` | `Paclib.Nat.Prime.not_dvd_prod_factorial_map_digits` |
| 314 | 3 | 2 | 3 | `simp only […]; split_ifs <;> …` | `Paclib.Fin.succAbove_natAdd_natAdd` |
| 315 | 3 | 3 | 3 | `subst _; rw […]; …` | `Paclib.Nat.cast_choose_mul_factorial_mul_factorial` |
| 316 | 5 | 4 | 2 | `(… <;> …) <;> …` | `Paclib.Option.unattach_inj` |
| 317 | 5 | 4 | 2 | `cases _ <;> …` | `Paclib.Real.abs_sign_le_one` |
| 318 | 5 | 4 | 2 | `cases lt_trichotomy; · …; · …; · …` | `Paclib.Antitone.eq_of_mem_Ioo_of_mem_Icc` |
| 319 | 5 | 4 | 2 | `Eq.trans _ (congrArg _)` | `Paclib.Matrix.IsHermitian.cfc_mul_self` |
| 320 | 5 | 5 | 2 | `Finset.sum_le_sum (fun … ↦ _)` | `Paclib.Finset.sum_mul_le_sum_mul_mul` |
| 321 | 5 | 3 | 2 | `Iff.mp Nat.lt_one_iff _` | `Paclib.Nat.sum_digits_add_mul`, `h_of_eq_one` |
| 322 | 5 | 5 | 2 | `Iff.mp _ (Iff.mp _ _)` | `Paclib.leastCard_eq_zero_iff` |
| 323 | 5 | 4 | 2 | `Iff.mpr Nat.cast_ne_zero _` | `Paclib.Nat.natCast_factorial_ne_zero` |
| 324 | 5 | 5 | 2 | `Or.elim _ (fun … ↦ _) _` | `Paclib.Fintype.sum_sum_eq_two_nsmul_sum_sym2`, `h_sum_pair` |
| 325 | 5 | 3 | 2 | `Or.elim _ id _` | `Paclib.IsChain.exists_isGreatest` |
| 326 | 5 | 4 | 2 | `Or.inr ⟨○, _⟩` | `Paclib.StraightLine.straightLine_one` |
| 327 | 5 | 4 | 2 | `_ (by simp […])` | `Paclib.Nat.finite_of_natCast_card_ne_zero` |
| 328 | 5 | 5 | 2 | `_ Subtype.property` | `Paclib.Nat.card_pi_eq_prod_of_card_eq_one`, `h_subsingleton_and_nonempty` |
| 329 | 5 | 4 | 2 | `_ ⟨○, _⟩` | `Paclib.Function.ne_of_not_exists_eq` |
| 330 | 5 | 5 | 2 | `by_contradiction (fun … ↦ _)` | `Paclib.MvPolynomial.eq_C_of_pderiv_eq_zero` |
| 331 | 5 | 1 | 2 | `fun … ↦ Fin.addCases _ _` | `Paclib.Fin.append_comp_swap_castAdd` |
| 332 | 5 | 5 | 2 | `fun … ↦ not_lt_of_ge _ _` | `Paclib.IsLeast.nat_find` |
| 333 | 5 | 4 | 2 | `le_of_le_of_eq _ (by rw […])` | `Paclib.Nat.mul_pow_le_pow_add` |
| 334 | 5 | 5 | 2 | `le_trans _ (le_trans _ _)` | `Paclib.le_of_max_max_le` |
| 335 | 5 | 5 | 2 | `⟨_, Iff.mpr _ _⟩` | `Paclib.Set.mem_Icc_update_right` |
| 336 | 5 | 5 | 2 | `⟨_, by simp […]⟩` | `Paclib.Nat.exists_dvd_and_eq_mul_pow_of_dvd_factorization`, `h_zero` |
| 337 | 5 | 5 | 2 | `⟨fun ⟨rfl, _⟩ ↦ _, _⟩` | `Paclib.Fin.exists_succ_succ_eq` |
| 338 | 5 | 3 | 2 | `ext; rw […]; …` | `Paclib.Fin.finRotate_rev_finRotate_rev` |
| 339 | 5 | 5 | 2 | `rw […]; congr 1; …` | `Paclib.List.Nodup.sum_map` |
| 340 | 5 | 5 | 2 | `rw […]; exact Eq.symm _` | `Paclib.Submodule.finrank_span_singleton_mul` |
| 341 | 5 | 5 | 2 | `rw […]; exact ⟨_, _⟩` | `Paclib.leastCard_eq_zero_iff` |
| 342 | 4 | 4 | 2 | `congr 1; ext; …` | `Paclib.List.Nodup.sum_map` |
| 343 | 4 | 4 | 2 | `Finset.ext (fun … ↦ _)` | `Paclib.Finset.toEmbedding_swap_map_eq_iff` |
| 344 | 4 | 2 | 2 | `Function.update_of_ne (ne_of_gt _)` | `Paclib.StrictMonoOn.update`, `h_update_lt_update_of_eq` |
| 345 | 4 | 4 | 2 | `Iff.mp Finsupp.notMem_support_iff _` | `Paclib.Nat.exists_dvd_and_eq_mul_pow_of_dvd_factorization`, `h_pow_mod_of_notMem_primeFactors` |
| 346 | 4 | 4 | 2 | `Iff.mp _ (Iff.mpr _ _)` | `Paclib.Matrix.exists_smul_star_dotProduct_self_eq_one` |
| 347 | 4 | 3 | 2 | `Iff.mpr Finset.inter_eq_left _` | `Paclib.Finset.card_symmDiff_add_two_mul_card_inter`, `hcard` |
| 348 | 4 | 4 | 2 | `Iff.mpr Finsupp.mem_support_iff _` | `Paclib.Finsupp.prod_choose_eq_zero` |
| 349 | 4 | 4 | 2 | `Iff.mpr _ (Iff.mp _ _)` | `Paclib.Polynomial.natDegree_lt` |
| 350 | 4 | 3 | 2 | `Iff.mpr _ (lt_of_lt_of_le _ _)` | `Paclib.Nat.size_le_mul_size` |
| 351 | 4 | 4 | 2 | `Iff.mpr sub_nonneg _` | `Paclib.Nat.natCast_sub_natCast_nonneg` |
| 352 | 4 | 3 | 2 | `Matrix.ext (fun … ↦ _)` | `Paclib.Matrix.exists_map_eq_of_mulVec_comp` |
| 353 | 4 | 3 | 2 | `Set.ext (fun … ↦ _)` | `Paclib.Setoid.setOf_rel_eq_setOf_rel_iff` |
| 354 | 4 | 4 | 2 | `_ (by simpa using _)` | `Paclib.PowerSeries.coeff_subst_eq_sum_range`, `h_support` |
| 355 | 4 | 4 | 2 | `_ (fun … ↦ _) _` | `Paclib.WellFounded.exists_forall_of_forall_exists` |
| 356 | 4 | 4 | 2 | `_ _ (Iff.mpr _ _)` | `Paclib.Multiset.eq_of_countP_le_eq_countP_le`, `h_countP_lt_eq_countP_lt` |
| 357 | 4 | 4 | 2 | `_ _ (_ _)` | `Paclib.Derivable.exists_isDerivation_and_subset`, `h_cons` |
| 358 | 4 | 4 | 2 | `_ ▸ (Eq.symm _)` | `Paclib.Real.rpow_mul_rpow` |
| 359 | 4 | 4 | 2 | `_ ▸ (_ _)` | `Paclib.OrderHom.nextFixed_induction` |
| 360 | 4 | 4 | 2 | `congrArg (Eq.symm _)` | `Paclib.Equiv.extend_eq_symm` |
| 361 | 4 | 4 | 2 | `forall_congr' (fun … ↦ _)` | `Paclib.Nat.mul_dvd_iff_forall_not_pow_dvd` |
| 362 | 4 | 4 | 2 | `fun rfl ↦ _ _` | `Paclib.Finsupp.mapDomain_subtypeDomain`, `h_single_apply_of_not` |
| 363 | 4 | 4 | 2 | `fun … ↦ Iff.trans _ _` | `Paclib.Finset.toEmbedding_swap_map_eq_iff` |
| 364 | 4 | 4 | 2 | `fun … ↦ _ _ _ _` | `Paclib.Matrix.card_le_rank`, `h_ker_mulVecLin_submatrix` |
| 365 | 4 | 4 | 2 | `fun … ↦ absurd _ _` | `Paclib.StrictMono.nth_mem_range_eq` |
| 366 | 4 | 3 | 2 | `fun … ↦ by positivity` | `Paclib.Real.sum_Ioc_zero_one_div_sq_natCast_le` |
| 367 | 4 | 4 | 2 | `fun … ↦ by simp` | `Paclib.Fin.comp_append` |
| 368 | 4 | 4 | 2 | `fun … ↦ ne_of_lt _ _` | `Paclib.Fin.ne_of_le_of_lt` |
| 369 | 4 | 4 | 2 | `fun … ↦ not_le_of_gt _ _` | `Paclib.exists_equiv_nat_monotone_comp`, `hr_le` |
| 370 | 4 | 4 | 2 | `fun ⟨rfl, _⟩ … ↦ _` | `Paclib.Matrix.exists_eq_mul_iff_forall_col_mem` |
| 371 | 4 | 4 | 2 | `fun ⟨rfl, _⟩ ↦ ⟨○, _⟩` | `Paclib.Language.leftQuotient_mul` |
| 372 | 4 | 3 | 2 | `le_antisymm _ (Iff.mpr _ _)` | `Paclib.Fin.range_comp_succAbove_of_eq` |
| 373 | 4 | 4 | 2 | `le_of_le_of_eq (Nat.pow_le_pow_left _) _` | `Paclib.Nat.pow_le_two_pow_mul` |
| 374 | 4 | 4 | 2 | `le_trans (Nat.pow_le_pow_left _) _` | `Paclib.Nat.add_two_pow_le`, `h_of_eq_zero` |
| 375 | 4 | 4 | 2 | `le_trans _ (le_of_eq _)` | `Paclib.Finsupp.card_le_prod_of_forall_le` |
| 376 | 4 | 3 | 2 | `le_trans _ Nat.le_add_right` | `Paclib.Nat.log_mul_add`, `h_le` |
| 377 | 4 | 4 | 2 | `let := _; ⟨○, _⟩` | `Paclib.IsDerivationOf.simulate` |
| 378 | 4 | 1 | 2 | `⟨Iff.mpr _, _⟩` | `Paclib.Finpartition.le_iff_forall_part_subset` |
| 379 | 4 | 2 | 2 | `⟨Or.inl _, _⟩` | `Paclib.StraightLine.straightLine_zero` |
| 380 | 4 | 3 | 2 | `⟨_, by omega⟩` | `Paclib.Nat.minFac_mem_primeFactors` |
| 381 | 4 | 1 | 2 | `⟨_, fun … ↦ _⟩` | `Paclib.AdaptedIntegrable.neg` |
| 382 | 4 | 4 | 2 | `⟨le_rfl, _⟩` | `Paclib.WithTop.exists_le_and_le` |
| 383 | 4 | 4 | 2 | `⟨○, Eq.trans _ _⟩` | `Paclib.FiniteField.exists_finrank_eq` |
| 384 | 4 | 4 | 2 | `⟨○, Iff.mpr _ _⟩` | `Paclib.Matrix.isNilpotent_of_mulVec_mem` |
| 385 | 4 | 4 | 2 | `⟨○, by simp […]⟩` | `Paclib.Set.Finite.exists_range_eq` |
| 386 | 4 | 3 | 2 | `⟨○, by simp⟩` | `Paclib.SimpleGraph.colorable_add_one_of_degree_le`, `h_exists_empty` |
| 387 | 4 | 4 | 2 | `obtain ⟨_, _⟩ := _; exact Iff.mpr _ _` | `Paclib.MvPolynomial.pderiv_ne_zero_of_mem_support` |
| 388 | 4 | 3 | 2 | `obtain ⟨_, _⟩ := _; exact _ ▸ _` | `Paclib.Finsupp.nonneg_of_antitone` |
| 389 | 4 | 4 | 2 | `obtain ⟨rfl, _⟩ := _; obtain ⟨rfl, _⟩ := _; …` | `Paclib.Fin.val_orderSucc_of_lt` |
| 390 | 4 | 4 | 2 | `rw […]; exact Iff.mpr _ _` | `Paclib.one_div_mul_le` |
| 391 | 4 | 4 | 2 | `rw […]; exact congrArg _` | `Paclib.MvPolynomial.IsHomogeneous.aeval_div` |
| 392 | 4 | 3 | 2 | `rw […]; exact fun ⟨rfl, _⟩ ↦ _` | `Paclib.Matrix.IsHermitian.cfc_congr` |
| 393 | 4 | 4 | 2 | `rw […]; simp only […]` | `Paclib.Fintype.prod_fin_snoc` |
| 394 | 4 | 3 | 2 | `… <;> simp_all […]` | `Paclib.Int.ediv_natCast_eq_ite` |
| 395 | 3 | 3 | 2 | `by_contra!; exact _ _` | `Paclib.Set.Infinite.exists_infinite_inter_preimage` |
| 396 | 3 | 3 | 2 | `by_contra; exact _ _` | `Paclib.Filter.Tendsto.extend_cofinite`, `h_exists` |
| 397 | 3 | 3 | 2 | `cases (lt_or_gt_of_ne _); · …; · …` | `Paclib.MonotoneOn.notMem_Ioc_add_one` |
| 398 | 3 | 2 | 2 | `cases Nat.lt_or_ge; · …; · …` | `Paclib.Nat.clog_le` |
| 399 | 3 | 2 | 2 | `cases lt_or_ge; · …; · …` | `Paclib.Nat.Prime.sq_dvd_factorial_iff` |
| 400 | 3 | 2 | 2 | `cases lt_trichotomy; · …; · …; …` | `Paclib.Nat.prod_map_digits_add_mul` |
| 401 | 3 | 3 | 2 | `(Iff.mp _ _) ▸ _` | `Paclib.Finset.sort_pair` |
| 402 | 3 | 2 | 2 | `Eq.symm (Eq.trans _ _)` | `Paclib.Matrix.IsHermitian.cfc_mul_self` |
| 403 | 3 | 2 | 2 | `Eq.trans _ (_ _)` | `Paclib.card_filter_hammingNorm_eq_univ` |
| 404 | 3 | 3 | 2 | `Eq.trans _ (by rw […])` | `Paclib.List.foldl_headD_or`, `h_cons` |
| 405 | 3 | 3 | 2 | `Finset.card_le_card (fun … ↦ _)` | `Paclib.hammingNorm_le_card` |
| 406 | 3 | 3 | 2 | `Finset.sum_eq_zero (fun … ↦ _)` | `Paclib.Matrix.mul_apply_eq_zero` |
| 407 | 3 | 2 | 2 | `Finset.sum_nonneg (fun … ↦ _)` | `Paclib.Finset.sum_sq_nonneg` |
| 408 | 3 | 3 | 2 | `Finset.sum_subset _ (fun … ↦ _)` | `Paclib.Nat.sub_one_mul_sum_div_pow_succ_eq_sub_sum_digits`, `h_sum` |
| 409 | 3 | 3 | 2 | `Finset.sup_le (fun … ↦ _)` | `Paclib.MvPolynomial.totalDegree_le_sum_univ_degreeOf` |
| 410 | 3 | 3 | 2 | `Finsupp.ext (fun … ↦ _)` | `Paclib.dualTensorHom_injective` |
| 411 | 3 | 3 | 2 | `Function.Injective.extend_apply Function.Embedding.injective` | `Paclib.Matrix.exists_isometry_extension`, `h_transpose_of` |
| 412 | 3 | 1 | 2 | `Function.update_of_ne (ne_of_lt _)` | `Paclib.Fin.contractNth_castSucc_eq_update_removeNth_succ`, `h_of_lt` |
| 413 | 3 | 3 | 2 | `Iff.mp Finset.mem_image _` | `Paclib.Nat.period_on_Icc_min_max`, `h_add_of_le_and_add_le` |
| 414 | 3 | 3 | 2 | `Iff.mp Finset.mem_range _` | `Paclib.Real.sq_pi_div_six_sub_one_div_natCast_le`, `h1` |
| 415 | 3 | 2 | 2 | `Iff.mp List.append_eq_nil_iff _` | `Paclib.Language.leftQuotient_kstar`, `h_exists_nil` |
| 416 | 3 | 3 | 2 | `Iff.mp List.mem_map _` | `Paclib.Nat.Prime.not_dvd_prod_factorial_map_digits` |
| 417 | 3 | 2 | 2 | `Iff.mp MvPolynomial.mem_support_iff _` | `Paclib.MvPolynomial.IsWeightedHomogeneous.of_support_subset` |
| 418 | 3 | 3 | 2 | `Iff.mp _ (by rwa […])` | `Paclib.Equiv.forall_apply_mem_iff_iff_mapsTo` |
| 419 | 3 | 3 | 2 | `Iff.mp _ (le_trans _ _)` | `Paclib.Subfield.countable_closure` |
| 420 | 3 | 3 | 2 | `Iff.mp _ (lt_of_lt_of_eq _ _)` | `Paclib.Nat.forall_not_dvd_choose_add_mul_iff`, `h_mod_le_of_eq` |
| 421 | 3 | 3 | 2 | `Iff.mp _ ⟨○, _⟩` | `Paclib.IsCompact.convexHull` |
| 422 | 3 | 3 | 2 | `Iff.mp not_le _` | `Paclib.IsRoundedDiv.pos_of_ne_zero` |
| 423 | 3 | 3 | 2 | `Iff.mpr Finset.mem_range _` | `Paclib.Nat.sum_range_descFactorial_mul_choose_mul_choose`, `h_subset` |
| 424 | 3 | 2 | 2 | `Iff.mpr _ (Nat.pos_of_ne_zero _)` | `Paclib.Nat.two_pow_size_sub_one_le` |
| 425 | 3 | 3 | 2 | `Iff.mpr _ (Or.inl _)` | `Paclib.Multiset.eq_of_countP_le_eq_countP_le`, `h_countP_lt_eq_countP_lt` |
| 426 | 3 | 3 | 2 | `Iff.mpr _ (Or.inr _)` | `Paclib.Multiset.eq_of_countP_le_eq_countP_le`, `h_countP_lt_eq_countP_lt` |
| 427 | 3 | 2 | 2 | `Iff.mpr codisjoint_iff _` | `Paclib.iSupIndep.isCompl_biSup_ne` |
| 428 | 3 | 2 | 2 | `Iff.trans _ (Iff.symm _)` | `Paclib.primrecPred_iff` |
| 429 | 3 | 1 | 2 | `Matrix.PosSemidef.of_dotProduct_mulVec_nonneg _ (fun … ↦ _)` | `Paclib.Matrix.PosSemidef.of_re_dotProduct_nonneg` |
| 430 | 3 | 1 | 2 | `Nat.ModEq.trans Choose.choose_modEq_choose_mod_mul_choose_div_nat _` | `Paclib.Choose.choose_sub_one_sub_one_modEq_one` |
| 431 | 3 | 2 | 2 | `Nat.minFac_prime (ne_of_gt _)` | `Paclib.Nat.minFac_mem_primeFactors` |
| 432 | 3 | 3 | 2 | `Nat.pow_le_pow_left (le_of_lt _)` | `Paclib.Nat.pow_le_two_pow_mul` |
| 433 | 3 | 3 | 2 | `Nat.pow_le_pow_right _ (by omega)` | `Paclib.Nat.pow_add_pow_lt_pow`, `h_pow_le` |
| 434 | 3 | 3 | 2 | `Nat.pow_le_pow_right zero_lt_two _` | `Paclib.Nat.testBit_eq_false` |
| 435 | 3 | 2 | 2 | `Or.elim _ _ (fun ⟨_, _⟩ ↦ _)` | `Paclib.Nat.card_subtype_even_card` |
| 436 | 3 | 1 | 2 | `Primrec.comp Primrec.int_toNat _` | `Paclib.Primrec.int_nonneg` |
| 437 | 3 | 1 | 2 | `Primrec.comp _ Primrec.fst` | `Paclib.Primrec.int_add` |
| 438 | 3 | 1 | 2 | `Primrec.comp _ Primrec.snd` | `Paclib.Primrec.int_add` |
| 439 | 3 | 1 | 2 | `Primrec.of_eq _ (fun … ↦ _)` | `Paclib.Primrec.of_eq_sub` |
| 440 | 3 | 1 | 2 | `Primrec.of_eq_sub _ _ (Primrec₂.comp _ _ _)` | `Paclib.Primrec.int_neg` |
| 441 | 3 | 1 | 2 | `Primrec₂.comp Primrec.nat_mul _ _` | `Paclib.Primrec.int_neg` |
| 442 | 3 | 3 | 2 | `Real.log_pos one_lt_two` | `Paclib.Real.log_two_pos` |
| 443 | 3 | 1 | 2 | `Real.logb_nonneg one_lt_two _` | `Paclib.Real.logb_two_natCast_add_two_pow_le` |
| 444 | 3 | 3 | 2 | `_ (by rw […]; …)` | `Paclib.exists_equiv_nat_monotone_comp`, `hkmn` |
| 445 | 3 | 3 | 2 | `_ (fun … ↦ _) _ _` | `Paclib.Relation.forall_reflTransGen_iff`, `h_mp` |
| 446 | 3 | 3 | 2 | `_ _ (Iff.mp _ _)` | `Paclib.Nat.sub_one_mul_sum_div_pow_succ_eq_sub_sum_digits`, `h_div_eq_zero` |
| 447 | 3 | 3 | 2 | `_ _ _ (Eq.symm _)` | `Paclib.Set.injOn_update_of_injOn_diff`, `h_of_eq_left` |
| 448 | 3 | 3 | 2 | `_ _ _ (fun … ↦ _)` | `Paclib.Finsupp.eq_of_antitone_of_ncard_eq`, `h_ind` |
| 449 | 3 | 3 | 2 | `_ rfl` | `Paclib.Language.eq_kstar_iff` |
| 450 | 3 | 3 | 2 | `_ ▸ (le_trans _ _)` | `Paclib.Polynomial.Chebyshev.natDegree_T_natCast_le` |
| 451 | 3 | 2 | 2 | `_ ⟨_, _⟩` | `Paclib.isMinOn_setOf_mem_and_le_iff` |
| 452 | 3 | 3 | 2 | `exists_congr (fun … ↦ _)` | `Paclib.oneOneReducible_iff` |
| 453 | 3 | 2 | 2 | `fun … ↦ Iff.mpr _` | `Paclib.Finpartition.card_filter_eq_card_parts` |
| 454 | 3 | 3 | 2 | `fun … ↦ Or.inl _` | `Paclib.StraightLine.straightLine_one` |
| 455 | 3 | 3 | 2 | `fun … ↦ Or.inr _` | `Paclib.StraightLine.leaf_of_gate` |
| 456 | 3 | 3 | 2 | `fun … ↦ Subtype.property` | `Paclib.MultilinearMap.map_mem_of_mem_span`, `h_of_sum_univ_smul_eq` |
| 457 | 3 | 2 | 2 | `fun … ↦ apply_ite` | `Paclib.Fin.succAbove_natAdd_castAdd`, `h_val_succAbove` |
| 458 | 3 | 3 | 2 | `fun … ↦ by simp only […]` | `Paclib.IntermediateField.adjoin_simple_inv` |
| 459 | 3 | 3 | 2 | `fun … ↦ le_of_le_of_eq _ _` | `Paclib.Finset.sum_mul_le_sum_mul_mul` |
| 460 | 3 | 3 | 2 | `fun … ↦ lt_irrefl _` | `Paclib.Fin.exists_Icc_subset_Icc_castSucc_succ`, `hjlast` |
| 461 | 3 | 3 | 2 | `fun ⟨_, _⟩ … ↦ _` | `Paclib.Nat.Prime.forall_prime_ne_not_dvd_iff_exists_pow_eq` |
| 462 | 3 | 1 | 2 | `iff_of_eq (congrArg _)` | `Paclib.Language.IsRegular.preimage`, `h_leftQuotient` |
| 463 | 3 | 2 | 2 | `le_trans _ (Nat.le_mul_of_pos_left _)` | `Paclib.Nat.pow_le_mul` |
| 464 | 3 | 3 | 2 | `le_trans _ (le_of_eq_of_le _ _)` | `Paclib.Real.logb_two_rpow_div_le` |
| 465 | 3 | 3 | 2 | `lt_of_lt_of_eq _ (Eq.symm _)` | `Paclib.Nat.size_mul_le` |
| 466 | 3 | 3 | 2 | `lt_trans _ Nat.lt_succ_self` | `Paclib.Nat.cast_choose_mul_sub`, `h_of_lt` |
| 467 | 3 | 3 | 2 | `mt (Iff.mp _) _` | `Paclib.Fin.sub_one_ne_left` |
| 468 | 3 | 3 | 2 | `mul_le_mul_of_nonneg_left _ Nat.cast_nonneg` | `Paclib.Nat.mul_floor_le_floor_natCast_mul` |
| 469 | 3 | 3 | 2 | `ne_of_lt _ (Eq.symm _)` | `Paclib.Fin.ne_of_le_of_lt` |
| 470 | 3 | 3 | 2 | `sum_mem (fun … ↦ _)` | `Paclib.Matrix.mul_apply_mem` |
| 471 | 3 | 2 | 2 | `⟨Or.inr _, _⟩` | `Paclib.StraightLine.straightLine_one` |
| 472 | 3 | 2 | 2 | `⟨Relation.ReflTransGen.refl, _⟩` | `Paclib.StateTransition.eval_get_eval` |
| 473 | 3 | 3 | 2 | `⟨_ _, _⟩` | `Paclib.Filter.tendsto_finset_sigma_univ_atTop` |
| 474 | 3 | 3 | 2 | `⟨_, by rw […]⟩` | `Paclib.Finset.filter_subset_powersetCard_card_add` |
| 475 | 3 | 3 | 2 | `⟨_, le_trans _ _⟩` | `Paclib.Fin.exists_Icc_subset_Icc_castSucc_succ` |
| 476 | 3 | 3 | 2 | `⟨by omega, _⟩` | `Paclib.Nat.nthRoot_bounds` |
| 477 | 3 | 3 | 2 | `⟨le_of_lt _, _⟩` | `Paclib.Fin.exists_succ_lt_and_lt_castSucc` |
| 478 | 3 | 3 | 2 | `⟨le_trans _ _, _⟩` | `Paclib.HasCostLE.mono` |
| 479 | 3 | 3 | 2 | `⟨○, by rw […]⟩` | `Paclib.Multiset.exists_map_univ_eq` |
| 480 | 3 | 1 | 2 | `⟨⟨_, _⟩, _⟩` | `Paclib.martingale_iff` |
| 481 | 3 | 3 | 2 | `⟨⟨○⟩, _⟩` | `Paclib.Nat.card_subtype_equiv_apply_eq`, `h_card_pos` |
| 482 | 3 | 3 | 2 | `exact_mod_cast (Eq.symm _)` | `Paclib.Nat.sum_antidiagonal_choose_add_mul_choose_add` |
| 483 | 3 | 3 | 2 | `ext; by_cases; · …; · …` | `Paclib.Finsupp.eq_zero_of_sum_eq_zero_of_nonneg` |
| 484 | 3 | 3 | 2 | `field_simp; ring` | `Paclib.Real.sigmoid_sub_log` |
| 485 | 3 | 1 | 2 | `obtain ⟨_, _⟩ := Finpartition.nonempty_of_mem_parts _; …` | `Paclib.Finpartition.le_iff_forall_part_subset` |
| 486 | 3 | 2 | 2 | `obtain ⟨_, _⟩ := _; exact _ _` | `Paclib.SimpleGraph.IsAcyclic.mem_edges_of_adj` |
| 487 | 3 | 3 | 2 | `push_cast; ring` | `Paclib.Real.logb_two_natCast_add_two_pow_le` |
| 488 | 3 | 3 | 2 | `rw […]; by_cases; · …; · …` | `Paclib.Nat.card_sigma_eq_finsum_card` |
| 489 | 3 | 3 | 2 | `rw […]; exact Nat.mul_le_mul_right _` | `Paclib.Finpartition.sum_parts_sq_card_le_mul_card` |
| 490 | 3 | 3 | 2 | `rw […]; exact _ _` | `Paclib.Fin.range_comp_succAbove_of_eq`, `h_mem_of_eq` |
| 491 | 3 | 3 | 2 | `rw […]; exact fun … ↦ _` | `Paclib.Set.IsPWO.of_finite_inter_Iic` |
| 492 | 3 | 3 | 2 | `rw […]; rw […]` | `Paclib.Fin.partialProd_last` |
| 493 | 3 | 3 | 2 | `rw […]; simpa using _` | `Paclib.Cardinal.mk_le_aleph_one_mul_of_mk_preimage_le` |
| 494 | 3 | 3 | 2 | `simp only […]; exact rfl` | `Paclib.Matrix.map_intCast_eq_map_intCast_iff` |
| 495 | 3 | 3 | 2 | `simp only […]; rw […]` | `Paclib.Matrix.IsHermitian.cfc_mul_mul_conjTranspose` |
| 496 | 3 | 2 | 2 | `simp; omega` | `Paclib.Fin.update_append_natAdd`, `h_update_append_natAdd_castAdd` |
| 497 | 3 | 3 | 2 | `simpa […] using (congrArg _)` | `Paclib.exists_mul_eq_one`, `h_toMatrix'_mul_transpose` |
| 498 | 3 | 3 | 2 | `simpa only […] using (Eq.symm _)` | `Paclib.Finset.noncommProd_subset` |

## One move (479)

| | Theorems | Files | Moves | Shape | For example |
|---|---|---|---|---|---|
| 1 | 434 | 203 | 1 | `fun … ↦ _` | `Paclib.ReducibleBy.refl` |
| 2 | 212 | 125 | 1 | `Iff.mpr _ _` | `Paclib.sub_div_pos` |
| 3 | 209 | 120 | 1 | `rw […]; …` | `Paclib.SimpleGraph.Subgraph.IsMatching.two_mul_ncard_edgeSet` |
| 4 | 207 | 113 | 1 | `rw […]` | `Paclib.pow_add_one_mul` |
| 5 | 180 | 96 | 1 | `⟨_, _⟩` | `Paclib.Set.mem_Ico_of_mem_Icc_of_lt` |
| 6 | 172 | 92 | 1 | `⟨○, _⟩` | `Paclib.IsDerivationOf.derivable` |
| 7 | 169 | 110 | 1 | `simp […]` | `Paclib.MeasureTheory.integral_congr` |
| 8 | 165 | 109 | 1 | `Iff.mp _ _` | `Paclib.le_left_of_lt_min` |
| 9 | 119 | 83 | 1 | `simp` | `Paclib.List.sum_map_one` |
| 10 | 114 | 79 | 1 | `_ _` | `Paclib.IsRoundedDiv.zero_right` |
| 11 | 110 | 73 | 1 | `Eq.symm _` | `Paclib.Function.ne_of_not_exists_eq` |
| 12 | 90 | 64 | 1 | `rfl` | `Paclib.Polynomial.degreeLTEquiv_apply` |
| 13 | 90 | 56 | 1 | `obtain ⟨_, _⟩ := _; …` | `Paclib.SimpleGraph.Reachable.apply_eq` |
| 14 | 85 | 56 | 1 | `⟨_, _⟩` | `Paclib.Nat.totient_le_two_iff` |
| 15 | 77 | 47 | 1 | `omega` | `Paclib.Finset.card_le_two_mul_card_filter` |
| 16 | 75 | 51 | 1 | `le_trans _ _` | `Paclib.nonneg_of_one_div_le` |
| 17 | 71 | 52 | 1 | `_ ▸ _` | `Paclib.HasSum.of_eq` |
| 18 | 66 | 49 | 1 | `simpa using _` | `Paclib.Finsupp.degree_sub_single_one_add_one` |
| 19 | 61 | 44 | 1 | `cases _; · …; · …` | `Paclib.Nat.sum_Icc_choose_eq_two_pow_sub_two` |
| 20 | 57 | 46 | 1 | `Eq.trans _ _` | `Paclib.IsLeast.nth_zero` |
| 21 | 57 | 43 | 1 | `ext; …` | `Paclib.Finset.toLeft_filter` |
| 22 | 56 | 47 | 1 | `simpa […] using _` | `Paclib.transcendental_iff_linearIndependent_pow` |
| 23 | 55 | 45 | 1 | `simp only […]; …` | `Paclib.Measurable.round` |
| 24 | 54 | 46 | 1 | `congrArg _` | `Paclib.OrderHom.coe_nextFixed_bot` |
| 25 | 51 | 33 | 1 | `fun ⟨_, _⟩ ↦ _` | `Paclib.Relation.comp_mono` |
| 26 | 45 | 33 | 1 | `… <;> …` | `Paclib.Option.unattach_mk_map` |
| 27 | 41 | 30 | 1 | `by_cases; · …; · …` | `Paclib.Multiset.sum_erase_le` |
| 28 | 38 | 33 | 1 | `obtain ⟨rfl, _⟩ := _; …` | `Paclib.List.IsPrefix.getD_congr` |
| 29 | 38 | 31 | 1 | `simpa only […] using _` | `Paclib.Relation.Square.reflTransGen_of_reflTransGen` |
| 30 | 35 | 20 | 1 | `funext _` | `Paclib.Fin.append_comp_swap_castAdd` |
| 31 | 34 | 29 | 1 | `le_of_lt _` | `Paclib.le_left_of_lt_min` |
| 32 | 32 | 28 | 1 | `_ _ _` | `Paclib.Polynomial.signVariations_add_one_le_card_support` |
| 33 | 32 | 24 | 1 | `ne_of_gt _` | `Paclib.Matrix.PosDef.isUnit_det` |
| 34 | 29 | 20 | 1 | `le_of_le_of_eq _ _` | `Paclib.Nat.mul_le_mul_comm` |
| 35 | 29 | 22 | 1 | `mul_comm` | `Paclib.MvPolynomial.optionEquivLeft_pderiv_none`, `h_mul_X` |
| 36 | 27 | 25 | 1 | `_` | `Paclib.List.take_append_append_of_length_eq` |
| 37 | 25 | 15 | 1 | `exact_mod_cast _` | `Paclib.Nat.natCast_le_natCast_mul_natCast` |
| 38 | 24 | 21 | 1 | `le_antisymm _ _` | `Paclib.Filter.cofinite_eq_atTop` |
| 39 | 24 | 23 | 1 | `simp only […]` | `Paclib.Matrix.BlockTriangular.det_congr` |
| 40 | 23 | 17 | 1 | `eq_or_ne` | `Paclib.Fin.injective_comp_succAbove_of_eq` |
| 41 | 22 | 16 | 1 | `Finset.mem_filter` | `Paclib.Finset.card_filter_card_inter_eq_powersetCard`, `h_mem_filter` |
| 42 | 22 | 21 | 1 | `_ _ _ _` | `Paclib.Finset.exists_sum_pow_ne_zero`, `h_term` |
| 43 | 22 | 18 | 1 | `fun ⟨rfl, _⟩ ↦ _` | `Paclib.Fin.exists_succ_succ_eq` |
| 44 | 21 | 19 | 1 | `And.right _` | `Paclib.Rat.le_of_ratCast_lt_min_ratCast` |
| 45 | 21 | 16 | 1 | `lt_of_lt_of_le _ _` | `Paclib.pow_pos_of_pos_of_le` |
| 46 | 21 | 19 | 1 | `rwa […] at _` | `Paclib.Set.eq_of_coe_projIcc_eq` |
| 47 | 19 | 15 | 1 | `Or.inl _` | `Paclib.StraightLine.straightLine_zero` |
| 48 | 19 | 16 | 1 | `le_of_eq_of_le _ _` | `Paclib.Int.natAbs_le_of_abs_le_natCast` |
| 49 | 19 | 19 | 1 | `induction \| succ => … \| zero => …` | `Paclib.Fin.foldl_comp_apply_of_succ_eq` |
| 50 | 19 | 15 | 1 | `ring` | `Paclib.sq_div_two_mul_div_four` |
| 51 | 18 | 17 | 1 | `Subtype.property` | `Paclib.Equiv.bijOn_of_coe_eq` |
| 52 | 17 | 15 | 1 | `Exists.elim _ _` | `Paclib.isMaxOn_univ_iff_eq` |
| 53 | 17 | 15 | 1 | `rwa […]` | `Paclib.Matrix.isUnit_of_map` |
| 54 | 16 | 11 | 1 | `Fin.isLt` | `Paclib.Fin.finRotate_castSucc` |
| 55 | 16 | 12 | 1 | `Or.elim _ _ _` | `Paclib.Relation.Square.sup_left` |
| 56 | 16 | 14 | 1 | `lt_trans _ _` | `Paclib.Real.one_div_two_lt_log_two` |
| 57 | 15 | 7 | 1 | `Iff.mpr _` | `Paclib.Finpartition.part_mono`, `h_of_notMem` |
| 58 | 15 | 13 | 1 | `Or.inr _` | `Paclib.StraightLine.straightLine_one` |
| 59 | 15 | 8 | 1 | `Set.Finite.subset _ _` | `Paclib.Language.IsRegular.kstar` |
| 60 | 15 | 14 | 1 | `le_of_eq _` | `Paclib.Finsupp.card_le_prod_of_forall_le` |
| 61 | 15 | 9 | 1 | `induction \| cons => … \| nil => …` | `Paclib.List.sum_map_single_one_apply` |
| 62 | 14 | 13 | 1 | `Ne.symm _` | `Paclib.Fin.update_insertNth_castSucc_succ`, `h_succ` |
| 63 | 14 | 14 | 1 | `le_rfl` | `Paclib.IsRoundedDiv.zero_right` |
| 64 | 14 | 9 | 1 | `positivity` | `Paclib.Real.sqrt_two_mul_pi_pos` |
| 65 | 13 | 9 | 1 | `Nat.mod_eq_of_lt _` | `Paclib.Fin.val_one_of_two_le` |
| 66 | 13 | 8 | 1 | `Set.range_subset_iff` | `Paclib.Fin.range_comp_succAbove_of_eq` |
| 67 | 13 | 10 | 1 | `absurd _ _` | `Paclib.StrictMono.notMem_range` |
| 68 | 13 | 12 | 1 | `mul_assoc` | `Paclib.pow_add_one_mul` |
| 69 | 13 | 10 | 1 | `split_ifs` | `Paclib.abs_ite_one_zero_le` |
| 70 | 12 | 9 | 1 | `Exists.imp _ _` | `Paclib.HasCostLE.mono` |
| 71 | 12 | 12 | 1 | `Finset.mem_univ` | `Paclib.Tuple.comp_sort_eq_orderEmbOfFin` |
| 72 | 12 | 9 | 1 | `Iff.trans _ _` | `Paclib.Filter.frequently_mem_cocountable` |
| 73 | 12 | 4 | 1 | `one_lt_two` | `Paclib.Real.log_two_pos` |
| 74 | 12 | 9 | 1 | `⟨○⟩` | `Paclib.Fintype.card_pos_of_elem` |
| 75 | 11 | 9 | 1 | `Nat.eq_zero_or_pos` | `Paclib.Set.ncard_preimage_div_const` |
| 76 | 11 | 8 | 1 | `Nat.pow_le_pow_left _` | `Paclib.Nat.pow_le_pow_mul` |
| 77 | 11 | 11 | 1 | `add_comm` | `Paclib.Finsupp.toMultiset_add_single_one` |
| 78 | 11 | 9 | 1 | `pow_mul` | `Paclib.mul_mul_pow_pow` |
| 79 | 10 | 9 | 1 | `by_contra!; …` | `Paclib.Valuation.exists_le_of_mem_span` |
| 80 | 10 | 10 | 1 | `by_contra; …` | `Paclib.Function.Injective.of_triangular` |
| 81 | 10 | 9 | 1 | `Finset.mem_range` | `Paclib.Nat.card_filter_not_dvd_choose_add_mul`, `h_mem_product` |
| 82 | 10 | 10 | 1 | `Iff.mp _` | `Paclib.Fin.sub_one_ne_left` |
| 83 | 10 | 9 | 1 | `Nat.pos_of_ne_zero _` | `Paclib.Nat.pos_and_pos_of_lt_div` |
| 84 | 10 | 10 | 1 | `eq_comm` | `Paclib.Set.graphOn_const` |
| 85 | 10 | 8 | 1 | `fun rfl ↦ _` | `Paclib.Nat.two_le_of_cast_inv_lt_one` |
| 86 | 10 | 5 | 1 | `id` | `Paclib.Available.reindex` |
| 87 | 9 | 6 | 1 | `cases` | `Paclib.Option.unattach_mk_map` |
| 88 | 9 | 1 | 1 | `Finpartition.part_eq_of_mem _ _` | `Paclib.Finpartition.part_bot` |
| 89 | 9 | 9 | 1 | `Function.comp_def` | `Paclib.Filter.tendsto_comp_natFloor_iff`, `h_tendsto_atTop` |
| 90 | 9 | 4 | 1 | `Function.update_of_ne _` | `Paclib.Set.injOn_update_of_injOn_diff`, `h'` |
| 91 | 9 | 3 | 1 | `Nat.Prime.pos _` | `Paclib.Nat.Prime.sq_dvd_factorial_iff`, `h_of_lt` |
| 92 | 9 | 6 | 1 | `Nat.mod_lt _` | `Paclib.Nat.pow_mul_mod_pow_add_sub_one` |
| 93 | 9 | 8 | 1 | `Nat.zero_le` | `Paclib.StrictMono.sub_zero` |
| 94 | 9 | 9 | 1 | `add_zero` | `Paclib.Fin.prod_univ_three_rotate` |
| 95 | 9 | 7 | 1 | `apply_ite` | `Paclib.card_filter_hammingNorm_eq_univ`, `card_fiber` |
| 96 | 9 | 7 | 1 | `congrFun _` | `Paclib.StrictAnti.perm_eq` |
| 97 | 9 | 8 | 1 | `have := _; _` | `Paclib.Equivalence.join_reflTransGen_le` |
| 98 | 9 | 9 | 1 | `lt_of_le_of_lt _ _` | `Paclib.Nat.cast_div_le_one_sub_one_div` |
| 99 | 9 | 9 | 1 | `mul_one` | `Paclib.Real.logb_self_pow` |
| 100 | 9 | 8 | 1 | `not_lt` | `Paclib.Nat.card_filter_not_dvd_choose_add_mul`, `h_mem_add_mul` |
| 101 | 9 | 8 | 1 | `not_lt_of_ge _ _` | `Paclib.IsLeast.nat_find` |
| 102 | 9 | 8 | 1 | `linarith […]` | `Paclib.Real.pow_le_exp_natCast_mul` |
| 103 | 8 | 8 | 1 | `cases _; · …; …` | `Paclib.Nat.pow_factorization_sub_factorization_add_one_dvd` |
| 104 | 8 | 6 | 1 | `conv_lhs => rw […]; …` | `Paclib.List.Vector.toList_eq_cons_iff` |
| 105 | 8 | 8 | 1 | `Finset.card_le_card _` | `Paclib.Finsupp.card_le_prod_of_forall_le` |
| 106 | 8 | 8 | 1 | `Finset.mem_image` | `Paclib.Finset.image_map_disjSum` |
| 107 | 8 | 7 | 1 | `Finset.mul_sum` | `Paclib.Finset.sum_filter_piAntidiag_prod_choose`, `h_sum` |
| 108 | 8 | 5 | 1 | `Nat.cast_nonneg` | `Paclib.mul_natCast_nonneg` |
| 109 | 8 | 5 | 1 | `Nat.div_eq_of_lt _` | `Paclib.Set.ncard_preimage_div_const`, `h_div` |
| 110 | 8 | 6 | 1 | `Nat.lt_two_pow_self` | `Paclib.Nat.natCast_lt_two_pow` |
| 111 | 8 | 4 | 1 | `Or.imp _ _ _` | `Paclib.Available.comp` |
| 112 | 8 | 5 | 1 | `dotProduct` | `Paclib.Matrix.star_dotProduct_self_eq_ofReal_sum` |
| 113 | 8 | 6 | 1 | `lt_of_lt_of_eq _ _` | `Paclib.Nat.lt_div_add_one_mul` |
| 114 | 8 | 7 | 1 | `lt_of_not_ge _` | `Paclib.SimpleGraph.cliqueNum_lt_iff` |
| 115 | 8 | 5 | 1 | `lt_trichotomy` | `Paclib.Antitone.eq_of_mem_Ioo_of_mem_Icc` |
| 116 | 8 | 7 | 1 | `mul_le_mul_of_nonneg_left _ _` | `Paclib.Nat.mul_floor_le_floor_natCast_mul` |
| 117 | 8 | 5 | 1 | `pow_add` | `Paclib.Nat.pow_mul_mod_pow_add_sub_one`, `h_lt_mul` |
| 118 | 8 | 7 | 1 | `pow_succ` | `Paclib.Fin.neg_one_pow_val_add_one`, `h_of_lt` |
| 119 | 8 | 7 | 1 | `pow_succ'` | `Paclib.pow_add_one_mul` |
| 120 | 8 | 7 | 1 | `smul_eq_mul` | `Paclib.List.length_flatMap_of_length_eq` |
| 121 | 8 | 7 | 1 | `zero_add` | `Paclib.Finset.sum_filter_piAntidiag_prod_choose`, `h_prod_cons` |
| 122 | 8 | 8 | 1 | `linarith` | `Paclib.Nat.mul_log_sub_le_log_factorial` |
| 123 | 8 | 6 | 1 | `push_cast; …` | `Paclib.Nat.mul_floor_le_floor_natCast_mul` |
| 124 | 7 | 6 | 1 | `by_cases` | `Paclib.Turing.initList_def` |
| 125 | 7 | 7 | 1 | `Classical.not_not` | `Paclib.Finset.eq_zero_of_notMem_of_mem_piAntidiag` |
| 126 | 7 | 3 | 1 | `Fin.addCases _ _` | `Paclib.Fin.append_comp_swap_castAdd` |
| 127 | 7 | 1 | 1 | `Fin.insertNth_apply_succAbove` | `Paclib.Fin.insertNth_succ_castSucc` |
| 128 | 7 | 4 | 1 | `Finsupp.mem_support_iff` | `Paclib.Finsupp.single_one_le_iff` |
| 129 | 7 | 7 | 1 | `Finsupp.single_apply` | `Paclib.Finsupp.sum_single_one_apply` |
| 130 | 7 | 4 | 1 | `Function.comp_apply` | `Paclib.Tuple.val_sort_symm_apply`, `h_orderEmbOfFin` |
| 131 | 7 | 4 | 1 | `Nat.card_congr` | `Paclib.Nat.card_sigma_eq_finsum_card` |
| 132 | 7 | 6 | 1 | `Nat.cast_pos` | `Paclib.Nat.natCast_factorial_pos` |
| 133 | 7 | 6 | 1 | `Nat.le_add_right` | `Paclib.Fin.castAdd_ne_natAdd` |
| 134 | 7 | 7 | 1 | `Nat.mul_le_mul_left _` | `Paclib.Nat.two_pow_size_le_two_mul` |
| 135 | 7 | 5 | 1 | `Nat.mul_le_mul_right _` | `Paclib.Nat.mul_le_mul_comm` |
| 136 | 7 | 6 | 1 | `Nat.pow_le_pow_right _ _` | `Paclib.Nat.mul_pow_mono` |
| 137 | 7 | 2 | 1 | `Nat.size_le` | `Paclib.Nat.size_le_self` |
| 138 | 7 | 6 | 1 | `Subtype.ext _` | `Paclib.Function.Pullback.ext` |
| 139 | 7 | 6 | 1 | `le_total` | `Paclib.apply_min_apply_max` |
| 140 | 7 | 6 | 1 | `let := _; _` | `Paclib.HasCostLE.simulate` |
| 141 | 7 | 5 | 1 | `pow_two` | `Paclib.Fintype.card_prod_le_sq` |
| 142 | 7 | 7 | 1 | `zero_lt_one` | `Paclib.div_add_one_pos` |
| 143 | 7 | 1 | 1 | `⟨_, _⟩` | `Paclib.AdaptedIntegrable.neg` |
| 144 | 7 | 7 | 1 | `fun_prop` | `Paclib.Measurable.round` |
| 145 | 6 | 2 | 1 | `Fin.append_right` | `Paclib.StraightLine.join`, `h_castSucc_natAdd` |
| 146 | 6 | 4 | 1 | `Fin.ext_iff` | `Paclib.List.replicate_eq_replicate_iff` |
| 147 | 6 | 1 | 1 | `Finpartition.le _ _` | `Paclib.Finpartition.le_iff_forall_part_subset` |
| 148 | 6 | 6 | 1 | `Finset.card_univ` | `Paclib.List.length_eq_card` |
| 149 | 6 | 5 | 1 | `Finset.subset_univ` | `Paclib.Fintype.prod_card_eq_card_filter_piFinset_mul_prod` |
| 150 | 6 | 6 | 1 | `Finset.sum_le_sum _` | `Paclib.Finset.sum_mul_le_sum_mul_mul` |
| 151 | 6 | 6 | 1 | `Function.Injective.extend_apply _` | `Paclib.Matrix.exists_isometry_extension`, `h_transpose_of` |
| 152 | 6 | 4 | 1 | `Iff.symm _` | `Paclib.oneOneReducible_iff` |
| 153 | 6 | 4 | 1 | `Nat.card_eq_fintype_card` | `Paclib.Nat.card_subtype_equiv_apply_eq`, `hb` |
| 154 | 6 | 6 | 1 | `Nat.lt_succ_self` | `Paclib.Nat.cast_choose_mul_sub`, `h_of_lt` |
| 155 | 6 | 3 | 1 | `Nat.mod_add_div` | `Paclib.Nat.cast_mod_eq_sub_mul_div` |
| 156 | 6 | 6 | 1 | `Or.resolve_left _ _` | `Paclib.eq_zero_of_eq_neg` |
| 157 | 6 | 1 | 1 | `Primrec.comp _ _` | `Paclib.Primrec.int_nonneg` |
| 158 | 6 | 6 | 1 | `Prod.ext _ _` | `Paclib.Function.Pullback.ext` |
| 159 | 6 | 3 | 1 | `Relation.ReflTransGen.refl` | `Paclib.StateTransition.eval_get_eval` |
| 160 | 6 | 6 | 1 | `SemigroupAction.mul_smul` | `Paclib.mul_inv_mul_smul` |
| 161 | 6 | 6 | 1 | `dite_eq_left _` | `Paclib.finSigmaFinEquiv_lt_finSigmaFinEquiv_iff`, `h_add_eq_sum_range` |
| 162 | 6 | 5 | 1 | `ge_of_eq _` | `Paclib.Matrix.card_le_rank` |
| 163 | 6 | 5 | 1 | `le_or_gt` | `Paclib.Nat.cast_choose_mul_sub` |
| 164 | 6 | 6 | 1 | `not_le_of_gt _ _` | `Paclib.Set.exists_lt_mem_Ioc_of_mem_Ioc`, `h_zero` |
| 165 | 6 | 5 | 1 | `pow_pos _` | `Paclib.mul_pow_pos` |
| 166 | 6 | 2 | 1 | `⟨_, _⟩` | `Paclib.CeilDiv.isRoundedDiv_ceilDiv` |
| 167 | 6 | 4 | 1 | `filter_upwards […] with ○ _ _; …` | `Paclib.Nat.eventually_add_one_le_pow_div` |
| 168 | 6 | 5 | 1 | `grind` | `Paclib.Primrec.of_eq_sub` |
| 169 | 5 | 4 | 1 | `cases _` | `Paclib.Real.abs_sign_le_one` |
| 170 | 5 | 5 | 1 | `cases ○; · …; · …` | `Paclib.Nat.sum_Icc_choose_eq_two_pow_sub_two` |
| 171 | 5 | 5 | 1 | `congr 1; …` | `Paclib.List.Nodup.sum_map` |
| 172 | 5 | 5 | 1 | `decide` | `Paclib.ZMod.ne_one_iff` |
| 173 | 5 | 5 | 1 | `*` | `Paclib.Encodable.encode_encode_map` |
| 174 | 5 | 1 | 1 | `Fin.append_left` | `Paclib.Fin.insertNth_natAdd_append`, `h_apply_castAdd` |
| 175 | 5 | 4 | 1 | `Fin.succ_last` | `Paclib.Fin.exists_orderHom_succAbove_eq`, `hv'` |
| 176 | 5 | 2 | 1 | `Fin.val_natAdd` | `Paclib.Fin.append_comp_swap_castAdd`, `h_ne` |
| 177 | 5 | 4 | 1 | `Finset.card_union_of_disjoint _` | `Paclib.Finset.two_mul_card_filter_fst_lt_snd_prod` |
| 178 | 5 | 3 | 1 | `Finset.mem_erase` | `Paclib.Finset.card_filter_lt_add_card_filter_gt`, `h_filter_lt` |
| 179 | 5 | 5 | 1 | `Finset.mem_product` | `Paclib.Nat.card_filter_not_dvd_choose_add_mul`, `h_mem_product` |
| 180 | 5 | 5 | 1 | `Finset.sum_add_distrib` | `Paclib.Matrix.mul_map_im` |
| 181 | 5 | 5 | 1 | `Finset.sum_mul` | `Paclib.Fintype.sum_univ_sq_sub` |
| 182 | 5 | 1 | 1 | `Finsupp.degree_apply` | `Paclib.Finsupp.card_toMultiset_eq_degree` |
| 183 | 5 | 4 | 1 | `Finsupp.notMem_support_iff` | `Paclib.Nat.mul_dvd_iff_forall_not_pow_dvd`, `h_factorization_eq_zero` |
| 184 | 5 | 2 | 1 | `Finsupp.weight_apply` | `Paclib.Finsupp.weight_comp_eq_apply_linearCombination` |
| 185 | 5 | 5 | 1 | `Function.Injective.eq_iff _` | `Paclib.Finsupp.toLex_mapDomain_le_toLex_mapDomain_iff` |
| 186 | 5 | 4 | 1 | `Function.update_self` | `Paclib.Set.injOn_update_of_injOn_diff`, `h'` |
| 187 | 5 | 4 | 1 | `Iff.rfl` | `Paclib.manyOneReducible_iff` |
| 188 | 5 | 5 | 1 | `Left.mul_nonneg _ _` | `Paclib.mul_natCast_nonneg` |
| 189 | 5 | 1 | 1 | `Matrix.PosSemidef.dotProduct_mulVec_nonneg _` | `Paclib.Matrix.PosSemidef.sq_dotProduct_mulVec_le` |
| 190 | 5 | 3 | 1 | `Matrix.mul_assoc` | `Paclib.Matrix.IsHermitian.cfc_mul_eq_mul_cfc`, `h_pow_add_one_mul` |
| 191 | 5 | 2 | 1 | `MvPolynomial.mem_support_iff` | `Paclib.MvPolynomial.totalDegree_pderiv_lt`, `coeff_ne` |
| 192 | 5 | 3 | 1 | `Nat.add_mul_mod_self_left` | `Paclib.Nat.add_mul_mod_eq_of_lt` |
| 193 | 5 | 4 | 1 | `Nat.cast_ne_zero` | `Paclib.Nat.natCast_factorial_ne_zero` |
| 194 | 5 | 4 | 1 | `Nat.choose_eq_zero_of_lt _` | `Paclib.Nat.card_filter_not_dvd_choose_add_mul`, `h_le` |
| 195 | 5 | 3 | 1 | `Nat.lt_one_iff` | `Paclib.Nat.sum_digits_add_mul`, `h_of_eq_one` |
| 196 | 5 | 2 | 1 | `Nat.lt_size_self` | `Paclib.Nat.pow_le_two_pow_mul_size` |
| 197 | 5 | 4 | 1 | `Nat.lt_succ_iff` | `Paclib.Nat.card_filter_not_dvd_choose_add_mul`, `h_mem_product` |
| 198 | 5 | 1 | 1 | `Primrec₂.comp _ _ _` | `Paclib.Primrec.int_neg` |
| 199 | 5 | 4 | 1 | `Set.ext _` | `Paclib.SimpleGraph.cliqueNum_congr` |
| 200 | 5 | 4 | 1 | `Set.finite_range` | `Paclib.Language.IsRegular.of_monoidHom` |
| 201 | 5 | 5 | 1 | `Subsingleton.elim` | `Paclib.Language.eq_zero_or_one`, `h_mem_iff` |
| 202 | 5 | 5 | 1 | `_ _ _ _ _` | `Paclib.IsCompactElement.map_orderIso` |
| 203 | 5 | 4 | 1 | `_ _ _ _ _ _` | `Paclib.ConvexOn.le_of_eventually_le_on_ray` |
| 204 | 5 | 5 | 1 | `add_assoc` | `Paclib.Multiset.countP_le_eq_count_add_countP_lt`, `h_add_ite_of_ne` |
| 205 | 5 | 5 | 1 | `and_comm` | `Paclib.Finpartition.mem_part_comm` |
| 206 | 5 | 4 | 1 | `congr( ○ )` | `Paclib.Matrix.det_one_add_of_isNilpotent` |
| 207 | 5 | 5 | 1 | `iff_of_true _ _` | `Paclib.Language.eq_zero_or_one` |
| 208 | 5 | 5 | 1 | `lt_of_le_of_ne _ _` | `Paclib.SimpleGraph.three_lt_egirth_iff` |
| 209 | 5 | 4 | 1 | `mul_ne_zero _ _` | `Paclib.Nat.mul_dvd_iff_forall_not_pow_dvd` |
| 210 | 5 | 5 | 1 | `mul_pow` | `Paclib.mul_mul_pow_pow` |
| 211 | 5 | 3 | 1 | `ne_of_lt _` | `Paclib.Finsupp.filter_lt_add_single_add_filter_gt`, `h_apply_of_lt` |
| 212 | 5 | 4 | 1 | `one_mul` | `Paclib.Nat.exists_one_div_add_one_div_eq_iff`, `h_eq_iff` |
| 213 | 5 | 5 | 1 | `pow_le_pow_left₀ _ _` | `Paclib.Real.pow_le_exp_natCast_mul` |
| 214 | 5 | 5 | 1 | `sq_nonneg` | `Paclib.Real.exp_le_one_add_add_sq_div_two`, `h_one_add_add_sq_div_two_nonneg` |
| 215 | 5 | 5 | 1 | `grind […]` | `Paclib.Nat.nth_eq_iff` |
| 216 | 5 | 5 | 1 | `grw […]` | `Paclib.norm_sum_smul_le_card_mul` |
| 217 | 5 | 5 | 1 | `induction using Multiset.induction_on \| cons => … \| empty => …` | `Paclib.Finsupp.weight_toFinsupp` |
| 218 | 5 | 4 | 1 | `nlinarith` | `Paclib.Nat.mul_add_mul_mul_le_two_mul_mul` |
| 219 | 5 | 5 | 1 | `nlinarith […]` | `Paclib.YoungDiagram.fst_add_snd_lt_card` |
| 220 | 5 | 5 | 1 | `simp […] at h` | `Paclib.MvPolynomial.pderiv_ne_zero_of_mem_support`, `pos` |
| 221 | 4 | 1 | 1 | `Choose.choose_modEq_choose_mod_mul_choose_div_nat` | `Paclib.Choose.choose_sub_one_sub_one_modEq_one` |
| 222 | 4 | 2 | 1 | `Disjoint.mono_left _ _` | `Paclib.Finset.card_filter_card_inter_eq_powersetCard`, `h_card_union` |
| 223 | 4 | 4 | 1 | `Disjoint.mono_right _ _` | `Paclib.exists_finset_isAtom_sup_eq`, `hdisj` |
| 224 | 4 | 4 | 1 | `Disjoint.symm _` | `Paclib.Finsupp.injOn_add_of_disjoint`, `h_snd` |
| 225 | 4 | 3 | 1 | `Equiv.apply_symm_apply` | `Paclib.Equiv.bijOn_of_coe_eq`, `h_mem_image_of_mem` |
| 226 | 4 | 4 | 1 | `Equiv.ext _` | `Paclib.Equiv.trans_piCongrLeft_piCongrLeft` |
| 227 | 4 | 2 | 1 | `Equiv.swap_apply_of_ne_of_ne _ _` | `Paclib.Fin.append_comp_swap_natAdd`, `h_apply_castAdd` |
| 228 | 4 | 3 | 1 | `Fin.le_def` | `Paclib.Fin.val_predAbove`, `h_le_of_le_castSucc` |
| 229 | 4 | 1 | 1 | `Fin.ne_of_val_ne _` | `Paclib.Fin.update_append_natAdd`, `h_update_append_natAdd_castAdd` |
| 230 | 4 | 2 | 1 | `Fin.val_castAdd` | `Paclib.Fin.append_comp_swap_castAdd`, `h_ne` |
| 231 | 4 | 4 | 1 | `Fin.val_one'` | `Paclib.Fin.val_one_of_two_le` |
| 232 | 4 | 3 | 1 | `Fin.val_succ` | `Paclib.Fin.swap_castSucc_succ_succAbove`, `h_succAbove_castSucc` |
| 233 | 4 | 3 | 1 | `Finset.card_filter_add_card_filter_not` | `Paclib.card_filter_eq_univ_add_hammingDist` |
| 234 | 4 | 4 | 1 | `Finset.card_product` | `Paclib.Finpartition.card_parts_inf_le` |
| 235 | 4 | 4 | 1 | `Finset.card_range` | `Paclib.YoungDiagram.fst_add_one_mul_snd_add_one_le_card` |
| 236 | 4 | 3 | 1 | `Finset.inter_eq_left` | `Paclib.Finset.card_symmDiff_add_two_mul_card_inter`, `hcard` |
| 237 | 4 | 4 | 1 | `Finset.mem_image_of_mem _` | `Paclib.Tuple.comp_sort_eq_orderEmbOfFin` |
| 238 | 4 | 4 | 1 | `Finset.mem_insert_self` | `Paclib.Finset.exists_right_gap` |
| 239 | 4 | 2 | 1 | `Finset.mem_powersetCard` | `Paclib.Finset.card_filter_card_inter_eq_powersetCard`, `h_mem_filter` |
| 240 | 4 | 4 | 1 | `Finset.sum_subset _ _` | `Paclib.Nat.sum_range_descFactorial_mul_choose_mul_choose`, `h_sum` |
| 241 | 4 | 3 | 1 | `Finset.sup_le _` | `Paclib.MvPolynomial.degreeOf_sum_le_of_degreeOf_le` |
| 242 | 4 | 3 | 1 | `Finsupp.add_apply` | `Paclib.Finsupp.weight_ite_eq_mapDomain_apply`, `h_add` |
| 243 | 4 | 4 | 1 | `Finsupp.ext _` | `Paclib.Multiset.toFinsupp_erase` |
| 244 | 4 | 2 | 1 | `Finsupp.sum` | `Paclib.MvPolynomial.IsWeightedHomogeneous.smul_const` |
| 245 | 4 | 4 | 1 | `Fintype.card_fin` | `Paclib.ZMod.card_eq_pow_of_linearEquiv` |
| 246 | 4 | 3 | 1 | `Fintype.ofFinite` | `Paclib.SimpleGraph.Colorable.card_le_indepNum_mul` |
| 247 | 4 | 3 | 1 | `Function.extend_apply' _` | `Paclib.Function.extend_eq`, `h_extend_of_not_exists` |
| 248 | 4 | 4 | 1 | `Iff.mp _ _ _` | `Paclib.Finset.SupIndep.isCompl_sup_erase` |
| 249 | 4 | 3 | 1 | `Iff.mpr _ _ _` | `Paclib.Submodule.exists_apply_ne_zero_of_mem_span` |
| 250 | 4 | 1 | 1 | `IsDerivation.cons _ _ _` | `Paclib.isDerivation_cons` |
| 251 | 4 | 1 | 1 | `IsDerivation.nil` | `Paclib.IsDerivation.map` |
| 252 | 4 | 1 | 1 | `Language.IsRegular.finite_range_leftQuotient _` | `Paclib.Language.IsRegular.preimage` |
| 253 | 4 | 4 | 1 | `Left.add_pos_of_nonneg_of_pos _ _` | `Paclib.natCast_add_pos` |
| 254 | 4 | 1 | 1 | `List.forall_mem_cons` | `Paclib.IsDerivation.simulate`, `h_mem_of_subset_of_mem_of_mem` |
| 255 | 4 | 4 | 1 | `Matrix.isUnit_iff_isUnit_det` | `Paclib.Matrix.isUnit_of_map` |
| 256 | 4 | 3 | 1 | `Matrix.mul_apply` | `Paclib.Matrix.mul_map_im` |
| 257 | 4 | 4 | 1 | `Nat.Prime.one_lt _` | `Paclib.Nat.card_filter_not_dvd_choose`, `h_of_ne_zero` |
| 258 | 4 | 4 | 1 | `Nat.add_sub_cancel_left` | `Paclib.Nat.sum_range_descFactorial_mul_choose_mul_choose`, `h_term` |
| 259 | 4 | 2 | 1 | `Nat.clog_le_of_le_pow _` | `Paclib.Nat.clog_factorial_le_mul_clog` |
| 260 | 4 | 3 | 1 | `Nat.div_add_mod` | `Paclib.Finsupp.nsmul_mapRange_div_add_mapRange_mod` |
| 261 | 4 | 4 | 1 | `Nat.eq_of_mul_eq_mul_left _ _` | `Paclib.Nat.Prime.lcm_mul_eq_of_dvd_of_not_mul_dvd` |
| 262 | 4 | 4 | 1 | `Nat.factorial_pos` | `Paclib.Nat.natCast_factorial_pos` |
| 263 | 4 | 4 | 1 | `Nat.le_div_iff_mul_le _` | `Paclib.Nat.image_const_mul_Iio_add_sub_one_div`, `h_mul_lt_iff` |
| 264 | 4 | 4 | 1 | `Nat.le_succ` | `Paclib.Nat.exists_mem_Icc_eq`, `h_of_mem_Icc` |
| 265 | 4 | 4 | 1 | `Nat.mul_add_one` | `Paclib.Nat.pow_mul_mod_pow_add_sub_one`, `h_add_one_le` |
| 266 | 4 | 4 | 1 | `Nat.mul_comm` | `Paclib.List.ofFn_eq_flatten` |
| 267 | 4 | 4 | 1 | `Nat.sub_add_cancel _` | `Paclib.Nat.pow_add_pow_lt_pow`, `h_pow_eq_mul` |
| 268 | 4 | 3 | 1 | `Nat.zero_lt_of_lt _` | `Paclib.Nat.add_mul_div_eq_of_lt` |
| 269 | 4 | 1 | 1 | `Primrec.int_toNat` | `Paclib.Primrec.int_nonneg` |
| 270 | 4 | 1 | 1 | `Primrec.snd` | `Paclib.Primrec.int_add` |
| 271 | 4 | 3 | 1 | `Real.log_pos _` | `Paclib.Real.log_two_pos` |
| 272 | 4 | 1 | 1 | `Relation.Square.reflTransGen_left _` | `Paclib.Relation.Square.reflTransGen_right` |
| 273 | 4 | 4 | 1 | `Subtype.ext_iff` | `Paclib.Cardinal.mk_le_aleph_one_mul_of_mk_preimage_le`, `hpre` |
| 274 | 4 | 4 | 1 | `Subtype.val_injective` | `Paclib.Function.Injective.of_range_eq` |
| 275 | 4 | 4 | 1 | `add_right_comm` | `Paclib.Multiset.countP_le_eq_count_add_countP_lt`, `h_add_ite_self` |
| 276 | 4 | 4 | 1 | `apply _` | `Paclib.Fin.not_exists_castAdd_eq_of_le` |
| 277 | 4 | 3 | 1 | `continuous_const` | `Paclib.MvPolynomial.isOpen_eval_ne_zero` |
| 278 | 4 | 3 | 1 | `continuous_id` | `Paclib.Matrix.isOpen_setOf_isUnit` |
| 279 | 4 | 3 | 1 | `div_le_iff₀' _` | `Paclib.one_div_mul_le` |
| 280 | 4 | 1 | 1 | `leastCard_le_mk _` | `Paclib.leastCard_le_leastCard` |
| 281 | 4 | 4 | 1 | `lt_of_eq_of_lt _ _` | `Paclib.Int.natCast_natAbs_lt` |
| 282 | 4 | 4 | 1 | `map_sum` | `Paclib.Matrix.IsHermitian.sum_univ_eigenvalues` |
| 283 | 4 | 4 | 1 | `mt _ _` | `Paclib.Fin.sub_one_ne_left` |
| 284 | 4 | 4 | 1 | `ne_of_lt _ _` | `Paclib.Fin.ne_of_le_of_lt` |
| 285 | 4 | 4 | 1 | `not_le` | `Paclib.IsRoundedDiv.pos_of_ne_zero` |
| 286 | 4 | 4 | 1 | `one_div` | `Paclib.Real.rpow_one_div_natCast_pow` |
| 287 | 4 | 2 | 1 | `pos_of_ne_zero _` | `Paclib.Nat.forall_not_dvd_choose_iff`, `h_lt` |
| 288 | 4 | 3 | 1 | `pow_zero` | `Paclib.Nat.exists_dvd_and_eq_mul_pow_of_dvd_factorization`, `h_pow_mod_of_notMem` |
| 289 | 4 | 4 | 1 | `sub_nonneg` | `Paclib.Nat.natCast_sub_natCast_nonneg` |
| 290 | 4 | 4 | 1 | `sum_mem _` | `Paclib.Filter.ZeroAtFilter.sum` |
| 291 | 4 | 4 | 1 | `zero_lt_two` | `Paclib.Nat.testBit_eq_false` |
| 292 | 4 | 4 | 1 | `field_simp; …` | `Paclib.Real.sigmoid_sub_log` |
| 293 | 4 | 3 | 1 | `grw […]; …` | `Paclib.Real.cot_le_inv` |
| 294 | 4 | 4 | 1 | `induction using Finset.induction_on \| empty => … \| insert => …` | `Paclib.InfClosed.finset_sup_induction` |
| 295 | 4 | 1 | 1 | `induction using MvPolynomial.induction_on \| C => … \| add => … \| mul_X => …` | `Paclib.MvPolynomial.aeval_optionElim` |
| 296 | 4 | 3 | 1 | `norm_num` | `Paclib.Real.exp_one_le_three` |
| 297 | 4 | 3 | 1 | `simp at h` | `Paclib.Nat.two_le_of_cast_inv_lt_one` |
| 298 | 4 | 3 | 1 | `simp_all […]` | `Paclib.Int.ediv_natCast_eq_ite` |
| 299 | 3 | 3 | 1 | `by_cases; · …; …` | `Paclib.Fin.Iic_union_Ici_union_iUnion_Icc_castSucc_succ` |
| 300 | 3 | 3 | 1 | `cases; · …; · …` | `Paclib.Nat.card_subtype_nonempty` |
| 301 | 3 | 3 | 1 | `conv_lhs => rw […]` | `Paclib.Projectivization.smul_eq_iff` |
| 302 | 3 | 3 | 1 | `And.right _ _` | `Paclib.Finset.eq_zero_of_notMem_of_mem_piAntidiag` |
| 303 | 3 | 3 | 1 | `Classical.skolem` | `Paclib.Matrix.map_intCast_eq_map_intCast_iff` |
| 304 | 3 | 2 | 1 | `Commute.eq _` | `Paclib.Nat.inv_factorial_mul_inv_factorial` |
| 305 | 3 | 3 | 1 | `Equiv.injective _` | `Paclib.Finsupp.sumElim_inj` |
| 306 | 3 | 3 | 1 | `Exists.choose_spec _` | `Paclib.Function.extend_eq`, `h_extend_of_exists` |
| 307 | 3 | 1 | 1 | `Fact.out` | `Paclib.Choose.choose_mul_add_mul_modEq_choose_nat`, `hp` |
| 308 | 3 | 3 | 1 | `False.elim _` | `Paclib.Set.exists_lt_mem_Ioc_of_mem_Ioc`, `h_zero` |
| 309 | 3 | 2 | 1 | `Filter.Eventually.of_forall _` | `Paclib.MeasureTheory.Integrable.of_measurable_of_abs_le` |
| 310 | 3 | 2 | 1 | `Filter.Tendsto.eventually _ _` | `Paclib.Nat.eventually_mul_log_le` |
| 311 | 3 | 2 | 1 | `Filter.eventually_ge_atTop` | `Paclib.Nat.eventually_add_one_le_pow_div` |
| 312 | 3 | 3 | 1 | `Filter.tendsto_atTop` | `Paclib.tendsto_of_le_pow` |
| 313 | 3 | 3 | 1 | `Fin.castSucc_lt_succ` | `Paclib.Fin.update_insertNth_castSucc_succ`, `h_of_lt` |
| 314 | 3 | 1 | 1 | `Fin.coe_finRotate_eq_ite` | `Paclib.Fin.finRotate_rev_finRotate_rev` |
| 315 | 3 | 1 | 1 | `Fin.contractNth_apply_of_lt _` | `Paclib.Fin.contractNth_last` |
| 316 | 3 | 3 | 1 | `Fin.elim0` | `Paclib.StraightLine.straightLine_zero` |
| 317 | 3 | 1 | 1 | `Fin.eq_insertNth_iff` | `Paclib.Fin.insertNth_cast_castAdd_append` |
| 318 | 3 | 3 | 1 | `Fin.lt_def` | `Paclib.Fin.val_predAbove`, `h_lt_of_castSucc_lt` |
| 319 | 3 | 1 | 1 | `Fin.removeNth_apply` | `Paclib.Fin.removeNth_succ_cons` |
| 320 | 3 | 2 | 1 | `Fin.snoc_castSucc` | `Paclib.StraightLine.join`, `h_castSucc_natAdd` |
| 321 | 3 | 1 | 1 | `Fin.snoc_last` | `Paclib.Fin.snoc_comp_swap_castSucc`, `h_apply_last` |
| 322 | 3 | 3 | 1 | `Fin.succAbove_succ_self` | `Paclib.Fin.insertNth_succ_castSucc` |
| 323 | 3 | 3 | 1 | `Fin.val_add` | `Paclib.Fin.ofNat_add_one` |
| 324 | 3 | 3 | 1 | `Fin.val_castSucc` | `Paclib.Fin.val_predAbove`, `h_lt_of_castSucc_lt` |
| 325 | 3 | 1 | 1 | `Finpartition.mem_bind` | `Paclib.Finpartition.bind_le` |
| 326 | 3 | 2 | 1 | `Finpartition.mem_bot_iff` | `Paclib.Finpartition.part_bot` |
| 327 | 3 | 1 | 1 | `Finpartition.nonempty_of_mem_parts _` | `Paclib.Finpartition.le_iff_forall_part_subset` |
| 328 | 3 | 3 | 1 | `Finset.card_equiv _` | `Paclib.hammingNorm_comp_eq_hammingNorm` |
| 329 | 3 | 3 | 1 | `Finset.card_lt_card _` | `Paclib.Finset.card_filter_lt_lt_card_filter_lt` |
| 330 | 3 | 2 | 1 | `Finset.card_powersetCard` | `Paclib.Finset.card_filter_subset_powersetCard_card_add` |
| 331 | 3 | 2 | 1 | `Finset.card_sdiff_of_subset _` | `Paclib.Finset.card_filter_subset_powersetCard_card_add` |
| 332 | 3 | 3 | 1 | `Finset.exists_mem_eq_sup _` | `Paclib.Finpartition.IsEquipartition.card_parts_mul_sup_parts_card_lt` |
| 333 | 3 | 3 | 1 | `Finset.finite_toSet` | `Paclib.IsCompact.convexHull` |
| 334 | 3 | 3 | 1 | `Finset.mem_insert_of_mem _` | `Paclib.Finset.exists_right_gap` |
| 335 | 3 | 1 | 1 | `Finset.mem_inter` | `Paclib.Finpartition.sum_apply_part_of_subset` |
| 336 | 3 | 3 | 1 | `Finset.mem_range_succ_iff` | `Paclib.MvPolynomial.support_subset_finsupp_range` |
| 337 | 3 | 2 | 1 | `Finset.mem_singleton_self` | `Paclib.Finpartition.part_bot` |
| 338 | 3 | 1 | 1 | `Finset.ne_empty_of_mem _` | `Paclib.Finpartition.part_top` |
| 339 | 3 | 2 | 1 | `Finset.prod_cons` | `Paclib.Finset.sum_filter_piAntidiag_prod_choose`, `h_prod_cons` |
| 340 | 3 | 2 | 1 | `Finset.prod_pow_eq_pow_sum` | `Paclib.Finsupp.prod_pow_eq_pow_degree` |
| 341 | 3 | 3 | 1 | `Finset.subset_union_left` | `Paclib.Nat.exists_dvd_and_eq_mul_pow_of_dvd_factorization`, `h_prod` |
| 342 | 3 | 3 | 1 | `Finset.sum_const` | `Paclib.List.length_flatten_ofFn`, `h_sum_erase_univ_length` |
| 343 | 3 | 3 | 1 | `Finset.sum_insert _` | `Paclib.ArithmeticFunction.sigma_sub_pow`, `h_sum_divisors_sub` |
| 344 | 3 | 3 | 1 | `Finset.sup_insert` | `Paclib.exists_isCompl_finset_sup_of_isAtom`, `h_disjoint_insert` |
| 345 | 3 | 3 | 1 | `Finsupp.prod` | `Paclib.Finsupp.prod_pow_eq_pow_degree` |
| 346 | 3 | 2 | 1 | `Finsupp.single_le_iff` | `Paclib.Finsupp.single_one_le_iff` |
| 347 | 3 | 3 | 1 | `Fintype.card_congr` | `Paclib.Fintype.card_subtype_injective` |
| 348 | 3 | 1 | 1 | `Fintype.card_finset` | `Paclib.Nat.card_subtype_even_card`, `h_add` |
| 349 | 3 | 2 | 1 | `Function.Embedding.ext _` | `Paclib.exists_trans_eq` |
| 350 | 3 | 3 | 1 | `Function.Embedding.injective` | `Paclib.Matrix.exists_isometry_extension`, `h_transpose_of` |
| 351 | 3 | 3 | 1 | `Function.Embedding.injective _` | `Paclib.Multiset.Nodup.coe_injective` |
| 352 | 3 | 3 | 1 | `Function.Embedding.nonempty_of_card_le _` | `Paclib.Matrix.exists_isometry_extension` |
| 353 | 3 | 3 | 1 | `Function.Injective.comp _ _` | `Paclib.Function.Injective.sumElim_comp_comp_injective` |
| 354 | 3 | 1 | 1 | `Function.Injective.map_swap _` | `Paclib.Fin.append_comp_swap_castAdd`, `h_apply_castAdd` |
| 355 | 3 | 2 | 1 | `Function.extend_def` | `Paclib.Filter.Tendsto.extend_cofinite`, `h_extend_apply` |
| 356 | 3 | 2 | 1 | `Function.update_apply` | `Paclib.Fin.update_append_castAdd`, `h_update_append_castAdd_castAdd` |
| 357 | 3 | 3 | 1 | `LT.lt.false _` | `Paclib.Valuation.exists_le_of_mem_span` |
| 358 | 3 | 2 | 1 | `Left.add_nonneg _ _` | `Paclib.mul_sq_add_sq_nonneg` |
| 359 | 3 | 2 | 1 | `List.SortedLT.pairwise _` | `Paclib.Nat.bitIndices_eq_filter_range` |
| 360 | 3 | 2 | 1 | `List.append_eq_nil_iff` | `Paclib.Language.leftQuotient_kstar`, `h_exists_nil` |
| 361 | 3 | 2 | 1 | `List.map_congr_left _` | `Paclib.Nat.digits_two` |
| 362 | 3 | 3 | 1 | `List.map_cons` | `Paclib.Nat.prod_map_digits_add_mul`, `h_of_ne_zero` |
| 363 | 3 | 3 | 1 | `List.mem_map` | `Paclib.Nat.Prime.not_dvd_prod_factorial_map_digits` |
| 364 | 3 | 3 | 1 | `List.prod_cons` | `Paclib.Nat.prod_map_digits_add_mul`, `h_of_ne_zero` |
| 365 | 3 | 1 | 1 | `Matrix.PosDef.posSemidef _` | `Paclib.Matrix.PosDef.sq_dotProduct_le` |
| 366 | 3 | 1 | 1 | `Matrix.PosSemidef.isHermitian _` | `Paclib.Matrix.PosSemidef.blockDiagonal`, `symm` |
| 367 | 3 | 1 | 1 | `Matrix.continuousOn_spectrum` | `Paclib.Matrix.cfc_const_mul` |
| 368 | 3 | 2 | 1 | `Matrix.det_apply'` | `Paclib.Matrix.analyticAt_det` |
| 369 | 3 | 3 | 1 | `Matrix.mulVec` | `Paclib.Matrix.blockDiagonal_mulVec_apply` |
| 370 | 3 | 3 | 1 | `Matrix.mulVecLin` | `Paclib.Matrix.rank_add_finrank_ker` |
| 371 | 3 | 2 | 1 | `Matrix.mulVec_mulVec` | `Paclib.Matrix.isNilpotent_of_mulVec_mem`, `h_mulVec_pow_add_one` |
| 372 | 3 | 2 | 1 | `Multiset.map_map` | `Paclib.Finset.noncommProd_map` |
| 373 | 3 | 3 | 1 | `MvPolynomial.le_totalDegree _` | `Paclib.MvPolynomial.sum_univ_le_totalDegree` |
| 374 | 3 | 2 | 1 | `MvPolynomial.totalDegree_mul` | `Paclib.MvPolynomial.totalDegree_C_mul_le` |
| 375 | 3 | 2 | 1 | `Nat.Prime.ne_one _` | `Paclib.Nat.card_filter_not_dvd_choose`, `h_zero` |
| 376 | 3 | 3 | 1 | `Nat.Prime.ne_zero _` | `Paclib.Nat.prime_of_isUnit_sub_one`, `h_ne_zero` |
| 377 | 3 | 3 | 1 | `Nat.Prime.two_le _` | `Paclib.Nat.forall_not_dvd_choose_iff`, `h_lt` |
| 378 | 3 | 2 | 1 | `Nat.add_choose_eq` | `Paclib.Nat.sum_range_descFactorial_mul_choose_mul_choose`, `h_sum` |
| 379 | 3 | 2 | 1 | `Nat.add_mul_div_left _` | `Paclib.Nat.add_mul_div_eq_of_lt` |
| 380 | 3 | 3 | 1 | `Nat.add_sub_cancel` | `Paclib.Nat.clog_add_sub_one_div`, `h_clog_of_one_lt` |
| 381 | 3 | 3 | 1 | `Nat.add_sub_of_le _` | `Paclib.Finset.card_filter_card_inter_eq_powersetCard`, `h_card_union` |
| 382 | 3 | 2 | 1 | `Nat.card_eq_zero_of_infinite` | `Paclib.Nat.card_subtype_nonempty`, `h_infinite` |
| 383 | 3 | 1 | 1 | `Nat.cast_commute` | `Paclib.Nat.cast_choose_add_one_div_cast_choose` |
| 384 | 3 | 3 | 1 | `Nat.cast_le` | `Paclib.Nat.natCast_sub_natCast_nonneg` |
| 385 | 3 | 3 | 1 | `Nat.cast_mul` | `Paclib.Int.exists_dvd_and_eq_mul_pow_of_mul_eq_pow`, `h_of_eq` |
| 386 | 3 | 1 | 1 | `Nat.choose_zero_right` | `Paclib.Choose.choose_sub_one_sub_one_modEq_one` |
| 387 | 3 | 1 | 1 | `Nat.factorization_mul _ _` | `Paclib.Nat.mul_dvd_iff_forall_not_pow_dvd` |
| 388 | 3 | 3 | 1 | `Nat.le_add_left` | `Paclib.Nat.add_two_pow_le`, `h_of_eq_zero` |
| 389 | 3 | 2 | 1 | `Nat.le_mul_of_pos_left _` | `Paclib.Nat.pow_le_mul` |
| 390 | 3 | 2 | 1 | `Nat.le_mul_of_pos_right _` | `Paclib.Choose.choose_sub_one_sub_one_modEq_one`, `hpq` |
| 391 | 3 | 3 | 1 | `Nat.le_of_dvd _ _` | `Paclib.Nat.forall_not_dvd_choose_iff`, `h_add_one_eq` |
| 392 | 3 | 2 | 1 | `Nat.le_self_pow _` | `Paclib.Nat.le_of_pow_le` |
| 393 | 3 | 3 | 1 | `Nat.lt_mul_div_succ _` | `Paclib.Nat.cast_le_mul_cast_div_add_one` |
| 394 | 3 | 2 | 1 | `Nat.lt_or_ge` | `Paclib.Nat.clog_le` |
| 395 | 3 | 3 | 1 | `Nat.lt_succ_of_le _` | `Paclib.StrictMono.exists_strictMono_nat_extension`, `h_lt_C` |
| 396 | 3 | 2 | 1 | `Nat.minFac_dvd` | `Paclib.Nat.minFac_mem_primeFactors` |
| 397 | 3 | 3 | 1 | `Nat.mul_add_div _` | `Paclib.Set.ncard_preimage_div_const`, `h_div` |
| 398 | 3 | 3 | 1 | `Nat.mul_add_mod` | `Paclib.Set.ncard_preimage_div_const`, `h_mod` |
| 399 | 3 | 3 | 1 | `Nat.mul_pos _ _` | `Paclib.Nat.mul_add_one_pos` |
| 400 | 3 | 3 | 1 | `Nat.not_even_iff_odd` | `Paclib.Nat.card_subtype_odd_card`, `h_add` |
| 401 | 3 | 3 | 1 | `Nat.one_le_iff_ne_zero` | `Paclib.Finsupp.single_one_le_iff` |
| 402 | 3 | 3 | 1 | `Nat.one_le_two_pow` | `Paclib.Nat.add_one_pow_le_pow_self_mul_two_pow`, `h_add_one_pow_zero_le` |
| 403 | 3 | 2 | 1 | `Nat.pos_iff_ne_zero` | `Paclib.Int.ediv_natCast_eq_ite` |
| 404 | 3 | 2 | 1 | `Nat.pow_log_le_self _` | `Paclib.Nat.eventually_mul_log_le` |
| 405 | 3 | 3 | 1 | `Nat.pow_pos _` | `Paclib.Nat.pos_of_pos_of_pow_le` |
| 406 | 3 | 1 | 1 | `Nat.prime_of_mem_primeFactors _` | `Paclib.Nat.mul_dvd_iff_forall_not_pow_dvd`, `h_iff_of_mem` |
| 407 | 3 | 3 | 1 | `Nat.succ_pos` | `Paclib.Nat.mul_add_one_pos` |
| 408 | 3 | 1 | 1 | `Nat.support_factorization` | `Paclib.Nat.pow_factorization_sub_factorization_add_one_dvd`, `h_factorization_ne_zero` |
| 409 | 3 | 1 | 1 | `NormedSpace.hasSum_exp_of_isUnit _` | `Paclib.Matrix.exp_mulVec_eq_smul_of_isUnit` |
| 410 | 3 | 3 | 1 | `Polynomial.aeval_algHom_apply` | `Paclib.Matrix.aeval_mulVecLin` |
| 411 | 3 | 1 | 1 | `Primrec.const` | `Paclib.Primrec.int_toNat` |
| 412 | 3 | 1 | 1 | `Primrec.fst` | `Paclib.Primrec.int_add` |
| 413 | 3 | 1 | 1 | `Primrec.int_neg` | `Paclib.Primrec.int_nonneg` |
| 414 | 3 | 1 | 1 | `Primrec.nat_mul` | `Paclib.Primrec.int_neg` |
| 415 | 3 | 1 | 1 | `Primrec.succ` | `Paclib.Primrec.int_natAbs` |
| 416 | 3 | 3 | 1 | `Prod.ext_iff` | `Paclib.Fintype.sum_sum_eq_two_nsmul_sum_sym2`, `h_filter` |
| 417 | 3 | 3 | 1 | `Real.add_one_le_exp` | `Paclib.Real.pow_le_exp_natCast_mul` |
| 418 | 3 | 3 | 1 | `Real.exp_nat_mul` | `Paclib.Real.pow_le_exp_natCast_mul` |
| 419 | 3 | 1 | 1 | `Real.logb_le_logb_of_le _ _ _` | `Paclib.Real.logb_two_mono` |
| 420 | 3 | 1 | 1 | `Real.logb_pow` | `Paclib.Real.logb_self_pow` |
| 421 | 3 | 1 | 1 | `Real.logb_self_pow _` | `Paclib.Real.natCast_le_logb` |
| 422 | 3 | 3 | 1 | `Real.pow_div_factorial_le_exp _` | `Paclib.Real.exists_add_two_pow_le_mul_two_rpow`, `h_mul_natCast_add_two_pow_le` |
| 423 | 3 | 3 | 1 | `Real.sq_sqrt _` | `Paclib.Nat.centralBinom_mul_sqrt_le_four_pow` |
| 424 | 3 | 2 | 1 | `Relation.ReflTransGen.tail _ _` | `Paclib.Relation.eqvGen_congr`, `h_symmGen_reflTransGen` |
| 425 | 3 | 1 | 1 | `Relation.Square.symm _` | `Paclib.Relation.Square.reflTransGen_right` |
| 426 | 3 | 1 | 1 | `Set.Finite.finite_subsets _` | `Paclib.Set.Finite.isRegular` |
| 427 | 3 | 3 | 1 | `Set.Finite.fintype _` | `Paclib.SimpleGraph.Subgraph.IsMatching.two_mul_ncard_edgeSet` |
| 428 | 3 | 2 | 1 | `Set.Finite.image _` | `Paclib.Filter.Tendsto.extend_cofinite` |
| 429 | 3 | 3 | 1 | `Set.disjoint_left` | `Paclib.Set.InjOn.union_of_disjoint_image` |
| 430 | 3 | 3 | 1 | `Set.mem_iUnion` | `Paclib.Set.Infinite.exists_infinite_inter_preimage` |
| 431 | 3 | 3 | 1 | `Set.mem_ofPred_eq` | `Paclib.Set.exists_countable_forall_iff`, `hx'` |
| 432 | 3 | 3 | 1 | `Set.mem_range` | `Paclib.Finset.card_filter_lt_orderEmbOfFin`, `h_mem_iff` |
| 433 | 3 | 3 | 1 | `Set.mem_univ` | `Paclib.isMaxOn_univ_iff_eq` |
| 434 | 3 | 2 | 1 | `Set.ncard_image_of_injective _` | `Paclib.Nat.ncard_setOf_dvd_inter_Iio` |
| 435 | 3 | 3 | 1 | `Set.ncard_lt_ncard _ _` | `Paclib.Set.ncard_setOf_lt_injective`, `h_ncard_lt` |
| 436 | 3 | 2 | 1 | `Set.rangeFactorization_surjective` | `Paclib.Function.Injective.of_range_eq` |
| 437 | 3 | 3 | 1 | `Set.range_comp` | `Paclib.Equiv.Perm.existsUnique_strictMono_comp`, `hrange` |
| 438 | 3 | 2 | 1 | `SimpleGraph.Adj.ne' _` | `Paclib.SimpleGraph.IsAcyclic.mem_support_of_adj_of_adj`, `h_isPath` |
| 439 | 3 | 2 | 1 | `StrictMono.injective _` | `Paclib.Finsupp.toLex_mapDomain_lt_toLex_mapDomain_iff`, `h_mapDomain_apply` |
| 440 | 3 | 3 | 1 | `Submodule.span_le` | `Paclib.Submodule.exists_apply_ne_zero_of_mem_span` |
| 441 | 3 | 3 | 1 | `add_le_add _ _` | `Paclib.MvPolynomial.totalDegree_mul_le_add` |
| 442 | 3 | 3 | 1 | `calc _ = _ := _ _ = _ := _ _ = _ := _` | `Paclib.Finset.prod_map_sort_subset` |
| 443 | 3 | 3 | 1 | `calc _ = _ := _ _ = _ := _ _ = _ := _ _ = _ := _` | `Paclib.MvPolynomial.finrank_homogeneousSubmodule` |
| 444 | 3 | 1 | 1 | `cfc_congr _` | `Paclib.Matrix.IsHermitian.cfc_congr` |
| 445 | 3 | 2 | 1 | `codisjoint_iff` | `Paclib.iSupIndep.isCompl_biSup_ne` |
| 446 | 3 | 3 | 1 | `div_eq_mul_inv` | `Paclib.List.sum_map_div` |
| 447 | 3 | 2 | 1 | `div_pos _ _` | `Paclib.sub_div_pos` |
| 448 | 3 | 1 | 1 | `dvd_zero` | `Paclib.Nat.pow_factorization_sub_factorization_add_one_dvd` |
| 449 | 3 | 3 | 1 | `eq_or_lt_of_le _` | `Paclib.Fin.update_insertNth_castSucc_succ` |
| 450 | 3 | 1 | 1 | `exists_mk_eq_leastCard _` | `Paclib.leastCard_le_iff` |
| 451 | 3 | 3 | 1 | `iff_of_false _ _` | `Paclib.Language.eq_zero_or_one` |
| 452 | 3 | 3 | 1 | `isEmpty_or_nonempty` | `Paclib.Nat.card_subtype_even_card` |
| 453 | 3 | 3 | 1 | `le_max_left` | `Paclib.le_of_max_max_le` |
| 454 | 3 | 3 | 1 | `le_max_right` | `Paclib.le_of_max_max_le` |
| 455 | 3 | 3 | 1 | `lt_asymm _` | `Paclib.Finsupp.filter_lt_add_single_add_filter_gt`, `h_apply_of_lt` |
| 456 | 3 | 3 | 1 | `lt_irrefl _` | `Paclib.Fin.exists_Icc_subset_Icc_castSucc_succ`, `hjlast` |
| 457 | 3 | 3 | 1 | `lt_min_iff` | `Paclib.le_left_of_lt_min` |
| 458 | 3 | 2 | 1 | `lt_or_ge` | `Paclib.Nat.Prime.sq_dvd_factorial_iff` |
| 459 | 3 | 3 | 1 | `lt_or_gt_of_ne _` | `Paclib.MonotoneOn.notMem_Ioc_add_one` |
| 460 | 3 | 2 | 1 | `map_add` | `Paclib.Matrix.IsHermitian.cfc_mul_eq_mul_cfc`, `h_aeval_add_mul` |
| 461 | 3 | 2 | 1 | `map_mul` | `Paclib.Finset.exists_sum_pow_ne_zero`, `h_newton` |
| 462 | 3 | 2 | 1 | `map_pow` | `Paclib.Nat.prime_of_isUnit_sub_one`, `h_pow` |
| 463 | 3 | 3 | 1 | `max_eq_left _` | `Paclib.apply_min_apply_max`, `h_inf_sup` |
| 464 | 3 | 3 | 1 | `min_eq_left _` | `Paclib.Equiv.swap_min_max`, `h_of_le` |
| 465 | 3 | 3 | 1 | `min_eq_right _` | `Paclib.apply_min_apply_max`, `h_inf_sup` |
| 466 | 3 | 3 | 1 | `mul_le_mul_of_nonneg_right _ _` | `Paclib.ExpandsOn.mono` |
| 467 | 3 | 3 | 1 | `ne_eq` | `Paclib.hammingDist_eq_sum` |
| 468 | 3 | 2 | 1 | `ofLex_toLex` | `Paclib.exists_equiv_nat_monotone_comp`, `hkey_le` |
| 469 | 3 | 3 | 1 | `pow_dvd_pow _` | `Paclib.Nat.gcd_pow_mul_pow_mul`, `h_gcd_pow_pow` |
| 470 | 3 | 3 | 1 | `sup_le _ _` | `Paclib.OrderHom.coe_nextFixed_le` |
| 471 | 3 | 3 | 1 | `two_ne_zero` | `Paclib.Real.natCast_size_pow_le`, `h_logb_two_two_mul_natCast_pow` |
| 472 | 3 | 3 | 1 | `zero_le_two` | `Paclib.Real.logb_two_rpow_div_le`, `h5` |
| 473 | 3 | 3 | 1 | `· ○` | `Paclib.Relation.Square.sup_left` |
| 474 | 3 | 3 | 1 | `induction` | `Paclib.Encodable.encode_encode_map` |
| 475 | 3 | 3 | 1 | `induction using Finset.cons_induction \| cons => … \| empty => …` | `Paclib.Finset.sum_piAntidiag_prod_choose` |
| 476 | 3 | 2 | 1 | `induction \| refl => … \| tail => …` | `Paclib.Relation.Square.reflTransGen_left` |
| 477 | 3 | 3 | 1 | `lift ○ to ○ using _; …` | `Paclib.EReal.div_pow_pos` |
| 478 | 3 | 3 | 1 | `simpa` | `Paclib.mul_inv_mul_smul` |
| 479 | 3 | 3 | 1 | `split_ifs; · …; · …` | `Paclib.Fin.castSucc_le_succAbove` |
