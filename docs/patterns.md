# Patterns: shapes that recur in proofs

[SPEC §3](../SPEC.md#3-vocabulary) calls the way a goal is proved from facts, whatever the facts are, a *pattern*. This page is about the first step (2026-12-28): a
search that lists the shapes that come up most in paclib's proofs. It writes no tactics and no lemmas. The question was what patterns should
become: tactics, lemmas, or a catalogue. Everything that recurs is listed. The readings are Claude's, and nothing was left out because of them.

## 1. What it should do

List every shape that recurs in the proofs of a library, with the number of theorems and files and an example, so that a person can see how the library proves things. Nothing that recurs is left out, and no proof is changed.

**Settled with the project owner (2026-12-28): patterns are a catalogue.** Claude agrees, and adds that a shape which turns out to state a fact becomes a lemma, like the three in §7.

## 2. Using it

```sh
lake build Lemmas paclib
python3 scripts/patterns/run.py read --out /tmp/paclib.jsonl --exclude Paclib/Tactic Paclib
python3 scripts/patterns/run.py list --full docs/patterns-list.md /tmp/paclib.jsonl
python3 scripts/patterns/run.py list --files 5 /tmp/paclib.jsonl   # only what is in five files or more
```

Reading the library takes three minutes on four cores, and the list a few seconds. `list` takes several files at once and counts them together, so a second library can be added. The files to
read may be anywhere, as long as this project's Mathlib has what they import.

## 3. How it works

`lake exe paclib patterns` (`Paclib/Tactic/Patterns.lean`) checks a file again and writes each proof as a tree. `scripts/patterns/mine.py` finds the shapes, and
`scripts/patterns/run.py` runs both and prints the lists.

- **Which proofs.** What comes after `show`, or the whole proof if there are no steps, and the proof of every step.
- **A fact with a name is a blank.** That is a hypothesis, a step, a part `h.1` of one, or one applied to things with names. So is any other proof, if the
  proofs differ there. The objects that a lemma is given are left out.
- **Names.** A lemma keeps its name, and an alias counts as the lemma that it stands for. `h.trans h'` for `≤` is `le_trans _ _`.
- **The same step in tactics and in terms is the same.** `constructor` with two bullets is `⟨_, _⟩`, `refine f ?_` followed by a tactic is `f (by …)`, and `by_cases` is `if h : p then … else …`.
- **A shape is as detailed as it can be** without losing a theorem, and it may be any part of a proof. A theorem counts once for each shape.
- **What is not compared.** How many variables a `fun` names, and which lemmas a `rw` or `simp` has. `--exact` compares both.

## 4. How it is tested

`python3 scripts/patterns/test.py` checks the search on small examples, and CI runs it. The readings in §6 and §7 are Claude's, and there was no bar.

## 5. What it can't do yet

Proofs that say the same with different lemmas are not matched, such as `Or.elim` and `rcases`, or `le_antisymm` for numbers and `Finset.Subset.antisymm`. The table of moves
puts such lemmas together by their names, with a list written by hand. A shape does not say when two blanks are the same fact. Two shapes can look alike when `⟨_, _⟩` builds different
things in them. The case studies are not counted.

paclib is small, and its proofs are short because its lemmas were chosen to be small. Tau Ceti or Mathlib may have longer shapes that recur.

## 6. What came up (2026-12-28)

**In short.** The 56 shapes that are in ten files or more have at most three moves, and all but one
(`Finset.sum_congr`) are Lean's own ways to put facts together. Of the 19 shapes with five moves or more, 12 are in one or two files. A few of the shapes were
lemmas that paclib did not have. One group looked like a tactic, taking an existence apart to build another, but a test speaks against it (§7).

| | |
|---|---|
| Theorems, in 322 files | 1,065 |
| Proofs of the goal that come after steps, below the `show` | 443 |
| Proofs without steps | 622 |
| Proofs of steps | 1,335 |
| Shapes in at least 3 theorems | 977 |
| … with two moves or more | 498 |
| … of these, only tactics, logic and order | 409 |
| … of these, with a lemma about something, such as `Finset.sum_congr` | 89 |

A *move* is one tactic, one lemma or one constructor such as `⟨_, _⟩`. **All 977 are in [patterns-list.md](patterns-list.md)**, each with an example.

In a shape, `_` is any fact, however it is proved, and `○` is an object, such as the witness of an existence. `…` is the rest of a proof, or a list of lemmas.
Alternative ways to write one step count as the same: `intro h` is `fun h ↦ _`, and `h.trans h'` is `Eq.trans _ _` (§3).

### What comes after `show`

The first move of the 443 proofs, by kind. The third column counts the proofs that are finished after that one move, with a step or a hypothesis in every place.

| | Proofs | Nothing else but named facts | Such as |
|---|---|---|---|
| Rewrite | 69 | 23 | `rw […]`, `h ▸ _`, `congrArg f _` |
| Split into cases | 66 | 16 | `by_cases`, `rcases _ with h \| h` |
| Build a pair, an equivalence or an existence | 58 | 7 | `⟨_, _⟩`, `⟨x, _⟩` |
| Induction | 55 | 47 | `induction n with …` |
| Apply another lemma | 44 | 5 |  |
| Take a pair or an existence apart | 44 | 1 | `obtain ⟨x, h⟩ := _` |
| Check at every point | 27 | 2 | `ext x`, `funext fun x ↦ _` |
| Simplify | 22 | 3 | `simp`, `simpa using _`, `ring` |
| Chain two relations | 12 | 0 | `h.trans _`, `lt_of_le_of_lt _ _`, `calc` |
| Close by a decision procedure | 9 | 9 | `omega`, `linarith` |
| Use an equivalence | 8 | 0 | `foo.1 _`, `foo.2 _` |
| Introduce variables and hypotheses | 8 | 0 | `fun h ↦ _` |
| Two inequalities or inclusions | 7 | 0 | `le_antisymm _ _` |
| Argue by contradiction | 6 | 1 | `by_contra h` |
| Another tactic | 5 | 0 |  |
| Turn a relation round | 2 | 0 | `h.symm` |
| Give a step as it is | 1 | 1 |  |
| All | 443 | 115 | |

- **Induction is the clearest case of a pattern.** In 47 of 55, the proof is only the induction, with one fact for each case. This is partly the rule of H-form
  (SPEC §6.1, step 2), which makes every case a step. What differs is the principle: lists, numbers, multisets, finite sets, polynomials.
- **160 of the 443 have a shape that is also the whole proof of something in another theorem.** For 71 of them, that shape has two moves or more. The
  other 283 are the only ones of their kind.

### Every move, anywhere in a proof

| | Theorems | Files |
|---|---|---|
| Rewrite, `rw […]`, `h ▸ _`, `congrArg f _` | 483 | 225 |
| Simplify, `simp`, `simpa using _`, `ring` | 464 | 207 |
| Introduce variables and hypotheses, `fun h ↦ _` | 459 | 207 |
| Use an equivalence, `foo.1 _`, `foo.2 _` | 318 | 165 |
| Build a pair, an equivalence or an existence, `⟨_, _⟩`, `⟨x, _⟩` | 280 | 140 |
| Chain two relations, `h.trans _`, `lt_of_le_of_lt _ _`, `calc` | 242 | 133 |
| Take a pair or an existence apart, `obtain ⟨x, h⟩ := _` | 220 | 119 |
| Split into cases, `by_cases`, `rcases _ with h \| h` | 182 | 103 |
| Turn a relation round, `h.symm` | 150 | 95 |
| Check at every point, `ext x`, `funext fun x ↦ _` | 131 | 77 |
| Close by a decision procedure, `omega`, `linarith` | 128 | 76 |
| Induction, `induction n with …` | 82 | 55 |
| Argue by contradiction, `by_contra h` | 65 | 52 |
| Two inequalities or inclusions, `le_antisymm _ _` | 26 | 22 |

### Shapes of tactics, logic and order

Sorted by the number of moves that the proofs would lose if one lemma or tactic stood for the shape. A shape that is nearly the same as one
above it is left out here, but not in the full list.

| | Theorems | Files | Moves | Shape | For example | Reading |
|---|---|---|---|---|---|---|
| 1 | 110 | 61 | 2 | `⟨○, _, _⟩` | `Paclib.ReducibleBy.refl` | Catalogue: a witness with two facts |
| 2 | 62 | 51 | 2 | `fun … ↦ _ _` | `Paclib.Function.ne_of_not_exists_eq` | Catalogue: use a hypothesis |
| 3 | 31 | 21 | 3 | `obtain ⟨_, _⟩ := _; exact ⟨○, _, _⟩` | `Paclib.Finpartition.bind_le` | Catalogue: carry a witness over (§7) |
| 4 | 30 | 23 | 3 | `⟨fun … ↦ _, fun … ↦ _⟩` | `Paclib.Pairwise.disjoint_iff_ne` | Catalogue: both directions |
| 5 | 20 | 15 | 3 | `fun … ↦ ⟨○, _, _⟩` | `Paclib.reducibleBy_eq_true_iff` | Catalogue: as 1 |
| 6 | 38 | 26 | 2 | `⟨_, fun … ↦ _⟩` | `Paclib.ReducibleBy.refl` | Catalogue |
| 7 | 37 | 31 | 2 | `Iff.mpr _ (fun … ↦ _)` | `Paclib.leastCard_le_leastCard` | Catalogue: rewrite the goal by an equivalence, then prove it at every point |
| 8 | 37 | 27 | 2 | `Iff.mpr _ ⟨_, _⟩` | `Paclib.Finset.notMem_union_of_notMem_of_notMem` | Catalogue: the same, then prove both parts |
| 9 | 18 | 12 | 3 | `⟨○, _, _, _⟩` | `Paclib.StrictMono.exists_strictMono_nat_extension` | Catalogue: as 1 |
| 10 | 17 | 11 | 3 | `⟨○, _, fun … ↦ _⟩` | `Paclib.ReducibleBy.refl` | Catalogue: as 1 |
| 11 | 11 | 9 | 4 | `obtain ⟨_, _⟩ := _; obtain ⟨_, _⟩ := _; exact ⟨○, _, _⟩` | `Paclib.Relation.Square.comp_left` | Catalogue: as 3, with two witnesses |
| 12 | 30 | 15 | 2 | `funext (fun … ↦ _)` | `Paclib.Fin.append_comp_swap_castAdd` | Catalogue: equal at every point |
| 13 | 14 | 11 | 3 | `⟨○, _, rfl⟩` | `Paclib.StraightLine.straightLine_one` | Catalogue: the witness is defined to fit |
| 14 | 9 | 7 | 4 | `⟨fun … ↦ ⟨_, _⟩, fun … ↦ _⟩` | `Paclib.martingale_iff` | Catalogue: both directions |
| 15 | 13 | 10 | 3 | `⟨○, ○, _, _⟩` | `Paclib.StrictMono.exists_strictMono_nat_extension` | Catalogue: as 1, two witnesses |
| 16 | 24 | 20 | 2 | `fun … ↦ Iff.mpr _ _` | `Paclib.Fin.orderSucc_eq_self_of_not_lt` | Catalogue |
| 17 | 12 | 8 | 3 | `fun ⟨_, _⟩ ↦ ⟨○, _, _⟩` | `Paclib.Relation.comp_mono` | Catalogue: as 3, written as a term |
| 18 | 8 | 6 | 4 | `⟨○, _, ○, _, _⟩` | `Paclib.Relation.Square.comp_left` | Catalogue: as 3, one existence inside another |
| 19 | 23 | 18 | 2 | `fun … ↦ by rw […]` | `Paclib.Nat.cast_eq_zero_iff_of_subsingleton_addUnits` | Catalogue |
| 20 | 22 | 19 | 2 | `⟨_, fun ⟨_, _⟩ ↦ _⟩` | `Paclib.Matrix.le_rank_iff_exists_submatrix_det_ne_zero` | Catalogue: both directions |

### Shapes with a lemma about something

| | Theorems | Files | Moves | Shape | For example | Reading |
|---|---|---|---|---|---|---|
| 1 | 13 | 12 | 3 | `Finset.sum_congr rfl (fun … ↦ _)` | `Paclib.Fintype.sum_sum_eq_two_nsmul_sum_sym2` | Lemma that exists. The widest shape with a lemma in it: compare two sums term by term |
| 2 | 4 | 1 | 6 | `Language.IsRegular.of_finite_range_leftQuotient (Set.Finite.subset _ (Iff.mpr Set.range_subset_iff (fun … ↦ ⟨○, _⟩)))` | `Paclib.Language.IsRegular.preimage` | **Lemma**, in one file: see below |
| 3 | 6 | 6 | 4 | `rw […]; exact Finset.sum_congr rfl (fun … ↦ _)` | `Paclib.MvPolynomial.IsHomogeneous.aeval_div` | As 1, after a rewrite |
| 4 | 8 | 6 | 3 | `Iff.mpr Finset.mem_filter ⟨_, _⟩` | `Paclib.Finset.exists_right_gap` | Catalogue: how to be in a filtered set |
| 5 | 7 | 6 | 3 | `And.right (Iff.mp Finset.mem_filter _)` | `Paclib.Finpartition.biUnion_filter_subset_eq_of_le` | Exists for `Multiset`, which Lean accepts for `Finset` too |
| 6 | 11 | 6 | 2 | `Iff.mpr Set.range_subset_iff _` | `Paclib.Fin.range_comp_succAbove_of_eq` | **Lemma**, part of 2 |
| 7 | 5 | 4 | 3 | `Finset.prod_congr rfl (fun … ↦ _)` | `Paclib.Fintype.card_filter_forall_eq_piFinset` | As 1, for products |
| 8 | 5 | 1 | 3 | `funext (fun … ↦ Fin.addCases _ _)` | `Paclib.Fin.append_comp_swap_castAdd` | **Lemma**, in one file: see below |
| 9 | 3 | 3 | 4 | `Finset.sum_congr rfl (fun … ↦ by rw […])` | `Paclib.Nat.factorization_prod_pow_apply` | As 1 |
| 10 | 3 | 3 | 4 | `Finset.sum_congr rfl (fun … ↦ by rw […]; …)` | `Paclib.MvPolynomial.IsHomogeneous.aeval_div` | As 1 |
| 11 | 8 | 2 | 2 | `Language.ext (fun … ↦ _)` | `Paclib.Language.sub_one_mul_self` | Catalogue: equal languages have the same words |
| 12 | 8 | 7 | 2 | `Set.Finite.subset _ (fun … ↦ _)` | `Paclib.Set.Infinite.exists_infinite_inter_preimage` | Lemma that exists: part of a finite set |
| 13 | 7 | 6 | 2 | `cases Nat.eq_zero_or_pos; · …; · …` | `Paclib.Set.ncard_preimage_div_const` | Catalogue: zero or positive |
| 14 | 7 | 6 | 2 | `Iff.mpr Nat.cast_pos _` | `Paclib.Nat.natCast_factorial_pos` | Lemma that exists |
| 15 | 7 | 2 | 2 | `Iff.mpr Nat.size_le _` | `Paclib.Nat.size_le_self` | Lemma that exists |
| 16 | 6 | 5 | 2 | `Filter.Eventually.mono _ (fun … ↦ _)` | `Paclib.Nat.eventually_mul_pow_le_pow` | Lemma that exists |
| 17 | 3 | 3 | 3 | `And.left (Iff.mp Finset.mem_filter _)` | `Paclib.Finpartition.card_filter_eq_card_parts` | Lemma that exists, `Finset.mem_of_mem_filter` |
| 18 | 3 | 2 | 3 | `And.left (Iff.mp List.append_eq_nil_iff _)` | `Paclib.Language.leftQuotient_kstar`, `h_exists_nil` | Catalogue |
| 19 | 3 | 3 | 3 | `Eq.symm (Finset.sum_subset _ (fun … ↦ _))` | `Paclib.Nat.sub_one_mul_sum_div_pow_succ_eq_sub_sum_digits`, `h_sum` | Lemma that exists |
| 20 | 3 | 3 | 3 | `Fin.addCases (fun … ↦ _) (fun … ↦ _)` | `Paclib.Fin.comp_append` | Catalogue: as 8, for facts that hold on each half |

### Lemmas that follow each other in a `rw`

Only four pairs are in three theorems or more, and no longer run is. How a goal is rewritten hardly ever repeats.

| Theorems | Files | Lemmas |
|---|---|---|
| 5 | 1 | `Fin.append_left, Fin.append_left` |
| 5 | 1 | `Fin.append_right, Fin.append_right` |
| 3 | 2 | `Nat.card_congr, Nat.card_eq_fintype_card` |
| 3 | 2 | `mul_comm, pow_mul` |

## 7. Claude's reading

**Catalogue.** Of the 498 shapes with two moves or more, 409 have no lemma about a subject in them. Lean already has a short way to write each of their moves, so a new
name would save little. Only six shapes have four moves or more and are in five files or more: four of them build an existence, one proves an equivalence in both
directions, and one is a rewrite followed by `Finset.sum_congr`.

**Probably not a tactic: carry a witness over.** `obtain ⟨x, h⟩ := _` followed by `exact ⟨○, …⟩` takes an existence apart and builds another. With one fact for the new witness it is in
46 theorems, and with two in 31 (rows 3, 11, 17 and 18). Mathlib's `Exists.imp` does this when the witness stays the same, and 12 theorems use it.

Lean's automation was tried in place of the 45 such proofs that are written with `obtain` and `exact` and go from one existence to another:

| | Proved, of 45 |
|---|---|
| `grind` or `aesop`, with nothing added | 3 |
| … or with the lemmas that the proof uses, which `simp_all` was given too | 6 |

When only logic is needed, both prove it: they did so in five small examples made for this, such as from `∃ x, p x` and `∀ x, p x → q (f x)` to `∃ y, q y`. In the library, the new witness is mostly an object that has to be thought of,
or its facts need lemmas. A tactic would have to be told both, so it would save only the word `obtain`.

**Lemmas.** These recur, and `exact?` finds no single theorem of Mathlib for them:

| Lemma | Where it was written out |
|---|---|
| `Set.Finite.range_of_forall_mem`: if `s` is finite and every `f i` is in `s`, then the range of `f` is finite | 7 theorems, in `Computability/MyhillNerode` and `GroupTheory/GroupAction/Quotient` |
| `Language.IsRegular.of_forall_leftQuotient_mem`: if every left quotient of `L` is in one finite set, then `L` is regular | 6 of these 7 |
| `Fin.funext_castAdd_natAdd`: two functions on `Fin (m + n)` are equal if they agree on both halves | 5 theorems, in `Data/Fin/Tuple/Basic` |

All three have proofs of one line. They are in the library since 2026-12-28, and those 12 proofs use them. The counts on this page are from before that.

**A lemma that paclib has and does not use.** Two proofs write `Nat.cast_pos.2 k.factorial_pos` (in `Real.logb_two_natCast_add_two_pow_le` and
`Real.exists_add_two_pow_le_mul_two_rpow`), which is `Paclib.Nat.natCast_factorial_pos`.
