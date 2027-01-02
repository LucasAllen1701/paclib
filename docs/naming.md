# The naming tool

`#suggest_name` takes a statement and suggests Mathlib-style names for it, best first. The H-formalizer uses the tool to name steps, and the antiunifier and the review check to name lemmas.

## What it should do

- **Suggest the name that Mathlib would give**, for any statement, and say whether it is taken.
- **Give the same statement the same name every time.** This is its main point, and no language model is involved.
- **Be good enough for drafts** (agreed with the project owner, 2026-12-30). The names need not be perfect. What is still worth fixing is a name that misleads, such as one that leaves out a hypothesis
  without which the statement is false.
- **Name new lemmas, and never rename old ones by itself.** Definitions are named by hand, because the tool only reads statements.

Which lemmas get the tool's name, and for which reasons not, is a rule of the library ([SPEC §9.1](../SPEC.md#91-what-goes-in)).

## Using it

```lean
import Mathlib
import Paclib.Tactic.Naming

#suggest_name (s t : Set α) : (s ∪ t)ᶜ = sᶜ ∩ tᶜ      -- compl_union, …
#suggest_name ∀ a b : ℕ, a + b = b + a                 -- add_comm, …
#suggest_name Set.compl_union                          -- for a theorem that already has a name
```

Each suggestion says whether the name is taken, and whether the theorem that has it makes the same
statement. The second case means the lemma is already in the library.

A name like `Continuous.mul` is a full name. A name like `add_comm` is only the last part: the
namespace (`Nat`, `Set`, …) is yours to choose.

Inside a `namespace`, the tool takes that namespace into account: in `namespace Nat` a cast is read `cast`, not `natCast`.

From Lean code, `Paclib.Naming.suggest : Expr → … → MetaM (Array (Cand × Float))` gives the same list.

## How it works

1. **Words** (`Naming/Words.lean`). The statement is read aloud. Variables say nothing. Notation is
   read with the `recommended_spelling` table that Lean and Mathlib keep, so `∪` is `union`. Other
   constants are read as the last part of their name. A short list covers what those two miss. There is a
   full reading and a short one, which leaves out what Mathlib often leaves out: casts, `Finset.univ`, `setOf`, `and`.
   Membership is read element first if the set is a variable (`smul_mem` for `t • m ∈ K`), and set first otherwise (`mem_union`).
2. **Forms** (`Naming/Forms.lean`). Mathlib rarely reads out the whole statement. The tool lists the
   names that follow one of its habits: only the left side of an equation, the conclusion with `_of_`
   and the hypotheses, a name that hangs from a hypothesis (`Continuous.mul`), or a law with its own
   name (`comm`, `assoc`, `cancel_left`, `inj`, `mono`, …). A law is listed only if the statement has its shape. A statement with `∃` or `∀`
   in front gets shorter readings too: without what bounds the variable, or with only its first or last part.
3. **Rank** (`Naming/Rank.lean`, `Naming/Table.lean`). Each name gets marks: its form for a statement of
   that shape, its length, its last word, whether it repeats its namespace, how many words of each side it leaves out, and which
   kinds of hypotheses it names or leaves out. Every mark has a weight, and the
   name with the largest sum comes first. The weights are those that make the names people chose most
   likely (a log-linear model). They come from about 48,000 theorems of Mathlib and paclib's own lemmas. paclib's lemmas also
   have weights of their own, because paclib wants names that say more. Only the review check uses those.

No language model is involved. The same statement always gets the same names.

## How it is tested

**In CI.** `scripts/naming/Examples.lean` has statements with the names that the tool has to give them.

**In use.** The review check counts, for each pull request, how many lemmas did not get the tool's name. The count goes into the [second table](#how-many-names-each-batch-rewrites), so that it shows whether the tool gets better.

### Against Mathlib

Measured on theorems from Mathlib files that were kept aside: they were not used for the weights, nor looked at while writing the
rules.

| | First version | 2026-12-28 | Now (2026-12-29) | 2026-12-28, told the namespace | Now, told the namespace |
|---|---|---|---|---|---|
| Theorems | 6,354 | 12,722 | 12,722 | 12,409 | 12,409 |
| Mathlib's name is the first suggestion | 28.8% | 32.4% | 32.7% | 35.2% | 35.9% |
| … among the first three | 38.4% | 43.2% | 44.0% | 45.3% | 46.3% |
| … among the first five | 41.3% | 46.3% | 47.2% | 47.4% | 48.8% |
| … listed at all | 43.9% | 49.0% | 50.0% | 49.3% | 50.7% |
| Words that the first suggestion shares with Mathlib's name (F1, word order ignored) | 68.9% | 71.8% | 72.3% | 73.1% | 73.8% |

A suggestion counts only if it is exactly Mathlib's name, up to primes at the end. The namespace is
compared only for names that hang from a hypothesis. A different name can still be a good one, so
these numbers understate how often a suggestion is usable.

| Conclusion (told no namespace) | Theorems | First | First five |
|---|---|---|---|
| `=` | 6,198 | 39.0% | 48.6% |
| a predicate (`IsOpen …`) | 2,808 | 27.6% | 44.4% |
| `↔` | 1,822 | 23.5% | 49.9% |
| `≤` | 542 | 30.8% | 46.5% |
| `Injective`, `Monotone`, … | 304 | 38.8% | 55.6% |
| `∃` | 258 | 5.0% | 17.8% |

On 2026-12-28 the row for `∃` was 6.2% and 15.1%: Mathlib's exact name comes first a little less often, and is among the first five more often.

The theorems are those that a person named, without deprecated names. They include the additive copies
that `to_additive` makes.

### How many names each batch rewrites

This is the number to bring down: new lemmas for which the first suggestion that is free and short enough was not used. The review check prints it.

| Pull request | New lemmas | Named by hand | Share | Tool |
|---|---|---|---|---|
| #50, all lemmas so far | 367 | 110 | 30% | first version |
| #55, Tau Ceti and abc-lean | 378 | 232 | 61% | first version |
| #56, Tau Ceti: `Fin`, `Nat`, `Finsupp` | 205 | 139 | 68% | first version |
| **#67, Stacks, first batch** | **53** | **28** | **53%** | 2026-12-28; **the starting point for the changes of 2026-12-29** |
| CFSG, first batch | 52 | 31 | 60% | 2026-12-29; the first batch that this version had not seen |
| gln, first batch | 39 | 27 | 69% | 2026-12-29 |

Small batches are left out: 13 of 24 in #61, 3 of 3 in #63, 7 of 9 in #68, 6 of 8 in the third run of the existing tools. So is #53, with 75, whose report does not say how many lemmas were new.
The share also depends on the mathematics: long statements with `∃` are harder than equations.

So the CFSG batch does not show the gain that the comparison below measured for the lemmas of #67. The reasons for its 31 names:

| Reason | Names |
|---|---|
| Without its hypothesis the name reads as something false (`isSubnormal_sup`, `comap_iSup`) | 14 |
| It says too little (`exists_isConj`, `sup_stabilizer`) | 9 |
| It reads the commutator `⁅H, K⁆` as `lie`, which is Mathlib's word for the bracket of a Lie algebra | 4 |
| It reads a coercion that Lean inserted (`mul_coe_stabilizer`, and twice `centralizer_coe_…`, see below) | 3 |
| Its words are in another order than Mathlib's (`modEq_card_one`) | 1 |

The third is a general cause that the tool can be taught. The first is still the main one.

**Two of the 31 were wrong.** Mathlib has `Subalgebra.centralizer_coe_sup` and `Subalgebra.centralizer_coe_iSup`, so the tool's names for the same statements about
subgroups are Mathlib's. The lemmas have those names now, and 29 of the 52 (56%) really had to be overruled. A coercion between `centralizer` and `⊔` is therefore not a fault of the tool.

**The 27 names of the gln batch** are on indices of subgroups and on commutative diagrams of groups:

| Reason | Names |
|---|---|
| Without its hypothesis the name reads as something false (`map_ker`, `comap_range`, `Subgroup.fg`) | 9 |
| Two or three lemmas of the batch get the same name (`range_le_ker`, `relIndex_range_ker_dvd`) | 7 |
| It describes another statement (`relIndex_congr` for an equation between products of indices, `le_symm`) | 5 |
| It says too little (`index_range`, `Commute.sum`) | 4 |
| Mathlib uses other words (`natCard` where the lemmas next to it say `card`), or a word is missing | 2 |

The third is new. `relIndex_congr` came first for four theorems on short exact sequences, which have up to ten hypotheses. A name for such a theorem has to come from what the hypotheses say together (`of_exact`), and the
tool reads them one by one.

### The changes of 2026-12-29

The 28 names of #67 showed general causes, and each was changed for all statements:

| Cause | Before | Now |
|---|---|---|
| Membership in a variable was read set first | `exists_mem_forall_mem_smul` | `exists_mem_forall_smul_mem` |
| `∃` was read whole or cut at a fixed place, and type classes inside a `∀` were read as hypotheses | `exists_mem_mem_sub` | `exists_sub_mem_span_image_eq_top` |
| Nothing told the tool which hypotheses a name leaves out | `span_eq_top` | `span_eq_top_of_isNilpotent` |
| The namespace was said twice | `PrimeSpectrum.preconnectedSpace_primeSpectrum_iff` | `PrimeSpectrum.preconnectedSpace_iff` is listed too |
| Mathlib now has other words | `nnnorm`, `enorm`, `real`, `Fin.coe_…` | `nnNorm`, `eNorm`, `measureReal`, `Fin.val_…` |
| A type class was never named | `finite` | `finite_of_finite` is listed too, if there is no other hypothesis |

How many first suggestions have to be overruled:

| Lemmas | Before | Now |
|---|---|---|
| The batch of #67, with weights learned without it | 27 of 52 | 18 of 52 |
| 100 lemmas of Tau Ceti that paclib does not have | 21 | 17 |
| 250 others; only the 50 with two different suggestions were read | 20 of the 50 | 15 of the 50 |

The first row leaves out the additive form. The gain is largest for statements with `∃` and `∈`, which the batch of #67 has many of. Most other lemmas keep the
first suggestion they had: 200 of the 250. In that sample 14 names got better and 9 got worse, so there the gain is small and could be chance.

The rows are a judgement by Claude, by the reasons of SPEC §9.1. The two suggestions were shown in random order and without saying which tool made which. For #67
this did not hide much, because the chosen names and the old suggestions had been read before. The rules were also written with them in view, so that row flatters the new tool. The 100 lemmas were read one small change before the last version, which that reading led to.

Two ideas did not help and are not in the tool: counting how many theorems of Mathlib already begin with a name, to see that it says too little, and giving more weight to the names that were chosen by hand.

### Against the names chosen for #56

This compares the first version with the tool of 2026-12-28. The review check asks for the first suggestion that is free and short enough. The lemmas of #56 had not been used to improve the tool. Their
names were chosen with the old tool's suggestions in view, which favours the old tool.

| 204 names of #56 | First version | 2026-12-28 |
|---|---|---|
| The chosen name is the first suggestion | 32% | 36% |
| … among the first five | 41% | 50% |
| Words that the first suggestion shares with the chosen name (F1) | 70% | 76% |
| The first suggestion is the chosen name, or another that will do | 94 | 134 |
| **The first suggestion has to be overruled** | **110** | **70** |

The last two rows are a judgement. Claude read each statement with the first suggestions of both tools, in random order and without
saying which tool made which, and decided by the reasons of SPEC §9.1. The four first suggestions that a last change to the tool altered were judged again. It is one
reading, and a milder one than #56 itself, which overruled the old tool 139 times.

For the 232 names of #55 that were overruled, the chosen name was then the first suggestion for 47 and among the first five for 85. Those
names were used to improve the tool, so this says less.

## What it can't do yet

* **Long statements.** Reading them out gives a name nobody would use. This is why `∃` still does badly.
* **Names for ideas.** `Euclid_Euler` is not in the statement.
* **The namespace.**
* **Choosing which hypotheses matter.** It offers all of them, the first, the last, the middle one, two next to each other, or none, and has learned which kinds of hypotheses
  names tend to mention. It does not know when a name is false without its hypothesis. This is now the main reason why a name is rewritten.
* **Names that say too little.** `isLocalRing_iff` does not say which of several criteria the lemma is.

## The names in paclib

The rule is in [SPEC §9.1](../SPEC.md#91-what-goes-in) for lemmas and [§6.3](../SPEC.md#63-details) for steps. Two functions in `Naming/Rank.lean` carry it out, and the review check
and the H-formalizer use them, so they always agree:

* `lemmaName?` gives a lemma the first suggestion that is not taken and has at most 40 characters. In Mathlib, 96% of names
  are that short. A name counts as taken if Mathlib has it too, because `Paclib.Nat.foo` and `Nat.foo` are easy to mix up.
* `stepName?` gives a `have` step `h_` and the first suggestion. If that has more than 30 characters, the step keeps its name.
  So does a step that says `x = y` for two variables, or one about a predicate that is itself a variable.

`lake exe paclib steps --out FILE MODULE` renames steps, and `scripts/hform/run.py` runs it as its last stage.

### When a lemma does not get the tool's name

On 2026-12-27 the rule was applied to all 367 lemmas of paclib. 167 were renamed, at 329 places. 110 of them kept or got another name, for these reasons:

| Reason | Lemmas |
|---|---|
| The name reads as a different statement, or a false one | 39 |
| It says too little (`pos`, `exists_and`) | 28 |
| It reads something Lean inserted, such as a coercion (`subtype_mem`, `ofLp`, `ofNat`) | 9 |
| Its words are in another order than Mathlib's (`sum_one_map`, `dotProduct_star`) | 7 |
| It stops before the bound, which is the point of the lemma | 7 |
| Without its hypothesis it reads as something false | 7 |
| It leaves out that the statement is an `↔` | 5 |
| It says `_def`, and the statement is not a definition | 4 |
| It says `inf` or `sup` for `min` or `max` | 3 |
| It has no suggestion that is short enough and not taken | 1 |

On 2026-12-28 the tool was changed for five of these reasons, with the 232 names that were overruled in #55 as examples:

* The elements of a set or subspace, `↥S`, are read as `S`: `finrank_map`, not `finrank_subtype_mem_map`.
* In a linear order, `min` and `max` are read as such.
* `_def` is offered only if the statement holds by definition.
* `symm`, `trans`, `mono`, `congr`, `ext`, `refl` and `cancel` are offered only if the statement has that shape.
* The weights learned that paclib's names say `iff`, and mostly name the hypothesis that matters. The second still goes wrong often.

What remains is mostly names that leave out a hypothesis or a side of the statement.

## Running the measurement again

```
pip install numpy scipy
lake build paclib Lemmas
mkdir -p data/naming
eval="lake env .lake/build/bin/paclib name-eval"
for k in 0 1; do $eval --every 8 --from $k --out data/naming/$k.jsonl Mathlib; done
for k in 4 5; do $eval --space --every 8 --from $k --out data/naming/$k.jsonl Mathlib; done
$eval --root Paclib --out data/naming/paclib.jsonl $(python3 scripts/naming/rank.py modules)
python3 scripts/naming/rank.py learn data/naming/*.jsonl     # writes Naming/Table.lean
python3 scripts/naming/rank.py test data/naming/*.jsonl      # the first table above
python3 scripts/naming/rank.py paclib data/naming/paclib.jsonl
```

After `learn`, build and run `name-eval` again before `test`, because the order of the suggestions is
decided when `name-eval` runs. The marks are computed in Lean and in Python; `rank.py check` compares the two.
One run of `name-eval` over an eighth of Mathlib takes about half a minute and holds all of Mathlib in memory, so run at most two at once. `scripts/naming/Examples.lean` holds the examples that CI checks.
