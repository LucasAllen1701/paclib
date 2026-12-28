# The naming tool

`#suggest_name` takes a statement and suggests Mathlib-style names for it, best first.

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
2. **Forms** (`Naming/Forms.lean`). Mathlib rarely reads out the whole statement. The tool lists the
   names that follow one of its habits: only the left side of an equation, the conclusion with `_of_`
   and the hypotheses, a name that hangs from a hypothesis (`Continuous.mul`), or a law with its own
   name (`comm`, `assoc`, `cancel_left`, `inj`, `mono`, …). A law is listed only if the statement has its shape.
3. **Rank** (`Naming/Rank.lean`, `Naming/Table.lean`). Each name gets marks: its form for a statement of
   that shape, its length, its last word, whether it repeats its namespace. Every mark has a weight, and the
   name with the largest sum comes first. The weights are those that make the names people chose most
   likely (a log-linear model). They come from 46,726 theorems of Mathlib and 838 lemmas of paclib. paclib's lemmas also
   have weights of their own, because paclib wants names that say more. Only the review check uses those.

No language model is involved. The same statement always gets the same names.

## How good it is

### Against Mathlib

Measured on theorems from Mathlib files that were kept aside: they were not used for the weights, nor looked at while writing the
rules.

| | Before 2026-12-28 | Now | Now, told the namespace |
|---|---|---|---|
| Theorems | 6,354 | 12,722 | 12,409 |
| Mathlib's name is the first suggestion | 28.8% | 32.4% | 35.2% |
| … among the first three | 38.4% | 43.2% | 45.3% |
| … among the first five | 41.3% | 46.3% | 47.4% |
| … listed at all | 43.9% | 49.0% | 49.3% |
| Words that the first suggestion shares with Mathlib's name (F1, word order ignored) | 68.9% | 71.8% | 73.1% |

A suggestion counts only if it is exactly Mathlib's name, up to primes at the end. The namespace is
compared only for names that hang from a hypothesis. A different name can still be a good one, so
these numbers understate how often a suggestion is usable.

| Conclusion (told no namespace) | Theorems | First | First five |
|---|---|---|---|
| `=` | 6,198 | 38.9% | 48.1% |
| a predicate (`IsOpen …`) | 2,808 | 27.2% | 43.3% |
| `↔` | 1,822 | 22.4% | 48.1% |
| `≤` | 542 | 29.2% | 45.8% |
| `Injective`, `Monotone`, … | 304 | 37.5% | 53.3% |
| `∃` | 258 | 6.2% | 15.1% |

The theorems are those that a person named, without deprecated names. They include the additive copies
that `to_additive` makes.

### Against the names chosen for paclib

The review check asks for the first suggestion that is free and short enough. The lemmas of #56 were not used to improve the tool. Their
names were chosen with the old tool's suggestions in view, which favours the old tool.

| 204 names of #56 | Before | Now |
|---|---|---|
| The chosen name is the first suggestion | 32% | 36% |
| … among the first five | 41% | 50% |
| Words that the first suggestion shares with the chosen name (F1) | 70% | 76% |
| The first suggestion is the chosen name, or another that will do | 94 | 134 |
| **The first suggestion has to be overruled** | **110** | **70** |

The last two rows are a judgement. Claude read each statement with the first suggestions of both tools, in random order and without
saying which tool made which, and decided by the reasons of SPEC §9.1. The four first suggestions that a last change to the tool altered were judged again. It is one
reading, and a milder one than #56 itself, which overruled the old tool 139 times.

For the 232 names of #55 that were overruled, the chosen name is now the first suggestion for 47 and among the first five for 85. Those
names were used to improve the tool, so this says less.

## What it can't do

* **Long statements.** Reading them out gives a name nobody would use. This is why `∃` does badly.
* **Names for ideas.** `Euclid_Euler` is not in the statement.
* **The namespace.**
* **Choosing which hypotheses matter.** It offers all of them, the first, the last, or none.

## The names in paclib

The rule is in SPEC §9.1 for lemmas and §6.3 for steps. Two functions in `Naming/Rank.lean` carry it out, and the review check
and the H-formalizer use them, so they always agree:

* `lemmaName?` gives a lemma the first suggestion that is not taken and has at most 40 characters. In Mathlib, 96% of names
  are that short. A name counts as taken if Mathlib has it too, because `Paclib.Nat.foo` and `Nat.foo` are easy to mix up.
* `stepName?` gives a `have` step `h_` and the first suggestion. If that has more than 30 characters, the step keeps its name.
  So does a step that says `x = y` for two variables, or one about a predicate that is itself a variable.

`lake exe paclib steps --out FILE MODULE` renames steps, and `scripts/hform/run.py` runs it as its last stage.

### When a lemma does not get the tool's name

On 2026-12-27 the rule was applied to all 367 lemmas of paclib. 110 of them kept or got another name, for these reasons:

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
