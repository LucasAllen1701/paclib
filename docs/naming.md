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

From Lean code, `Paclib.Naming.suggest : Expr → MetaM (Array (Cand × Float))` gives the same list.

## How it works

1. **Words** (`Naming/Words.lean`). The statement is read aloud. Variables say nothing. Notation is
   read with the `recommended_spelling` table that Lean and Mathlib keep, so `∪` is `union`. Other
   constants are read as the last part of their name. A short list covers what those two miss.
2. **Forms** (`Naming/Forms.lean`). Mathlib rarely reads out the whole statement. The tool lists the
   names that follow one of its habits: only the left side of an equation, the conclusion with `_of_`
   and the hypotheses, a name that hangs from a hypothesis (`Continuous.mul`), or a law with its own
   name (`comm`, `assoc`, `cancel_left`, `inj`, `mono`, …).
3. **Rank** (`Naming/Rank.lean`, `Naming/Table.lean`). The forms are put in the order of how often
   Mathlib uses them for a statement of that shape. The counts come from 97,537 Mathlib theorems.

No language model is involved. The same statement always gets the same names.

## How good it is

Measured once on 25,585 theorems from Mathlib files that were kept aside: they were not used for the
counts, nor looked at while writing the rules.

| | Theorems |
|---|---|
| Mathlib's name is the first suggestion | 29.0% |
| … among the first three | 38.8% |
| … among the first five | 41.8% |
| … listed at all | 44.1% |

The first suggestion shares 69% of its words with Mathlib's name (F1, word order ignored).

A suggestion counts only if it is exactly Mathlib's name, up to primes at the end. The namespace is
compared only for names that hang from a hypothesis. A different name can still be a good one, so
these numbers understate how often a suggestion is usable; that was not measured.

| Conclusion | Theorems | First | First five |
|---|---|---|---|
| `=` | 12,467 | 35.9% | 44.0% |
| a predicate (`IsOpen …`) | 5,578 | 23.1% | 38.0% |
| `↔` | 3,629 | 20.6% | 44.6% |
| `≤` | 1,162 | 24.0% | 41.3% |
| `Injective`, `Monotone`, … | 622 | 34.7% | 55.1% |
| `∃` | 512 | 3.1% | 7.6% |

The sample is half of the Mathlib theorems that a person named. It includes the additive copies
that `to_additive` makes.

## What it can't do

* **Long statements.** Reading them out gives a name nobody would use. This is why `∃` does badly.
* **Names for ideas.** `Euclid_Euler` is not in the statement.
* **The namespace.**
* **Choosing which hypotheses matter.** It offers all of them, the first, the last, or none.

## Running the measurement again

```
lake build paclib
mkdir -p data/naming
for k in 0 1 2 3; do
  lake env .lake/build/bin/paclib name-eval --every 8 --from $k --out data/naming/$k.jsonl Mathlib &
done; wait
python3 scripts/naming/rank.py learn data/naming/*.jsonl    # writes Naming/Table.lean
python3 scripts/naming/rank.py test data/naming/*.jsonl     # the tables above
```

After `learn`, build and run `name-eval` again before `test`, because the order of the suggestions is
decided when `name-eval` runs. `scripts/naming/Examples.lean` holds the examples that CI checks.
