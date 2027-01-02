# Weaker assumptions on a type

A theorem may be stated for fields when its proof would work for any ring. The [generalizer](generalize.md) turns a constant such as `ℝ` into a variable. This tool is for a type that is a variable already, and
looks for weaker classes on it.

## 1. What it should do

- **For one theorem**, find the weakest classes with which the proof that is there still works, and state the theorem with them.
- **For a whole library**, list every theorem whose classes can be weaker without a new hypothesis.
- **The old statement follows from the new one**, and Lean checks it.
- **It only reports.** Whether the weaker class says something new is for a person to judge.

## 2. Using it

```lean
import Paclib.Tactic.Gen.Classes

#generalize Paclib.Matrix.rank_le_card_of_eq_zero over K
-- Field became Semifield.
```

Build it first, with `lake build Paclib.Tactic.Gen.Classes`. `#generalize` shows the result, and `generalize_decl NEW := THM over K` adds it. For the library:

```sh
python3 scripts/gen/classes.py find OUT --jobs 6             # reads the proofs: two and a half minutes
python3 scripts/gen/classes.py try OUT --jobs 9 FILES        # changes the text and compiles again: 50 minutes for 360 files
python3 scripts/gen/classes.py check                         # after changing statements: proves each old one from its new form
```

`find` is quick enough to run after every batch of new lemmas, and `try` finds more on the new files alone. One job takes about 2 GB.

## 3. How it works

**`#generalize` and `find`** (`Paclib/Tactic/Gen/Classes.lean`) work on the proof term. They treat the type variable and its classes as constants, as the generalizer does with `ℝ`, and go down from the classes that
the theorem has, one step at a time, for as long as the proof still works. So a weaker class cannot change what the statement means. They look at each theorem by itself.

**`try`** works on the text. It replaces a class in a statement or a `variable` line by a weaker one, one at a time, and asks Lean whether the file still compiles. It writes changed copies and leaves the library alone.
It can weaken a `variable` line only when all theorems of the file allow it. A person has to read what it finds:

* **It can change what a statement means.** In `(0 : K) < m / n` for natural numbers `m` and `n`, Lean divides in `ℕ` as soon as `K` has no division. The file compiled, and
  the lemma was another one. `classes.py check` proves every old statement from its new form, and it would have caught this. It cannot do so for
  `exists_isConj_of_ncard_le_sum_index`, whose new form has a hypothesis in the place of a type class. That one is proved in `OldStatements.lean`.
* **It can say nothing new.** An additive monoid with an action of a ring is a group. Changes like this in six files were left out, with a few where the new class is one that
  nobody would look for.

These cases are from the run of 2026-12-29 ([existing-tools.md](existing-tools.md) §6).

## 4. How it is tested

**In CI.** `scripts/gen/SystemExamples.lean` has one theorem whose classes can be weaker and one where they cannot.

**On cases with a known answer** (2026-12-30). We ran `find` on the 58 files as they were before the run of 2026-12-29 ([existing-tools.md](existing-tools.md) §6). Of the 78 theorems whose
statement that run changed, it finds 58. The other 20:

| Why | Theorems |
|---|---|
| The proof goes through a lemma for the stronger class. For weaker classes the same text makes Lean find another way, but `find` sees only the first | 13 |
| The proof uses another lemma of paclib that needs weaker assumptions first | 6 |
| Out of time | 1 |

It also finds two that the run changed in a `variable` line. So the gap is much smaller than it was, and not closed: `find` reads the one proof that is there, and `try` lets Lean look for the proof again.

## 5. What it can't do yet

- **It reads the one proof that is there**, and doesn't look for another one that needs less.
- **It does not see that a weaker class can say nothing new.** It reported that the outer groups in a short exact sequence need not be commutative. They are subgroups and quotients of commutative groups, so they are
  commutative anyway.
- **It does not see definitions.**
- **It can run out of time**, on 9 of 807 type variables in the last run.
- Theorems whose classes can be weaker only with a new hypothesis are not listed by `find`.

## 6. What came of it on paclib

| Date | What | Result |
|---|---|---|
| 2026-12-29 | `try`, 360 files | 80 more general lemmas, in 48 files ([existing-tools.md](existing-tools.md) §6) |
| 2026-12-30 | `find`, 707 type variables in 513 theorems | three lemmas ([existing-tools.md](existing-tools.md) §7) |
| 2026-12-30 | `find`, after the lemmas from gln, 808 type variables in 552 theorems | `MonoidHom.map_ker_of_comp_eq` ([existing-tools.md](existing-tools.md) §8) |
| 2026-12-30 | `find` again, 807 type variables in 553 theorems | None can have weaker classes. On 9, in 6 theorems, the tool ran out of its time limit, so nothing is known about those. |
