# The tools of paclib

This page has every tool of paclib: what it does, with a small example of before and after, and how to run it. All examples are real output, shortened where there is a `…`. To see how the tools work together on one theorem, read
[ABOUT.md](ABOUT.md) first.

| Tool | What it does | State |
|---|---|---|
| [H-formalizer](#h-formalizer) | Puts proofs into H-form | works, finishes 80 to 90% of proofs |
| [Antiunifier](#antiunifier) | Finds facts that are proved more than once | works for facts that are equal up to names |
| [Join](#join) | Looks for one lemma for facts that differ in a constant or a type | runs, but finds few lemmas |
| [Repeats inside one proof](#repeats-inside-one-proof) | Finds facts that one proof proves twice, and halves that mirror each other | runs, but misses most repeats |
| [Repeats into lemmas](#repeats-into-lemmas) | Writes the lemmas and the calls for what the last three find | works, but a person has to choose which lemmas to keep |
| [Generalizer](#generalizer) | Turns constants into variables, in lemmas and definitions | works, still being developed |
| [Search for weaker assumptions](#search-for-weaker-assumptions) | Finds assumptions that are stronger than needed | works, still being developed |
| [Bundle search](#bundle-search) | Finds assumptions that always come together | works, still being developed |
| [Patterns census](#patterns-census) | Lists the moves that come up most in proofs | works |
| [Naming tool](#naming-tool) | Suggests names in the style of Mathlib | works, good enough for a first draft |
| [Review check](#review-check) | Checks what is added to the library | works |
| [Graph](#graph) | Draws which result uses which | works |
| [Translator into English](#translator-into-english) | Writes statements and proofs in English | works, still being developed |

Two more are [planned](#not-started-yet). None of the tools asks a language model anything, so the same input always gives the same result.

## Before you start

You need [elan](https://github.com/leanprover/elan), which installs the right version of Lean by itself, and Python 3.11 or later. Then, once:

```sh
git clone https://github.com/LucasAllen1701/paclib
cd paclib
lake exe cache get             # downloads Mathlib, already compiled
lake build Lemmas paclib       # builds the library and the tools, about 6 minutes with four cores
```

Run all commands on this page from the folder `paclib`. There are two kinds of tools:

- **Scripts**, such as `python3 scripts/hform/run.py FILE`. You run them in a terminal, and most tell you more with `--help`.
- **Commands inside Lean**, such as `#suggest_name …`. You write them in a Lean file, and the answer appears where your editor shows Lean's messages. Without an editor, save the file and run `lake env lean FILE.lean`.

Lean needs memory. 16 GB is comfortable.

## Tools that rewrite proofs

### H-formalizer

Turns a proof into a flat list of facts, followed by the conclusion. [ABOUT.md](ABOUT.md#h-form) explains this shape.

```lean
-- before
theorem even_mul_succ (n : ℕ) : Even (n * (n + 1)) := by
  rcases Nat.even_or_odd n with h | h
  · exact h.mul_right _
  · have h2 : Even (n + 1) := by
      obtain ⟨k, hk⟩ := h
      exact ⟨k + 1, by omega⟩
    exact h2.mul_left _

-- after
theorem even_mul_succ (n : ℕ) : Even (n * (n + 1)) := by
  have h_even_add_one_of_odd (h : Odd n) : Even (n + 1) := by
    obtain ⟨k, hk⟩ := h
    exact ⟨k + 1, by omega⟩
  have h_of_odd (h : Odd n) : Even (n * (n + 1)) := (h_even_add_one_of_odd h).mul_left _
  show Even (n * (n + 1))
  rcases Nat.even_or_odd n with h | h
  · exact h.mul_right _
  · exact h_of_odd h
```

The fact "if n is odd, then n + 1 is even" was inside the second case. Now it stands by itself and says what it assumes.

**How to use it.** Give it files or folders. It changes them in place, so save a copy or commit first.

```sh
python3 scripts/hform/run.py --check MyFile.lean     # only list the proofs that are not in H-form
python3 scripts/hform/run.py MyFile.lean             # rewrite them
```

It keeps a new proof only if the whole file still compiles, and it checks that no statement has changed. At the end it lists the proofs that it couldn't finish, with the reason.

**Good to know.** If it says that it used too much memory, import only what the file needs, or allow more with `PACLIB_HF_MEM_KB=11000000` in front of the command. The result is correct but can be longer than needed, so read it and
shorten it where you can. For the proofs that it can't finish there is a [skill for Claude](docs/skills/h-form/SKILL.md).

More: [docs/h-formalizer.md](docs/h-formalizer.md).

### Antiunifier

Finds facts that are the same up to the names of their variables, in theorems and in the steps of proofs, in one file or in many.

*Before:* a file from Terence Tao's *Analysis I* companion with three theorems, put into H-form. *After:* a list of the facts that are proved more than once, with the places. One of them:

```text
∀ {z : ℝ}, ↑⌊z⌋₊ ≤ z → 2 * ⌊z⌋₊ ≤ ⌊2 * z⌋₊
    Floor step floor_two_mul_odd_ge
    Floor step floor_two_mul_eq_of_mod_eq
    Floor step floor_two_mul_eq_of_mod_eq
```

So this fact is a step in one theorem and a step in another, there even twice. It was made into a lemma, and the proof of the last theorem went from 36 lines to 6 ([the whole story](ABOUT.md#one-theorem-from-start-to-finish)).

**How to use it.** Three commands: read the files, match, and show the result. Here for one folder of paclib, which takes about a minute:

```sh
python3 scripts/au/a5/same_all.py --project . --exe .lake/build/bin/paclib --out /tmp/au/same --globs Paclib/GroupTheory
python3 scripts/au/a5/cross.py --out /tmp/au/cross.json paclib=/tmp/au/same
python3 scripts/au/sources/report.py /tmp/au/cross.json --project paclib --print again
```

`again` shows the facts that are really proved more than once. Put the files into H-form first, because a proof without steps has nothing to compare.

**Good to know.** It finds repeats in any project that is built with paclib's version of Lean. [Repeats into lemmas](#repeats-into-lemmas) turns them into lemmas. It doesn't see facts that
differ in more than names, such as one about 2 and one about 3. [Join](#join) is for those.

More: [docs/antiunifier.md](docs/antiunifier.md).

## Tools that generalize

### Join

Looks for one general lemma that covers several facts, when they differ in a number, an operation, a relation or a type.

```lean
import Paclib.Tactic.Gen

theorem mul_two_nonneg (n : ℕ) : 0 ≤ (n : ℤ) * 2 := by positivity
theorem mul_three_nonneg (n : ℕ) : 0 ≤ (n : ℤ) * 3 := by positivity

#generalize mul_two_nonneg, mul_three_nonneg
```

```text
theorem general
    (n2 : ℤ)
    (h_pos_of_isNat : 0 < n2)
    (n : ℕ) :
  0 ≤ ↑n * n2
…
Each of these is a case of it: [mul_two_nonneg, mul_three_nonneg]
```

**How to use it.** `#generalize a, b` shows the lemma, and `generalize_decl name := a, b` adds it. To search whole files:

```sh
python3 scripts/gen/join.py /tmp/join Mathlib.NumberTheory.Real.GoldenRatio
```

**Good to know.** It missed the bar that we set for it, twice. On 80 files that it had not seen it kept 8 lemmas, and 4 of those are worth stating. The best one covers seven theorems of Mathlib about `sin`, `cos`, `tan` and others. It only
reports, and [repeats into lemmas](#repeats-into-lemmas) changes the file. It also says when one fact already covers another. Writing the statements in a standard form first, or unfolding
definitions, did not find more, so it does neither.

More: [docs/join.md](docs/join.md).

### Repeats inside one proof

Looks for facts that one proof proves more than once, for `let`s that are one construction, and for a half that is the other half with some variables swapped.

```lean
import Paclib.Tactic.Gen.RepeatsBatch
import Mathlib.Tactic

theorem sq_add_sq_pos {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) : 2 ≤ a ^ 2 + b ^ 2 := by
  have h_a : 1 ≤ a ^ 2 := by
    rcases lt_or_gt_of_ne ha with h | h
    · nlinarith
    · nlinarith
  have h_b : 1 ≤ b ^ 2 := by
    rcases lt_or_gt_of_ne hb with h | h
    · nlinarith
    · nlinarith
  linarith

#repeats sq_add_sq_pos
```

```text
sq_add_sq_pos: 2 steps

One lemma for h_a, h_b:
  ∀ {a : ℤ}, a ≠ 0 → 1 ≤ a ^ 2

Two halves, with a ↔ b:
  h_a / h_b
```

**How to use it.** `#repeats` reads one theorem. To read whole files that are built already:

```sh
lake exe paclib repeats --out /tmp/repeats.jsonl Mathlib.RingTheory.Multiplicity
python3 scripts/gen/repeats.py show /tmp/repeats.jsonl
```

**Good to know.** It missed the bar that we set for it, twice. Lemmas worth adding inside one proof are rare: 10 in about 6,300 proofs of Mathlib, 8 of them worth it. Of 20 repeats that Claude saw by reading, it found 2, and 6 after two bugs were fixed. So it is best for one long
proof that looks as if it repeats itself. It only reports, and [repeats into lemmas](#repeats-into-lemmas) changes the file.

More: [docs/repeats.md](docs/repeats.md).

### Repeats into lemmas

Runs the last three tools on the files that you name. For each repeat it writes a lemma above the first place, and each place then calls it. It works in any project that is built with paclib's version of Lean.

```lean
-- before, in two proofs of Paclib/GroupTheory/Index.lean
  have h_map : b.range.map g' = c.range := by
    rw [← MonoidHom.range_comp, hbc, MonoidHom.range_comp, MonoidHom.range_eq_top.2 hg, ← MonoidHom.range_eq_map]
  have h_range : b'.range.map g = c'.range := by
    rw [← MonoidHom.range_comp, hbc', MonoidHom.range_comp, MonoidHom.range_eq_top.2 hg', ← MonoidHom.range_eq_map]

-- after
theorem Function.Surjective.map_range {M M' N N' : Type*} [Group N'] [Group M] [Group N] [Group M']
    (g : M →* N) {g' : M' →* N'} {b : M →* M'} {c : N →* N'} (hg : Function.Surjective ⇑g)
    (hbc : g'.comp b = c.comp g) : b.range.map g' = c.range := by
  rw [← MonoidHom.range_comp, hbc, MonoidHom.range_comp, MonoidHom.range_eq_top.2 hg, ← MonoidHom.range_eq_map]
  …
  have h_map : b.range.map g' = c.range := Function.Surjective.map_range g hg hbc
  have h_range : b'.range.map g = c'.range := Function.Surjective.map_range g' hg' hbc'
```

**How to use it.** Give it files, folders or modules:

```sh
python3 scripts/au/factor.py --out /tmp/factor Paclib/GroupTheory/Index.lean            # shows what it would do, and changes nothing
python3 scripts/au/factor.py --out /tmp/factor --write Paclib/GroupTheory/Index.lean    # changes the file
python3 scripts/au/factor.py --project ../other --out /tmp/factor Other/Basic.lean      # a file of another project
```

`/tmp/factor/report.md` lists the new lemmas, and the repeats that it left out with the reason. A file is only changed if it still compiles and every statement in it is what it was.

**Good to know.** In two tests on 138 files that it had not seen, no file broke, and it wrote 45 lemmas with 95 calls. In the second test 93% of the repeats that it tried became lemmas. But only 16 of the 40 lemmas that we read are worth having, by our own judgement, so read the report before
you use `--write`. Put the files into H-form first, because a proof without steps has nothing to compare. Names and docstrings are only drafts.

More: [docs/factor.md](docs/factor.md).

### Generalizer

Turns a constant into a variable. For a **lemma**, it reads the proof to see what has to be true of the variable:

```lean
import Paclib.Tactic.Gen
import Mathlib

theorem sq_add_one_pos (x : ℝ) : 0 < x ^ 2 + 1 := by positivity

#generalize sq_add_one_pos over ℝ
```

```text
theorem sq_add_one_pos_gen
    (A : Type w)
    [Ring A]
    [LinearOrder A]
    [IsStrictOrderedRing A]
    (x : A) :
  0 < x ^ 2 + 1
```

So nothing about the real numbers was needed except that they are an ordered ring. If the proof uses something that the tool can't get from a general rule, it becomes an assumption. The tool rejects a result that assumes too much, such as a step of the proof.

For **definitions**, name a few, and it writes one that covers them all:

```lean
generalize_decl Preserves := Monotone, StrictMono, Antitone
-- Preserves α r β s f  means  ∀ ⦃a b : α⦄, r a b → s (f a) (f b)
```

It also proves the links, such as that `Monotone f` is `Preserves` with `≤` and `≤`.

**How to use it.** Write the commands in a Lean file with `import Paclib.Tactic.Gen`. `#generalize` only shows the result, and `generalize_decl NEW := THM over CONSTANT` adds it to your file.

There is also a version for theorems about several rings with maps between them. `#generalize THM over RingSystem` states them for any system of rings, and needs `lake build Paclib.Tactic.Gen.System` first.

**Good to know.** For a lemma you have to say *what* to generalize. In a test on files that it had not seen, 23 of 30 general lemmas and 21 of 30 general definitions were worth stating, by our own judgement.

More: [docs/generalize.md](docs/generalize.md), with a table of which command is for what.

### Search for weaker assumptions

A theorem may be stated for fields when its proof would work for any ring. This tool finds such cases.

```lean
import Paclib.Tactic.Gen.Classes
import Mathlib

theorem add_sq_nonneg' {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (a b : K) : 0 ≤ a ^ 2 + b ^ 2 :=
  add_nonneg (sq_nonneg a) (sq_nonneg b)

#generalize add_sq_nonneg' over K
```

```text
Field, LinearOrder, IsStrictOrderedRing became Ring, LinearOrder, IsOrderedRing.
```

**How to use it.** For one theorem, write the command as above, after `lake build Paclib.Tactic.Gen.Classes`. For all of paclib, in about four minutes:

```sh
lake build Paclib.Tactic.Gen.Classes
python3 scripts/gen/classes.py find /tmp/weaker
```

**Good to know.** It reads the proof that is there, and doesn't look for another one that needs less. On cases where we knew the answer, it found 58 of 78.

More: [docs/weaker-classes.md](docs/weaker-classes.md).

## Tools that look for structure

### Bundle search

Lists assumptions that come together in many theorems. They may be one thing that deserves a name. From the list for all of Mathlib:

| Theorems | Files | Assumptions that come together | What it is |
|---|---|---|---|
| 43 | 14 | `0 ≤ s`, `0 ≤ t`, `s + t = 1` | the weights of an average of two points |
| 69 | 23 | `p.IsPrime`, `P.IsPrime`, `P.LiesOver p` | a prime ideal over a prime ideal |

The last column is ours. The tool only counts.

**How to use it.** First read a library, then list. For paclib this takes seconds:

```sh
python3 scripts/bundles/run.py read --steps --out /tmp/bundles.jsonl Paclib
python3 scripts/bundles/run.py list /tmp/bundles.jsonl
```

If a bundle is about two, three or four objects of the same kind, it may really be about any number of them. `#family` asks this for one theorem, and `run.py families` for the whole list:

```lean
import Paclib.Tactic.Families
import Paclib.Data.Set.Function

#family Paclib.Set.InjOn.union_of_disjoint_image      -- a theorem about two sets, s and t
```

```text
s, t ↦ any number, all pairs
{I : Type} (α : Type u) (β : Type u) (f : α → β) (s : I → Set α)
  ∀ (i : I), Set.InjOn f (s i)
  ∀ (i j : I), i ≠ j → Disjoint (f '' s i) (f '' s j)
```

The theorem for any family of sets is [in paclib](Paclib/Data/Set/Function.lean) because of this output.

**Good to know.** Choosing what goes into a structure takes mathematical judgement, so you write it yourself. The search doesn't notice when Mathlib already has a structure for a part of the bundle.

More: [docs/bundles.md](docs/bundles.md) and [docs/families.md](docs/families.md).

### Patterns census

Lists the shapes that come up most in proofs, whatever the proofs are about. `_` is any fact, and `○` is any object. From the [full list](docs/patterns-list.md):

| Theorems | Shape | In words |
|---|---|---|
| 110 | `⟨○, _, _⟩` | give an example, and two facts about it |
| 31 | `obtain ⟨_, _⟩ := _; exact ⟨○, _, _⟩` | take an example, and make another one from it |
| 30 | `⟨fun … ↦ _, fun … ↦ _⟩` | prove both directions |

**How to use it.**

```sh
python3 scripts/patterns/run.py read --out /tmp/patterns.jsonl --exclude Paclib/Tactic Paclib      # three minutes
python3 scripts/patterns/run.py list /tmp/patterns.jsonl
```

**Good to know.** This is a catalogue. The tool doesn't change any proof.

More: [docs/patterns.md](docs/patterns.md).

## Tools for the library

### Naming tool

Suggests names that follow Mathlib's habits, best first, and says which are taken:

```lean
import Mathlib
import Paclib.Tactic.Naming

#suggest_name (s t : Set ℕ) : (s ∪ t)ᶜ = sᶜ ∩ tᶜ
```

```text
Suggested names, best first:
  compl_union  (taken: Set.compl_union)
  compl_union_eq
  …
```

This also tells you that the lemma may exist already.

**How to use it.** Write `#suggest_name` and a statement, or the name of a theorem, in a Lean file. For the steps of a proof, the H-formalizer uses the tool by itself.

**Good to know.** Mathlib's own name comes first for 33% of its theorems, and is among the first five for 47%. Always read the name: a short one can leave out an assumption and then claims something false.

More: [docs/naming.md](docs/naming.md).

### Review check

Compares your branch with `main`, and looks at every theorem that is new or has changed.

**It stops you** if Mathlib proves a new lemma in one step, if paclib has the same lemma already, or if something isn't really proved. **It lists for you** what needs a person: new definitions, changed statements, assumptions that aren't used, and
names that differ from the tool's suggestion. An entry looks like this:

```text
- **`MonoidHom.toGroupExtension`** a new definition, named by hand
  `def MonoidHom.toGroupExtension {G H : Type*} [Group G] [Group H] (f : G →* H) : GroupExtension f.ker G f.range`
```

**How to use it.**

```sh
python3 scripts/review/run.py             # everything, about 10 seconds for each new theorem
python3 scripts/review/run.py --quick     # without asking whether Mathlib has the lemma
```

GitHub runs it on every pull request too.

More: [docs/review-check.md](docs/review-check.md).

## Tools for reading

### Graph

Draws paclib as a web. Basic facts are at the bottom, and each result is one layer above the highest one that it uses. Click on a result to see what it says, what it rests on and what rests on it.

**How to use it.** This writes one page that you can open in any browser:

```sh
python3 scripts/graph/run.py --out paclib-graph.html
```

More: [docs/graph.md](docs/graph.md).

### Translator into English

Writes statements and proofs in English, by fixed rules.

```lean
theorem Nat.mul_floor_le_floor_natCast_mul {R : Type*} [Semiring R] [LinearOrder R] [IsOrderedRing R] [FloorSemiring R]
    (n : ℕ) {a : R} (ha : 0 ≤ a) : n * ⌊a⌋₊ ≤ ⌊n * a⌋₊ :=
  Nat.le_floor (by push_cast; exact mul_le_mul_of_nonneg_left (Nat.floor_le ha) n.cast_nonneg)
```

> Let *R* be an ordered semiring that has a floor function, let *n* be a natural number, and let *a* ∈ *R*. Suppose that 0 ≤ *a*. Then *n* · ⌊*a*⌋ ≤ ⌊*n* · *a*⌋.
>
> **Proof.** This follows from theorem `Nat.le_floor`, since 0 ≤ *a*, ⌊*a*⌋ ≤ *a* (theorem `Nat.floor_le`) and 0 ≤ *n* (theorem `Nat.cast_nonneg`).

**How to use it.** Give it a file or a folder of paclib, or the name of a result:

```sh
python3 scripts/english/run.py --out floor.md Paclib/Algebra/Order/Floor/Semiring.lean
python3 scripts/english/run.py --out one.md Nat.mul_floor_le_floor_natCast_mul
python3 scripts/english/run.py --statements --out all.md         # every statement of paclib, in a few seconds
```

**Good to know.** It only reads files of the library. A notion that has no English phrase yet stays in Lean.

More: [docs/english.md](docs/english.md).

## Not started yet

In the order that is planned now:

1. **A tool that proposes constructions**, starting from what the bundle search finds.
2. **A skill for English proofs**, for what fixed rules can't do, such as leaving out what is obvious.

A page in the browser that brings Lean, the graph and the English together, and a tool that suggests new statements, are for later. [SPEC §8](SPEC.md#8-the-plan) and [§11](SPEC.md#11-later-ideas) have more on each.

## Working on the tools

The Lean part of each tool is in `Paclib/Tactic/`, and the scripts are in `scripts/`, one folder for each. [SPEC §5](SPEC.md#5-the-tools) has a table with the page and the code of each tool. Most tools have small tests, which run on every pull request
([`.github/workflows/ci.yml`](.github/workflows/ci.yml)).
