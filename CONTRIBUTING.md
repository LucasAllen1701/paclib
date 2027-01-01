# Adding a lemma to paclib

This is a guide for people who want to add a lemma. It assumes that you have written some Lean. [ABOUT.md](ABOUT.md) says what paclib is for, and the full rules are in [SPEC §9](SPEC.md#9-the-library).

paclib is young, and nobody except its owner and Claude has added anything yet. So if something here is unclear or doesn't work, that is a mistake in the guide. Please open an issue. If you have more than a few lemmas in mind, open an issue
first too, so that nobody does the work twice.

**In short:**

1. [Check that the lemma belongs in paclib](#1-does-it-belong-in-paclib).
2. [State it in general form](#2-state-it-in-general-form).
3. [Give it a name and a place](#3-give-it-a-name-and-a-place).
4. [Put the proof into H-form](#4-put-the-proof-into-h-form).
5. [Run the checks](#5-run-the-checks).
6. [Open a pull request](#6-open-a-pull-request).

If you haven't set paclib up, do that first: [Before you start](TOOLS.md#before-you-start) in TOOLS.md. The example in this guide is a real lemma of paclib. It began as a step in a proof about real numbers:

> For a real number x ≥ 0, ⌊2x⌋ < 2⌊x⌋ + 2.

## 1. Does it belong in paclib?

A lemma doesn't have to be deep or surprising, and its proof may be short. It should be a fact that more than one proof could use.

It doesn't belong if Mathlib already has it. Test this with `exact?`, in a file that imports only Mathlib:

```lean
import Mathlib

example (ε : ℝ) (h : 0 < ε) : 0 < ε / 2 := by exact?
-- Try this: exact half_pos h            ← Mathlib has it, so it stays out

example (x : ℝ) (hx : 0 ≤ x) : ⌊2 * x⌋₊ < 2 * ⌊x⌋₊ + 2 := by exact?
-- `exact?` could not close the goal     ← go on
```

It also stays out if it is only a case of one theorem of Mathlib, even if `exact?` doesn't see that. For example, `K ≤ K ^ 8` for natural numbers is a case of `Nat.le_self_pow`. If you need two theorems of Mathlib to prove it, it may go in.

## 2. State it in general form

Ask of everything in the statement whether it has to be there.

- **Can a number or a type become a variable?** The step above is true for every `n` in place of 2, and for every ordered semiring with a floor function in place of `ℝ`.
- **Is every assumption used?** Leave out those that aren't, and those that follow from the others.
- **Can an assumption be weaker**, such as a ring in place of a field?

The commands `#generalize THM over ℝ` and `#generalize THM over K` help with this ([TOOLS.md](TOOLS.md#tools-that-generalize)). They can't change the proof, so think about it yourself too. The step from 2 to `n` was one that the tool didn't find.

Don't overdo it. If the general form needs an assumption that is nearly the lemma itself, it is too general.

Use Mathlib's definitions, and those that paclib has. If you think that a new definition is needed, say why in the pull request: it should cover at least two things that people already use.

```lean
theorem Nat.floor_natCast_mul_lt_mul_floor_add {R : Type*} [Semiring R] [LinearOrder R] [IsStrictOrderedRing R] [FloorSemiring R]
    {n : ℕ} (hn : n ≠ 0) {a : R} (ha : 0 ≤ a) : ⌊n * a⌋₊ < n * ⌊a⌋₊ + n
```

Variables and assumptions stand before the colon.

## 3. Give it a name and a place

**The name.** Ask the [naming tool](TOOLS.md#naming-tool) with `#suggest_name`, and take its first suggestion that is free, unless there is a clear reason against it: the name is longer than about 40 characters, says too little, or reads like a different or a
false statement. If you choose another name, give the reason in the pull request. The part in front, like `Nat.` or `Finset.`, is always chosen by hand.

**The place.** Think of the file of Mathlib where the lemma would stand, and use the same path in `Paclib/`. This lemma is about floor functions in semirings, so it belongs next to `Mathlib/Algebra/Order/Floor/Semiring.lean`, and is in
`Paclib/Algebra/Order/Floor/Semiring.lean`. If the file doesn't exist, create it like this:

```lean
/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.
-/
import Mathlib.Algebra.Order.Floor.Semiring

/-!
# Basic lemmas at the place of `Mathlib.Algebra.Order.Floor.Semiring`
-/

namespace Paclib

/-- What the lemma says, and where it comes from: (Tau Ceti: `Name.of_the_original`) -/
theorem …

end Paclib
```

If you need a new folder directly under `Paclib/`, add it to the list for `Lemmas` in [`lakefile.toml`](lakefile.toml).

**The source.** If the lemma or its proof is from another project, name the project and the original lemma in the docstring, and check that its licence allows this. If you adapted the text of a proof, name the project and its copyright holders in the header of the file too.
[This file](Paclib/Order/Partition/Finpartition.lean) has an example.

## 4. Put the proof into H-form

[H-form](ABOUT.md#h-form) is a flat list of `have` steps, then `show` and a proof of the goal:

```lean
  have h_lt_natCast : n * a < (n * ⌊a⌋₊ + n : ℕ) := by
    rw [← Nat.mul_add_one]
    push_cast
    exact mul_lt_mul_of_pos_left (Nat.lt_floor_add_one a) (Nat.cast_pos.2 (Nat.pos_of_ne_zero hn))
  show ⌊n * a⌋₊ < n * ⌊a⌋₊ + n
  exact (Nat.floor_lt (mul_nonneg n.cast_nonneg ha)).2 h_lt_natCast
```

A proof with no `have` in it, such as `by simp` or one term, is usually fine as it is. For the others, let the tool do it, and then read what it wrote. You may shorten it and choose better names for the steps.

```sh
python3 scripts/hform/run.py Paclib/Algebra/Order/Floor/Semiring.lean
```

A step is called `h_` and what it says, such as `h_lt_natCast`.

## 5. Run the checks

```sh
lake build Lemmas                                                       # everything compiles
python3 scripts/hform/run.py --check Paclib/Algebra/Order/Floor         # the proofs in your folder are in H-form
python3 scripts/review/run.py --out review.md                           # what is new, and what a person should look at
```

The [review check](TOOLS.md#review-check) stops you if Mathlib or paclib already has the lemma, or if something isn't really proved. Fix those. The rest of its report is a list of questions, such as "this name isn't the one that the tool gives". Answer them in the pull request.

It looks at what changed since your branch left `main`, so do your work on a branch of its own.

## 6. Open a pull request

Keep it small enough to read in one go. The template asks for three things:

- **For you to judge:** the report of the review check, with a word on each point.
- **What this adds:** where the lemmas come from, and what you left out and why.
- **Checks:** what you ran, and what you didn't.

GitHub then runs the same checks again. The owner decides what goes in. It makes no difference whether you, a tool or an AI model wrote a proof, because Lean checks it. But do say it, and do read the statements yourself:
Lean can't tell whether a statement says what you meant.

## A list to go through at the end

- [ ] `exact?` doesn't prove it, and it isn't a case of one theorem of Mathlib.
- [ ] Nothing in the statement is more special than it has to be.
- [ ] The name says what the lemma says, and the file is where Mathlib would have it.
- [ ] The docstring names the source.
- [ ] The proof is in H-form.
- [ ] The three checks pass.
