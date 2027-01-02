# About paclib

paclib is a library of small theorems, written in the proof language [Lean](https://lean-lang.org), together with the tools that find those theorems, tidy them and connect them. This page explains the ideas
behind it. You need some mathematics to read it, but not much Lean. If you want to use the tools, read [TOOLS.md](TOOLS.md), and if you want to add a lemma, [CONTRIBUTING.md](CONTRIBUTING.md).

paclib is an experiment, run by one person, Lucas, and Claude, an AI model by Anthropic. It isn't published as a package, and names and statements still change.

- [The idea](#the-idea)
- [One theorem, from start to finish](#one-theorem-from-start-to-finish)
- [H-form](#h-form)
- [Patterns, abstractions and constructions](#patterns-abstractions-and-constructions)
- [The ways to abstract](#the-ways-to-abstract)
- [What goes into the library](#what-goes-into-the-library)
- [How you can trust it](#how-you-can-trust-it)
- [Where it came from, and where it is going](#where-it-came-from-and-where-it-is-going)

## The idea

In a body, fascia is the web of connective tissue that links the muscles. paclib is meant to be that for mathematics in Lean: a web of many small facts that link the big theorems.

The big theorems are in other libraries, above all in [Mathlib](https://github.com/leanprover-community/mathlib4), which paclib builds on. When somebody proves something large in Lean, the proof is full of
small facts that were needed on the way. Most of them stay buried inside that one proof. The next person who needs one proves it again, often without knowing. paclib digs these facts out, states each one once
and in a form that others can use, and gives it a name.

Two things follow from this:

- **A small lemma is not a poor lemma.** A lemma doesn't have to be deep, and its proof may be one line. It earns its place by being a link that proofs can share.
- **Finding the small facts can be left to tools.** They repeat, they have recognizable shapes, and Lean can check every change. So much of the work is on tools that rewrite proofs, compare them and generalize them.

The name stands for the three things that the tools look for: **p**atterns, **a**bstractions and **c**onstructions. They are explained [below](#patterns-abstractions-and-constructions), after an example.

## One theorem, from start to finish

This example is real. It comes from the Lean companion to Terence Tao's *Analysis I*, from a part on measure theory. Write ⌊x⌋ for x rounded down to a whole number.

> **Theorem.** Let x and y be real numbers, not negative. If ⌊x⌋ = ⌊y⌋, and ⌊2x⌋ and ⌊2y⌋ are both even or both odd, then ⌊2x⌋ = ⌊2y⌋.

In binary, this says: if two numbers agree up to some digit and the next digit is the same too, then they agree up to that digit.

### 1. The original proof

The proof in Tao's repository has 36 lines and uses two more lemmas. It splits into two cases, and this is most of the first:

```lean
lemma floor_two_mul_eq_of_mod_eq {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h_floor : ⌊x⌋₊ = ⌊y⌋₊) (h_mod : ⌊2 * x⌋₊ % 2 = ⌊2 * y⌋₊ % 2) :
    ⌊2 * x⌋₊ = ⌊2 * y⌋₊ := by
  by_cases hxodd : ⌊2 * x⌋₊ % 2 = 1
  · have hyodd := h_mod ▸ hxodd
    …
    have hx_lt : ⌊2 * x⌋₊ < 2 * ⌊x⌋₊ + 2 := by
      have := Nat.lt_floor_add_one x
      have h2 : 2 * x < 2 * (⌊x⌋₊ + 1) := by linarith
      have h3 : (⌊2 * x⌋₊ : ℝ) ≤ 2 * x := Nat.floor_le (mul_nonneg (by norm_num) hx)
      have h4 : (⌊2 * x⌋₊ : ℝ) < 2 * ⌊x⌋₊ + 2 := by linarith
      exact_mod_cast h4
    have hy_lt : ⌊2 * y⌋₊ < 2 * ⌊y⌋₊ + 2 := by
      …                                              -- the same five lines, for y
    omega
  · …
```

If you haven't seen Lean before: `have h : A := …` proves the fact `A` on the way and calls it `h`. `⌊x⌋₊` is ⌊x⌋ as a natural number, and `%` is the remainder. `linarith` and `omega` are commands that
finish simple arguments about inequalities and whole numbers by themselves.

The small facts are there, but they are hidden: inside a case, inside the proof of another fact, some without a name.

### 2. H-form: every fact in the open

The first tool, the [H-formalizer](TOOLS.md#h-formalizer), rewrites the proof as a flat list of facts, followed by the conclusion. We call this shape *H-form*. The tool did this by itself, in about half a minute.
Here is a part of what it wrote:

```lean
  have h_lt_floor_add_one : x < ↑⌊x⌋₊ + 1 := Nat.lt_floor_add_one x
  have h_two_lt_two_mul_floor_add_one : 2 * x < 2 * (⌊x⌋₊ + 1) := by
    linarith
  have h_floor_le_two_mul : (⌊2 * x⌋₊ : ℝ) ≤ 2 * x := Nat.floor_le (mul_nonneg (by norm_num) hx)
  have h_floor_lt_two_mul_floor_add_two : (⌊2 * x⌋₊ : ℝ) < 2 * ⌊x⌋₊ + 2 := by
    linarith
  have hx_lt : ⌊2 * x⌋₊ < 2 * ⌊x⌋₊ + 2 := by
    exact_mod_cast h_floor_lt_two_mul_floor_add_two
  …
  show ⌊2 * x⌋₊ = ⌊2 * y⌋₊
  by_cases hxodd : ⌊2 * x⌋₊ % 2 = 1
  · exact h_floor_congr hxodd
  · exact h_floor_two_mul_eq_floor
```

The proof is now longer, and that is fine. Every fact is in the open, with a name and a full statement, so facts can be compared.

### 3. The same fact, three times

The second tool, the [antiunifier](TOOLS.md#antiunifier), compares all facts in all proofs, and ignores what the variables are called. In this theorem and its two helper lemmas it finds nine facts that are proved more
than once. Two of them are the heart of the argument, and each is proved three times: for `x`, for `y`, and in a helper lemma for `z`.

> 2⌊x⌋ ≤ ⌊2x⌋  and  ⌊2x⌋ < 2⌊x⌋ + 2

So they should be two lemmas.

### 4. The general fact

Before a lemma goes into the library, we ask what it is really about. Is there anything special about real numbers here? The [generalizer](TOOLS.md#generalizer) reads the proof and answers no: the first fact holds in every
ordered semiring that has a floor function. (A semiring has addition and multiplication, but maybe no subtraction, like the natural numbers.) Is there anything special about the number 2? No again, although this time a person or Claude has to see it, because the proof for any `n` is a slightly
different one.

This is how the two facts are in paclib, in [`Paclib/Algebra/Order/Floor/Semiring.lean`](Paclib/Algebra/Order/Floor/Semiring.lean):

```lean
theorem Nat.mul_floor_le_floor_natCast_mul {R : Type*} [Semiring R] [LinearOrder R] [IsOrderedRing R] [FloorSemiring R]
    (n : ℕ) {a : R} (ha : 0 ≤ a) : n * ⌊a⌋₊ ≤ ⌊n * a⌋₊

theorem Nat.floor_natCast_mul_lt_mul_floor_add {R : Type*} [Semiring R] [LinearOrder R] [IsStrictOrderedRing R] [FloorSemiring R]
    {n : ℕ} (hn : n ≠ 0) {a : R} (ha : 0 ≤ a) : ⌊n * a⌋₊ < n * ⌊a⌋₊ + n
```

The names look long, but they can be read aloud: *floor of n times a is less than n times floor plus …*. This is how Mathlib names things, and a [tool](TOOLS.md#naming-tool) suggests the names.

### 5. The theorem again

With the two lemmas, the whole theorem has a proof of six lines. The helper lemmas and the two cases are not needed anymore:

```lean
theorem floor_two_mul_eq_of_mod_eq {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h_floor : ⌊x⌋₊ = ⌊y⌋₊) (h_mod : ⌊2 * x⌋₊ % 2 = ⌊2 * y⌋₊ % 2) :
    ⌊2 * x⌋₊ = ⌊2 * y⌋₊ := by
  have hx_le : 2 * ⌊x⌋₊ ≤ ⌊2 * x⌋₊ := mod_cast Nat.mul_floor_le_floor_natCast_mul 2 hx
  have hy_le : 2 * ⌊y⌋₊ ≤ ⌊2 * y⌋₊ := mod_cast Nat.mul_floor_le_floor_natCast_mul 2 hy
  have hx_lt : ⌊2 * x⌋₊ < 2 * ⌊x⌋₊ + 2 := mod_cast Nat.floor_natCast_mul_lt_mul_floor_add two_ne_zero hx
  have hy_lt : ⌊2 * y⌋₊ < 2 * ⌊y⌋₊ + 2 := mod_cast Nat.floor_natCast_mul_lt_mul_floor_add two_ne_zero hy
  show ⌊2 * x⌋₊ = ⌊2 * y⌋₊
  omega
```

Now the idea is visible: ⌊2x⌋ is either 2⌊x⌋ or 2⌊x⌋ + 1, the same is true for y, and the remainder says which of the two it is.

And since the lemmas hold for every `n`, so does the theorem. The digits don't have to be binary. The version for any base follows from the same two lemmas, and the original is the case `n = 2`:

```lean
theorem floor_natCast_mul_eq_of_mod_eq … {n : ℕ} (hn : n ≠ 0) {x y : R} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h_floor : ⌊x⌋₊ = ⌊y⌋₊) (h_mod : ⌊n * x⌋₊ % n = ⌊n * y⌋₊ % n) : ⌊n * x⌋₊ = ⌊n * y⌋₊
```

### 6. In English

The [translator](TOOLS.md#translator-into-english) turns Lean into English by fixed rules, with no language model. This is what it says for the second lemma:

> Let *R* be an ordered semiring that has a floor function, let *n* be a natural number, and let *a* ∈ *R*. Suppose that *n* ≠ 0 and 0 ≤ *a*. Then ⌊*n* · *a*⌋ < *n* · ⌊*a*⌋ + *n*.
>
> **Proof.** We show that *n* · *a* < *n* · ⌊*a*⌋ + *n*. By theorem `Nat.mul_add_one`, it is enough to show that *n* · *a* < *n* · (⌊*a*⌋ + 1), which follows from *a* < ⌊*a*⌋ + 1 (theorem `Nat.lt_floor_add_one`), *n* ≠ 0 and
> 0 < *n* (theorems `Nat.cast_pos` and `Nat.pos_of_ne_zero`).
>
> It remains to show that ⌊*n* · *a*⌋ < *n* · ⌊*a*⌋ + *n*, but this follows from theorems `Nat.floor_lt`, `Left.mul_nonneg` and `Nat.cast_nonneg`, since 0 ≤ *a* and *n* · *a* < *n* · ⌊*a*⌋ + *n*.

It isn't how a person would write, but it is correct, and it gets better.

All the Lean of this example, with the original proofs in full, is in [`CaseStudies/About/Floor.lean`](CaseStudies/About/Floor.lean), and it is checked on every change. The tools found the repeats and the class of
numbers. Claude chose the lemmas, saw the step from 2 to `n`, and wrote the short proofs. That is typical of how the work is split today.

## H-form

A proof is in H-form if it is **a list of facts, then the goal, then a proof of the goal from the facts**:

```lean
theorem foo (…) : G := by
  have h₁ : A := …              -- a fact, with a proof that has no `have` of its own
  have h₂ (x : α) (hx : P x) : Q x := …     -- another one, which may use h₁
  show G                        -- what is left to prove
  …                             -- a proof of G that uses the facts
```

The rules behind the picture:

1. **No facts inside facts.** If the proof of a `have` needs a `have` of its own, the inner one moves up into the list. If it depended on a variable or an assumption there, it now says so: `(x : α) (hx : P x)`.
2. **`show` comes after the facts** and says what is being proved.
3. **A case split comes after the `show`.** What each case needs is proved before it, as a fact that names the case as an assumption, such as `h (hxodd : ⌊2 * x⌋₊ % 2 = 1) : …`. A case itself is then a single `exact`,
   which applies one fact. The same goes for the cases of an induction.
4. **Assumptions are never changed.** Many Lean proofs rewrite an assumption until it fits. In H-form the new version is a new fact, and the old one stays.
5. **Choosing an example comes after the `show` too.** If we know that some `x` with `P x` exists, then "take such an `x`" (`obtain ⟨x, hx⟩ := …`) stands below. What we need to know about it is proved
   before, for every `x` with `P x`.

A proof with only one step, such as a single command, is in H-form as it is.

Why this shape?

- **It is easier to read.** The facts alone tell you how the proof goes, and you can skip their proofs. Every step is small enough to believe.
- **Every fact makes sense by itself.** It lists all that it depends on, so it can be taken out of the proof and become a lemma. This is what all the later steps rest on.
- **It is the same for everybody.** Proofs by different people, or by different AI models, come out looking alike, and can be compared.

The exact definition is the procedure that produces H-form, and it is in [SPEC §6](SPEC.md#6-h-form). The tool finishes between 80 and 90% of proofs, and the others are done by hand or by Claude. Every proof in paclib is in H-form.

## Patterns, abstractions and constructions

These are three kinds of things that repeat in mathematics. The difference is easiest to see in H-form, where a proof has facts at the top and a way to put them together at the bottom.

| | What repeats | What it becomes |
|---|---|---|
| **Abstraction** | a *fact* | a lemma |
| **Construction** | a *group of assumptions*, or a part of several definitions | a definition with a name |
| **Pattern** | a *way to prove something*, whatever the facts are | an entry in a catalogue |

**An abstraction is a fact that proofs can share.** ⌊2x⌋ < 2⌊x⌋ + 2 was proved three times. As a lemma it is proved once, and with `n` in place of 2 it covers much more. This is the most common kind, and nearly all of
paclib so far is made of it.

**A construction is an object that was there all along, without a name.** Many theorems about weighted averages begin "let s and t be numbers with 0 ≤ s, 0 ≤ t and s + t = 1". The three assumptions always come together, because
they are one thing: the weights of an average. In Mathlib they come together in 43 theorems. Giving such a thing a name, as a `structure` in Lean, makes statements shorter, and it gives the thing a place where facts about it can be collected.

In paclib, five theorems about groups had the same twelve assumptions. Six of them said that two sequences of groups are *short exact*. Now the theorems say "let S and S′ be short exact sequences", which is what a
mathematician would say. The structure for it was in Mathlib already, so nothing had to be invented. Another construction is a definition that covers several others, like `Preserves` [below](#the-ways-to-abstract).

**A pattern is a move.** To show that something exists, take the example that you are given, change it, and check that it still works. To show that two numbers are equal, show ≤ and ≥. These say nothing about numbers or
groups. They are ways to argue, and they appear in proofs about everything. In Lean the first one looks like this, where the blanks can be anything:

```lean
obtain ⟨_, _⟩ := _
exact ⟨_, _, _⟩
```

A tool lists the shapes that come up most, and [the list](docs/patterns-list.md) has 977 of them. We asked what to do with them, and decided to keep them as a catalogue. Lean already has a short way to write most of these moves, so a new name would
save little. Now and then a shape turns out to say something about its subject. Then it was a fact all along, and becomes a lemma. That happened with "a function has a finite range if all its values are in one finite set",
which had been written out in seven proofs.

## The ways to abstract

To abstract is to leave out what doesn't matter. paclib does this in several ways, from the simplest to the boldest.

**1. Take a fact out of its proof.** A fact inside a proof depends on what is around it. Write down everything that it depends on, and it can stand alone. The H-formalizer does this for every step.

**2. State a fact once.** If two facts are the same except for the names of their variables, make one lemma and use it twice. That is what the antiunifier is for. The word comes from logic. To *unify* two
expressions is to find something that is a case of both, and to *antiunify* them is to find something that both are a case of. paclib's antiunifier does the easy part, where nothing but names differs. For the harder part there is [join](TOOLS.md#join), which finds few lemmas so far. For one proof that says the same thing twice there is [`#repeats`](TOOLS.md#repeats-inside-one-proof), which still misses most repeats. What the three find, [another tool](TOOLS.md#repeats-into-lemmas) writes into the files as lemmas and calls.

**3. Turn a constant into a variable.** From 2 to any `n`, or from the real numbers to any ordered ring. The question is what has to be true of the variable, and the proof knows the answer: whatever it used about the constant becomes
an assumption about the variable.

**4. Assume less.** A theorem may say "for vector spaces" when its proof works for modules over any semiring, as with [one lemma](Paclib/LinearAlgebra/Dimension/Finrank.lean) on dimensions in paclib. The lemma becomes stronger, and the proof stays the same.

**5. From two to any number.** If a function is injective on two sets, and their images are disjoint, then it is injective on their union. Nothing about this needs *two* sets, and
[paclib has it](Paclib/Data/Set/Function.lean) for any family of sets too. In the same way, theorems about three rings with maps between them are about any system of rings.

**6. Find the definition behind several definitions.** A function is *monotone* if a ≤ b gives f(a) ≤ f(b), and *strictly monotone* if a < b gives f(a) < f(b). Both say that f carries one relation to another:

```lean
Preserves r s f  :=  ∀ a b, r a b → s (f a) (f b)
```

With ≤ and ≤ it is "monotone", with < and < "strictly monotone", and with ≤ and ≥ "antitone". What is proved for `Preserves`, such as that two such functions can be composed, holds for all three.

**7. Make one object of many assumptions.** The constructions of the last section.

Abstracting can go too far. A statement can be so general that it says nothing, or needs an assumption that is just the theorem in disguise. So there are two rules. A general *definition* has to cover at least two that
people really use, and there has to be a theorem that holds for all of them. A general *lemma* may not assume something that is nearly its own conclusion, or that is merely a step copied from its proof. The tools refuse results that break
these rules. In a test on lemmas from Mathlib, 23 of 30 results of the generalizer were worth stating, by our own judgement.

## What goes into the library

On 30 December 2026 paclib has 1,249 theorems and about 20 general definitions. They come from other open Lean projects, mostly large ones written by AI models: proofs about circuits and complexity, finite simple groups, algebraic geometry
and more. [The list](docs/corpora.md) has 15 sources. We have started on ten and have taken a small part of each.

A lemma goes in if Mathlib doesn't have it, if it isn't just a case of one theorem of Mathlib, and if it is stated in general form. It doesn't have to be deep. Its proof is in H-form, and its source is credited.
[CONTRIBUTING.md](CONTRIBUTING.md) goes through this step by step.

paclib doesn't copy Mathlib's definitions or compete with it, and a lemma is always at the place where it would be in Mathlib. So if you know your way around Mathlib, you know your way around paclib.

Is it a web yet? Only in parts. About half of the results aren't used by any other in paclib and use none themselves. They rest on Mathlib alone. The [graph](TOOLS.md#graph) shows which are connected.

## How you can trust it

- **Lean checks every proof.** A tool, or an AI model, may write something odd, but if Lean accepts the proof, the statement is proved. Nothing in the library uses `sorry`, Lean's word for a gap, or axioms beyond Lean's own three.
- **Rewriting never changes a statement.** The tools for H-form and for shared lemmas compare every statement before and after.
- **Lean can't check that a statement says what you think it says.** So people have to read the statements, and that is one reason for the English translations.
- **The tools are measured.** Most of them were tested on files that they had not been built on, often against a bar that was written down before. The pages in [docs/](docs/README.md) report the results, also when the bar was missed.

## Where it came from, and where it is going

paclib began in December 2026 as an attempt to bring [DreamCoder](https://arxiv.org/abs/2006.08381) to Lean. DreamCoder is a program that learns by compressing: it looks for pieces that its programs share, and makes them into a library. We tried this on about 13,000 theorems,
and proofs never got shorter by more than 1.5%. Lean and Mathlib already are a well-compressed language.

But something else came out of it. The pieces that were worth sharing were not pieces of proof text. They were *facts*. So the aim changed from shorter proofs to facts that are stated once, and everything on this page followed from that.

What comes next:

- a tool that proposes constructions;
- English that reads more like a person wrote it.

Later there may be a way to browse the Lean, the graph and the English together, and a tool that suggests statements which nobody has written down. [SPEC.md](SPEC.md) has the plan and the rules in detail, and links to a page for each tool.
