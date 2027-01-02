# Families: from two or three objects to any number

A [bundle](bundles.md) often spells out one idea for two, three or four objects. The variables that play the same role then become a family with any index type, and the hypotheses become laws about the
indices.

Rows 3, 8 and 17 of [Mathlib's table](bundles.md#mathlib-three-or-more-hypotheses) looked like bookkeeping for type inference. The project owner's idea (2026-12-28) was to read row 3 as a set of rings
with a homomorphism for every pair, and to ask whether the search could see such generalizations itself. It can, and "row" on this page means a row of that table. The structure that came out of it, `RingSystem`, is in
[ring-systems.md](ring-systems.md).

## 1. What it should do

Read the hypotheses of a theorem about two or more objects as the laws of a family of any size, and say what the indices are: all pairs, a preorder, or another relation.

- **The original is always a case of the family.** Lean checks that the hypotheses hold exactly when the laws hold for the family with two, three, … members.
- **Whether the family is the right generalization is for a person to say**, above all when the bundle has only two members.
- **It writes no structures.**

## 2. Using it

In a Lean file, `import Paclib.Tactic.Families` and write `#family` with the name of a theorem:

```lean
#family row8
-- R₁, R₂, R₃, R₄ ↦ any number, a preorder
-- {I : Type} [Preorder I] (R : I → Type u) [(i : I) → Semiring (R i)] (σ : (i j : I) → i ≤ j → R i →+* R j)
--   ∀ (i : I), σ i i ⋯ = RingHom.id (R i)
--   ∀ (i j k : I) (h1 : i ≤ j) (h2 : j ≤ k), RingHomCompTriple (σ i j h1) (σ j k h2) (σ i k ⋯)
-- follows:
--   ∀ (i j : I) (h1 : i ≤ j) (h2 : j ≤ i), RingHomInvPair (σ i j h1) (σ j i h2)
```

This is the structure that was written by hand. Rows 8 and 17 give the same family, so the tool lists them together. Row 3 gives it with all pairs in place
of `i ≤ j`, and the tool does not yet see that this is the case where every `i ≤ j`. Row 9, three different corners of a triangle, becomes `Function.Injective`.

For a whole list of bundles:

```sh
python3 scripts/bundles/run.py families --min 8 --size 3 /tmp/mathlib.jsonl      # a file from `read` (bundles.md §2)
lake env lean scripts/bundles/FamilyExamples.lean                               # small examples, which CI checks
```

## 3. How it works

`Paclib/Tactic/Families.lean` tries to read the hypotheses of a theorem as a family, in two steps.

1. **Symmetry.** Variables of the same type that the hypotheses do not tell apart become indices. The other variables become functions of the index, so
   `σ₁₂ : R₁ →+* R₂` becomes `σ i j : R i →+* R j`. Hypotheses that are the same up to the index become one law.
2. **Any size.** The indices become any type `I`. A law then has to hold for all indices, so what the bundle does not list has to be proved from it, such as
   `σ₃₂ ∘ σ₁₃ = σ₁₂` for row 3. If that works for all pairs, the law is for all pairs. If not, the pairs for which it works are the pairs `i ≤ j` or
   `i < j` of a preorder or, when that fails too, the pairs `r i j` of some relation.

Laws that follow from the others are listed apart. Lean's kernel then checks that the hypotheses of the bundle hold exactly when the laws hold for the family with two,
three, … members. So the original is always a case of the family.

## 4. How it is tested

`scripts/bundles/FamilyExamples.lean` has the rows of the table that this page speaks of and some small bundles, and Lean fails on the file when an answer changes. CI runs it. In each run, Lean's kernel checks that the bundle is a case of the family.

## 5. What it can't do yet

- **Two members say little about more.** 127 of the 169 families come from bundles with only two members. The kernel checks that the two are a case of the family,
  not that the family is the right one. The weights `s + t = 1` of a convex combination are the clearest example. The tool writes `s i + s j = 1` for every `i ≠ j`, which forces
  each weight to be `1/2` as soon as there are three. The right family is `∑ i, s i = 1`. In the same way, the tower of primes has no law about composing the maps `A i → A j`, because two rings cannot show one.
- **It needs something said twice.** A single map between two rings is not read as a family.
- **It does not see that two families are one** when they are written differently, such as `Semiring` and `CommSemiring`, or row 3 and row 8.
- **It writes no structures.** Which family deserves a name, and with which fields, is for a person to decide.

## 6. What it finds in the lists

| | Bundles read | Families | With three or more members | Time |
|---|---|---|---|---|
| Mathlib, three or more hypotheses, in 8 theorems | 509 | 169 | 42 | 45 seconds |
| Tau Ceti, two or more, in 3 theorems | 159 | 34 | 7 | |
| paclib, two or more, in 3 theorems | 11 | 4 | 2 | |

Variants count one by one here, so 509 is the 264 of the first table in [bundles.md](bundles.md) §6 with their variants. The 169 give 144 different families. 89 are for all pairs, 73 for a preorder and 7 for a relation.

| Theorems | Files | Members | Family |
|---|---|---|---|
| 87 | 21 | 3 and 4 | The system of rings, for rows 8, 17 and other parts of the same lists |
| 69 | 23 | 2 | `P i` is a prime ideal of `A i`, with `A i → A j` for `i ≤ j`, and `P j` lies over `P i`: primes in a tower of rings (row 6) |
| 59 | 10 | 3 | `Function.Injective x` for `x : I → Fin 3` (row 9) |
| 50 | 2 | 2 | `StrictMono x` with every `x i ∈ S` (row 11) |
| 43 | 14 | 2 | `0 ≤ s i`, and `s i + s j = 1` for `i ≠ j` (row 14) |
| 35 | 8 | 2 | Finite measures `μ i`, with `μ i ≪ μ j` for `i < j` (row 19) |
| 32 | 10 | 3 | Row 3 |
| 19 | 1 | 5 | `Monotone x`: five places in a spectral sequence |

In Tau Ceti the tool sees by itself that the rows and the columns play the same part in a Sinkhorn scaling, which had been noticed by hand ([bundles.md](bundles.md) §8).

**On paclib.** Two lemmas are in the library because of `#family`: `Set.InjOn.iUnion_of_pairwise_disjoint_image` and `AdaptedIntegrable.sum` ([existing-tools.md](existing-tools.md) §2).
