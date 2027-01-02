# Theorems for systems of rings

Mathlib states its theorems about semilinear maps for two, three or four rings, with a hypothesis for each way in which the homomorphisms between them fit together. `RingSystem` is one family of rings
with homomorphisms between them, after an idea of the project owner. This page has the structure (§6), the question whether theorems can be stated for it (§7), and the tool that writes such theorems.

## 1. What it should do

Take a theorem about several rings and write it for a system of any number of rings.

- **The original comes back from the general theorem**, and the kernel checks both.
- **The general theorem keeps only what the proof uses.** Hypotheses that follow from the laws of the system go.
- **It comes with text that a person can put in a file**, with the original's own proof where that works.
- **Theorems about several rings in paclib are stated for a `RingSystem`**, and not for three explicit rings. Theorems of Mathlib are not restated (§7).

## 2. Using it

```lean
import Paclib.Algebra.Ring.CompTypeclasses
import Paclib.Tactic.Gen.System

#generalize LinearMap.range_comp over RingSystem
-- theorem range_comp {I : Type*} [Preorder I] {R : I → Type*} [∀ i, Semiring (R i)] {S : RingSystem R} {i j k : I}
--     {hij : i ≤ j} {hjk : j ≤ k} [RingHomSurjective (S.map hij)] [RingHomSurjective (S.map hjk)] {M M₂ M₃ : Type*}
--     [AddCommMonoid M] [AddCommMonoid M₂] [AddCommMonoid M₃] [Module (R i) M] [Module (R j) M₂] [Module (R k) M₃]
--     (f : M →ₛₗ[S.map hij] M₂) (g : M₂ →ₛₗ[S.map hjk] M₃) :
--     have : RingHomSurjective (S.map (hij.trans hjk)) := .comp (σ₁₂ := S.map hij) (σ₂₃ := S.map hjk);
--       (g ∘ₛₗ f).range = Submodule.map g f.range := SetLike.coe_injective (Set.range_comp g f)

generalize_decl range_comp := LinearMap.range_comp over RingSystem
-- adds `range_comp`, and `range_comp.original`, which is Mathlib's theorem proved from it
```

```sh
python3 scripts/gen/systems.py OUT --jobs 5            # OUT/theorems.lean has the texts; about a minute
python3 scripts/gen/systems.py OUT --jobs 5 --pairs    # also theorems about a pair of inverse homomorphisms
lake env lean scripts/gen/SystemExamples.lean
```

## 3. How it works

1. **The order.** Ring `i` is below ring `j` if the hypotheses give a homomorphism from `i` to `j`.
2. **The general theorem.** `R₁` becomes `R i`, and `σ₁₂` becomes `S.map hij`. Every `RingHomCompTriple` and `RingHomInvPair` goes, because the laws of the
   system say the same. A hypothesis on a composed homomorphism goes if it follows from those on its parts, as for the third surjectivity of `range_comp`. The proof
   is the proof of the original with the same replacements, so the general theorem does not rest on the original. What the proof does not use is left out.
3. **The way back.** The rings of the original are made into a system on an index type with two to six elements. That needs a proof that all the
   homomorphisms fit together, which the tool finds with the prover of `#family`. It writes this system by itself for any arrangement, so the theorems
   `row3_iff` and the like of §7 are not needed.
4. **The text.** The statement is printed in up to 14 ways, with more or fewer types spelled out, until Lean accepts one and it says the same as the general
   theorem. For the proof the tool takes the text of the original proof from Mathlib's source and tries it on the general statement. If that fails, the proof is a call of the original.

The kernel checks the general theorem and the way back.

## 4. How it is tested

2026-12-30. The project owner called the ring systems "a case study in generalization" and wanted a tool that writes the general theorems. The test for it was
set beforehand: it has to write the five theorems of §7 by itself.

**In short.** It does, and it also works on every theorem of Mathlib that has a `RingHomCompTriple`.

**The five theorems.** `scripts/gen/SystemExamples.lean`, which CI runs, has the five statements that were written by hand and proves each in one line from the theorem that the tool wrote.
For all five the text comes out too, each with the original's own proof. Two are a little stronger than the ones by hand: `trans_symm` asked for a homomorphism between
*every* two rings of the system, and the tool asks only for those between the three rings of the theorem. `toLinearMap_symm_comp_eq` asks for one homomorphism fewer.

A theorem written as text is a little weaker than what `generalize_decl` adds. For inverse maps it has the instances `[Fact (i ≤ j)] [Fact (j ≤ i)]`, since Lean looks for
`RingHomInvPair` while it reads the statement.

**All of Mathlib.** `scripts/gen/systems.py` runs the tool on every theorem of Mathlib that has a `RingHomCompTriple`, which says that one homomorphism is the composition of two others.

| | Theorems |
|---|---|
| Read | 207 (168 about three rings, 32 about four, 7 about five or six) |
| Have a general form, checked by the kernel | 207 |
| The original follows from it | 198 |
| Written as text that Lean accepts | 192 |
| of these, with the original's own proof | 152 |

* **The nine where the original does not follow** have rings of different kinds, for example a commutative semiring and two semirings that need not be commutative. A system has one class for all of its rings, and the tool takes
  the one that the theorem needs most of.
* **The 15 without text** can still be added with `generalize_decl`. Lean cannot read their statements back from any of the ways to print them, mostly because a function such as `comp` stands
  there with only some of its arguments.

None of these theorems is in paclib. They restate theorems of Mathlib, and the five of §7 were the case study. The tool is for the day when paclib has theorems of its own on systems.

## 5. What it can't do yet

What the general theorems lose, and what the tool refuses:

* All rings of a system are in one universe. Mathlib's theorems allow one for each ring.
* A hypothesis on a composed homomorphism goes only if Mathlib has an instance for compositions. It has one for `RingHomSurjective`, but none for `RingHomIsometric`, so
  `Continuous.clm_comp_const` and its like keep their third hypothesis.
* Two different homomorphisms between the same two rings, or one from a ring to itself, are refused, since a preorder has only one arrow between two elements. Three
  homomorphisms of which nobody says that they fit together are refused too.

## 6. The structure

`Paclib/Algebra/Ring/CompTypeclasses.lean` has it, with a preorder that says which pairs have a homomorphism:

```lean
structure RingSystem {I : Type*} [Preorder I] (R : I → Type*) [∀ i, Semiring (R i)] where
  map : ∀ ⦃i j⦄, i ≤ j → R i →+* R j
  map_self : ∀ i, map (le_refl i) = RingHom.id (R i)
  map_comp_map : ∀ ⦃i j k⦄ (hij : i ≤ j) (hjk : j ≤ k), (map hjk).comp (map hij) = map (hij.trans hjk)
```

`CaseStudies/Bundles/Rings.lean` proves for each bundle that its hypotheses hold **exactly when** the homomorphisms are the maps of such a system:

| Bundle | Hypotheses | Preorder (`~` is `≤` both ways) |
|---|---|---|
| `RingHomInvPair` | 1 | `1 ~ 2` |
| `RingHomCompTriple` | 1 | `1 ≤ 2 ≤ 3` |
| Row 3 | 8 | `1 ~ 2 ~ 3` |
| Row 8 | 8 | `1 ~ 2 ≤ 3 ~ 4` |
| Row 17 | 4 | `3 ≤ 1 ~ 2` |

- **When every pair has a homomorphism** (row 3), all of them are isomorphisms, so the system says that the rings are all identified with one ring
  (`Paclib.RingSystem.eq_ofRingEquiv`). The preorder is what allows homomorphisms that go one way only.
- **It is close to something that Mathlib has.** The two laws are those of `DirectedSystem`, which is about functions, and the file has the link. A system is also a
  functor from `I` to semirings.
- **It works together with the classes.** The maps of a system are instances of `RingHomCompTriple` and `RingHomInvPair`, so Mathlib's theorems apply
  to a system as they are (§7).
- **Universes.** A family is one function, so its rings are in one universe. Mathlib lets each ring have its own.

## 7. Theorems for systems of rings, in place of three rings

The project owner asked (2026-12-28) whether the explicit three rings can be generalized away: state each theorem for a `RingSystem`, and keep as hypotheses
only what its proof uses.

**In short.** Yes. The general theorem says everything that the original says, and the original comes back in two lines. What the general theorem cannot do
is find the system by itself when it is used on particular rings. Mathlib's version does that, and paclib can use it, so paclib needs no three-ring
theorems of its own. What is new is in longer chains of rings.

### An example

Two invertible semilinear maps, `M₁ → M₂ → M₃`. The inverse of the composition is the composition of the inverses. Mathlib's hypotheses about the
homomorphisms between the three rings are

```lean
{σ₁₂ : R₁ →+* R₂} {σ₂₁ : R₂ →+* R₁} {σ₂₃ : R₂ →+* R₃} {σ₃₂ : R₃ →+* R₂} {σ₁₃ : R₁ →+* R₃} {σ₃₁ : R₃ →+* R₁}
[RingHomInvPair σ₁₂ σ₂₁] [RingHomInvPair σ₂₁ σ₁₂] [RingHomInvPair σ₂₃ σ₃₂] [RingHomInvPair σ₃₂ σ₂₃]
[RingHomInvPair σ₁₃ σ₃₁] [RingHomInvPair σ₃₁ σ₁₃] [RingHomCompTriple σ₁₂ σ₂₃ σ₁₃] [RingHomCompTriple σ₃₂ σ₂₁ σ₃₁]
```

For a system `S` in which every ring has a map to every other, they are

```lean
{S : RingSystem R} [∀ i j : I, Fact (i ≤ j)]

theorem trans_symm (e : M₁ ≃ₛₗ[S.map hij] M₂) (e' : M₂ ≃ₛₗ[S.map hjk] M₃) :
    (e.trans e').symm = e'.symm.trans e.symm
```

The proof of the original from this one:

```lean
  obtain ⟨S, rfl, rfl, rfl, rfl, rfl, rfl⟩ := row3_iff.1 ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩   -- the three rings are a system
  exact trans_symm e e'
```

### Five theorems, both ways

`CaseStudies/Bundles/Semilinear.lean` states five theorems of Mathlib for a system, and proves the originals from them.

| Theorem of Mathlib | Hypotheses on the homomorphisms | For a system | Lines to get it back |
|---|---|---|---|
| `LinearMap.ker_comp_of_ker_eq_bot` | 1 | none | 2 |
| `LinearMap.range_comp` | 4 | 2: two maps are surjective | 2 |
| `ContinuousLinearMap.opNorm_comp_le` | 3 | 2: two maps keep the norm | 2 |
| `LinearEquiv.toLinearMap_symm_comp_eq` | 4 | `i ≤ j` and `j ≤ i` | 2 |
| `LinearEquiv.trans_symm` | 8 | every pair has a map | 2 |

For `range_comp`, Mathlib also assumes that the third map is surjective. In a system that follows, so it is not a hypothesis.

**What the two lines rest on:**

- **One theorem for each arrangement of the rings**, such as `row3_iff`, which says that the hypotheses are a system. It takes 20 to 50 lines, once. Mathlib has 232 theorems
  with a `RingHomCompTriple`, and their rings are arranged in 13 ways (`scripts/bundles/Arrangements.lean`). The four in `Rings.lean` are the arrangements of 195 of
  them (84%). A theorem that lists its hypotheses in another way than the row of the table may still need a variant.
- **A line or two for each arrangement and each kind of ring** that says which order is meant, and that three normed fields are a family of normed fields.

### What the general version cannot do

- **Lean does not see a system in particular rings.** Take two conjugate-linear maps between complex vector spaces. All three rings are `ℂ`, and the homomorphisms are
  conjugation, conjugation and the identity. Mathlib's theorem applies: Lean looks for the three homomorphisms one by one and finds them. For the general one it would have to
  invent an index type, a family and an order for which the first map is conjugation, and there are many. `exact` and `rw` both fail (the last example in the file). With the original
  proved once in two lines, or taken from Mathlib, there is no problem.
- **One universe.** The rings of a family are in one universe. The original for rings in three universes can still be proved, by lifting the rings to a common
  one. A trial for `ker_comp_of_ker_eq_bot`, not kept in the repository, took about 25 lines in place of 2.
- **One kind of ring.** 14 of the 232 theorems have some rings that are commutative and others that need not be, such as `LinearEquiv.arrowCongr_apply`. A family makes all of them the same
  kind, so the general form would lose a little.

### What follows for paclib

- **State theorems for a `RingSystem`.** paclib has no theorem about three explicit rings, and needs none.
- **Do not restate Mathlib's three-ring theorems in the library.** With `RingSystem.instRingHomCompTriple` and `RingSystem.instRingHomInvPair` they apply to a system with nothing
  extra to write, so the general forms are cases of them, and the rule of SPEC §9.1 keeps those out. The five above are a case study.
- **For three rings, the two versions say the same.** Each follows from the other. The general one is shorter to state. Its strength is in results about more rings.

### Chains of any length

Mathlib composes two semilinear maps. For a longer chain it needs a new homomorphism and new instances for each ring. With a system on `ℕ`, one definition covers
all lengths: `RingSystem.chain S f` is the composition `M m → M (m + 1) → ⋯ → M n`.

| In paclib | Mathlib's theorem for two maps |
|---|---|
| `chain_comp_chain`: two chains in a row are one chain | `LinearMap.comp_assoc` |
| `chain_injective`, `chain_surjective`: if each map is | `Function.Injective.comp`, `Function.Surjective.comp` |
| `ker_chain_mono`: the kernels grow along the chain | `LinearMap.ker_le_ker_comp` |
| `ker_chain_eq_of_ker_eq_bot`: after `n` they do not change if the later kernels are trivial | `LinearMap.ker_comp_of_ker_eq_bot` |
| `range_chain`: the range is the image of the range of the first part | `LinearMap.range_comp` |
| `norm_chain_le_prod_Ico_norm_mul_norm`: a chain stretches a vector at most by the product of the norms | `ContinuousLinearMap.opNorm_comp_le` |

Only the homomorphism from each ring to the next has to be surjective, or keep the norm.

### What the tools did

| Tool | On seven theorems of Mathlib about three or four rings |
|---|---|
| `#family` | Finds the system for six, with the right laws and order. For `ker_comp_of_ker_eq_bot` it says "no family", because one triple says nothing twice |
| `#generalize` | Cannot do it. Tried on two of the seven. It turns one constant into one variable, and here three types have to become one function of an index. On `RingHomCompTriple` and `RingHomSurjective` its results were refused by its own rules, and on `RingHomIsometric` it stopped with a kernel error |

So the family of the hypotheses is found, but the general theorem and the way back were written by hand. Since 2026-12-30 the tool of this page writes both.
