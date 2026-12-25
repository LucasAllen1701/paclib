# M1a: the `have`/`show` normal form

M1a is the first half of milestone M1 in [SPEC.md](../SPEC.md) §8: put every extracted proof
into the `have`/`show` normal form of §5.3 (hoisting and CSE within a single proof, no library
learning) and print it as ordinary Lean. Every normal form is round-tripped through Lean and the
kernel before it counts.

**Results.**

* **Toy corpus:** 100% of normal forms round-trip in both modes.
* **Mathlib slice:** 99.7% round-trip in CSE mode and 99.6% with `--flatten full`.
* **Every proof that is written out is kernel-checked.**

The spec gives no separate numeric target for M1a, so these are measured against the M0
round-trip bars (≥ 95% toy, ≥ 90% slice), which they clear, and against the M1 exit condition
that 100% of output is kernel-checked. Source size does not go down yet, and is not expected to
until M1b: a median slice proof in normal form is exactly as long as the source, and the totals
are pushed up by automation that M0 already expands (see Limitations).

## Running it

```sh
lake exe cache get            # once; never build Mathlib from source
lake build
lake exe paclib extract --out data/toy ToyCorpus.Logic ToyCorpus.Nat ToyCorpus.List ToyCorpus.Shared
lake exe paclib extract --flatten full --out data/toy-full ToyCorpus.Logic ToyCorpus.Nat ToyCorpus.List ToyCorpus.Shared
# toy corpus and Mathlib slice, both modes, with the M0 thresholds as gates:
scripts/m1a.sh
```

`extract` now runs M0 and then M1a for each theorem (`--no-nf` skips M1a; `scripts/m0.sh` uses
that). New outputs under `--out`:

* `MODULE.jsonl`: each record gains `nf`, which holds:
  * `ok` and `step` (which printing-ladder step passed);
  * `notation`, `haves` and `shared`;
  * `irSize` and `size`;
  * `decl`, the proof as a declaration, and `printed`, the term that was round-tripped;
  * `roundTrip` and `ladderErrors`.

  Each record also gains `srcSize` (the proof as written) and `m0Size`.
* `MODULE.nf.lean`: every normal form as a declaration, for review. It is not a compilable file,
  because namespaces, `variable`s and `open`s are not reproduced.
* `summary.json`: the counts and sizes in the tables below.
* `--min-nf-rate PCT` fails the run (exit code 2) below the given normal-form round-trip rate.
  CI gates the toy corpus at 95% in both modes.

## How it works

| Step | Code | Notes |
|---|---|---|
| Normal form on `Expr` | `Paclib/Tactic/IR/NormalForm.lean` | Done before conversion to IR, because hoisting needs types (what is a proof, what it depends on). |
| Hoist | `NF.visit`, `NF.cand` | Candidates are proofs in explicit argument positions; types, motives and data are never touched. Each candidate's scope is the innermost binder it depends on, directly or through types. The `have` goes right after that binder, so it is hoisted as far out as possible. |
| Share (CSE) | `NF.choose` | Binders get content-derived free variables, so α-equivalent sub-proofs get equal keys. A candidate becomes a `have` when `uses × size > size + size(type) + 2` (IR nodes). Uses inside a larger shared candidate are counted once. |
| `--flatten full` | `NF.choose` | Also a `have` for every candidate that is not an abstraction. Abstractions are hypotheses, constants, tactic leaves, projections of abstractions, and lemmas applied only to non-proof arguments. `fun` arguments and the pieces of a `rw` chain stay in place. |
| Order, `show` | `NF.scopeBody` | Post-order of first occurrence, which is topological. When the top level has `have`s, the body becomes `show Goal from …`; with no `have`s it would only repeat the signature. |
| Notation | `Paclib/Tactic/IR/ToSyntax.lean` | See the list below. |
| Printing ladder | `nfLadder` in `Paclib/Tactic/Extract.lean` | The most readable printing first. Each riskier feature (untyped binders, bare `rw` lemmas, `rfl`, named motives, notation itself) is dropped at a later step, so a failure costs only that feature. The last steps are the M0 erasure ladder. |

Notation is restored mostly with Lean's own machinery, so it covers Mathlib's notation as well as
core's:

* **App unexpanders:** Lean's `@[app_unexpander]`s are run on the IR's explicit-argument
  applications, just as the delaborator does. That gives `a + b`, `x :: xs`, `¬p`, `∃ x, p`,
  `a⁻¹`, `[]` and so on.
* **Field notation:** used where Lean's delaborator would use it (`h.left`, `xs.length`). Unlike
  the delaborator, paclib also uses it for theorems applied to a proof (`h.elim`, `h.symm`,
  `h₁.trans h₂`), as Mathlib writes them.
* **Anonymous constructors:** `⟨a, b⟩` for one-constructor `Prop`s and structures marked
  `pp_using_anonymous_constructor`.
* **Shortest names:** each constant gets the shortest name that resolves in the theorem's scope
  (`max`, not `Max.max`; `sumTo` inside `namespace Toy.Nat`).
* **`rw` steps:** chains of `Eq.mpr (id (congrArg motive h)) …` become `rw [h₁, ← h₂, …]`,
  followed by the final proof's tactic or `exact`, or by nothing when `rw` closes the goal
  itself. Rules are printed without arguments when that still round-trips.
* **Eliminators:** printed as `Nat.rec (motive := …) …` instead of `@Nat.rec …`, `Eq.refl a`
  as `rfl`, and `have := …` as `have : T := …`.

## Results (Lean v4.36.0, Mathlib v4.36.0, on the 8 GB laptop)

The toy corpus gained `ToyCorpus/Shared.lean`: 10 theorems that use a sub-proof more than once
within a single proof. The other toy files have none, so without it CSE had nothing to share.
M0 still round-trips 120/120.

### Round trip

| Corpus | Theorems | M0 round trip | Normal form, CSE (default) | Normal form, `--flatten full` |
|---|---|---|---|---|
| Toy corpus | 120 | 120 (100%) | **120 (100%)** | **120 (100%)** |
| Mathlib slice | 749 | 747 (99.7%) | **747 (99.7%)** | **746 (99.6%)** |

Per file:

| Module | Theorems | CSE: round trip / with notation / with `have`s | Full: round trip / with notation / with `have`s (`have`s) | Seconds (CSE / full) |
|---|---|---|---|---|
| ToyCorpus.Logic | 44 | 44 / 44 / 0 | 44 / 44 / 26 (48) | 1.0 / 1.1 |
| ToyCorpus.Nat | 43 | 43 / 43 / 0 | 43 / 43 / 1 (1) | 2.6 / 2.6 |
| ToyCorpus.List | 23 | 23 / 23 / 0 | 23 / 22 / 11 (56) | 1.8 / 3.1 |
| ToyCorpus.Shared | 10 | 10 / 10 / 6 | 10 / 10 / 10 (17) | 0.3 / 0.4 |
| Mathlib.Order.Lattice | 123 | 121 / 99 / 2 | 121 / 105 / 70 (307) | 44 / 45 |
| Mathlib.Logic.Relation | 183 | 183 / 170 / 0 | 182 / 169 / 58 (138) | 25 / 26 |
| Mathlib.Algebra.Group.Basic | 443 | 443 / 419 / 0 | 443 / 415 / 148 (1059) | 81 / 113 |

* **The two slice failures** in both modes are `SemilatticeInf.ext` and `SemilatticeSup.ext`,
  the same two theorems M0 cannot round-trip.
* **The extra failure with `--flatten full`** is `Relation.map_equivalence`. One of its new
  `have` types needs a `Std.Refl` instance that cannot be re-synthesized from the printed type.
  In CSE mode it round-trips.
* **Theorems printed without notation** (59 on the slice, in CSE mode) still round-trip: they
  fall back to the M0-style printing for the whole proof. The most common reasons:
  * terms produced by `to_dual` / `to_additive` that contain casts;
  * `grind` and `simp` leaves that behave differently when their goal is printed with notation;
  * `rw` rewriting a different instance than the original term.

### Source size

Source size is in characters with whitespace runs collapsed (SPEC §5.1). It is measured on
theorems whose proof is written in the file and whose M0 printing and normal form both
round-trip. For the normal form, the measured text is the body after `:=`.

| Corpus | Theorems | As written | M0 printing | Normal form, CSE | Normal form, full |
|---|---|---|---|---|---|
| Toy corpus | 120 | 5,275 | 19,490 | **8,494** | 15,749 |
| Mathlib slice | 300 | 13,696 | 86,804 | **50,943** | 60,431 |
| Mathlib slice without `Lattice.ext` | 299 | 13,618 | 68,269 | **32,408** | 40,366 |

**Median ratio to the source on the slice:** M0 printing 1.97×, normal form (CSE) **1.0×**.

**Where the remaining size comes from:**
* **`Lattice.ext`:** a 78-character tactic proof whose term is 18,535 characters.
* **Automation that does not close its goal** (`simp at h`, `simp` followed by more steps). M0
  expands it into its `of_eq_true (congr …)` proof term rather than keeping a tactic leaf, and
  the normal form inherits that.
* **Induction:** `induction … with` shows up as an explicit `Nat.rec (motive := …)` term.

On the toy corpus, which has no such automation, the normal form is 1.6× the source and 0.44× the
M0 printing.

**Full flattening** adds 1,504 `have`s on the slice and makes the text 19% longer, so CSE stays
the default. IR sizes are recorded in `summary.json` (`m0IRSize`, `nfIRSize`).

## Examples (CSE mode, as printed)

From the toy corpus (source: `rw [Nat.add_succ, ih]` inside `induction n with`):

```lean
theorem Toy.Nat.zero_add' (n : Nat) : 0 + n = n :=
  Nat.recAux (motive := fun n => 0 + n = n) rfl (fun n ih => by rw [Nat.add_succ, ih]) n

theorem Toy.Logic.or_swap' {p q : Prop} (h : p ∨ q) : q ∨ p :=
  h.elim (fun hp => Or.inr hp) fun hq => Or.inl hq

theorem Toy.Shared.iff_shared {p q r : Prop} (h : p ↔ q) (hp : p) : q ∧ (q ∨ r) :=
  have h₁ : q := h.mp hp
  show q ∧ (q ∨ r) from ⟨h₁, Or.inl h₁⟩

theorem Toy.Shared.under_binder {p q r : Prop} (hpq : p → q) (hqr : q → r) : p → r ∧ r :=
  fun hp =>
    have h₁ : r := hqr (hpq hp)
    ⟨h₁, h₁⟩
```

From the Mathlib slice:

```lean
theorem inv_mul_eq_iff_eq_mul {G : Type _} [Group G] {a b c : G} : a⁻¹ * b = c ↔ b = a * c :=
  ⟨fun h => by rw [← h, mul_inv_cancel_left], fun h => by rw [h, inv_mul_cancel_left]⟩

theorem div_mul_cancel_right {G : Type _} [Group G] (a b : G) : a / (b * a) = b⁻¹ :=
  by rw [← inv_div, mul_div_cancel_right]
```

With `--flatten full` (G1 shape):

```lean
theorem Toy.Logic.imp_trans3 {p q r s : Prop} (hpq : p → q) (hqr : q → r) (hrs : r → s) : p → s :=
  fun hp =>
    have h₁ : q := hpq hp
    have h₂ : r := hqr h₁
    hrs h₂
```

## Known limitations (for M1b)

* **Expanded automation** (from M0) is now the main thing that keeps output from reading like
  the source. Trace-level leaves for `simp` that does not close its goal (SPEC §5.2.1) would fix
  both readability and size.
* **Induction is printed as an eliminator term**, `Nat.rec (motive := …) base step n`, not as
  `induction … with`. That is a tactic, and term mode is the decided output style (§5.2), so
  this is deliberate for now.
* **The printing ladder works per theorem.** One feature that fails anywhere in a proof (for
  example a bare `rw` lemma that rewrites a different instance) is dropped for the whole proof.
* **CSE rarely fires on real code.** The slice has 2 shared `have`s, because Mathlib proofs
  seldom repeat a sub-proof within one proof. Repetition *across* proofs is what M1b's
  compression is for.
* **The round trip checks the printed term, not `MODULE.nf.lean`.** The term is checked as
  `fun params => body` against the original statement. The declaration text in `MODULE.nf.lean`
  reprints the same binders and body with a signature, but that file is not compiled.
