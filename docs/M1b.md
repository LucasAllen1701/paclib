# M1b: compression (library learning) — results

Milestone M1b of [SPEC.md](../SPEC.md) (§5.2.1, §5.4, §5.11, §8): learn a library of lemmas from
the M1a normal forms of the toy corpus and the Mathlib slice, and rewrite the proofs with it.
Every learned abstraction is a real Lean theorem (in `deprecated/Learned/*.lean`, kernel-checked when
generated and again by `lake build`), and every proof rewritten with it passed the full round trip
(print → parse → elaborate → kernel) before it was kept.

**Summary.** The pipeline works end to end and all output is kernel-checked. The *reduction* is
small: **−0.77% on the slice** (418,012 → 414,793 characters, library included; 7 learned lemmas,
91 proofs rewritten) and **none on the toy corpus**. The reason is that the M1a normal form already
prints the most frequent patterns compactly through notation (`rw [h]`, `⟨a, b⟩`, `h.trans h'`),
and what remains repeated across proofs is mostly the term-level output of `simp` in *generated*
declarations (`to_additive`, order duals), which have no source and therefore no tactic leaves.
The learned lemmas are nearly all of that kind; see the last section.

Reproduce with `scripts/m1b.sh` (needs `lake exe cache get` and a Rust toolchain).

## 1. Trace-level `simp` leaves (SPEC §5.2.1)

M1a kept an automation call as an opaque leaf only when it *closed* its goal; a `simp` (or
`simp at h`, `norm_num`, …) that left a goal behind was expanded into its raw proof term, which
compression would then have learned. M1b keeps these as **step leaves**:

* new IR node `tacStep text goal names body`: a tactic written in the source that turns its goal
  into exactly one new goal, followed by the proof of that goal under the hypotheses the tactic
  introduced or replaced (with their names, e.g. `h` after `simp at h`). It is printed as
  `(by simp [ih]; omega)`; the following steps print as tactics too (`rw [...]`, nested step leaves,
  `exact e`).
* in the proof term the step is a marker `Paclib.tacStep goal i restType (fun newHyps => rest)`
  (an axiom that exists only while paclib computes; it never reaches output), so the M1a normal form
  works through step leaves unchanged.
* the extractor takes a step leaf only when the new hypotheses have names that can be written in
  source, and falls back to expanding it if the proof then fails to round-trip.
* **trace level**: for every `simp` leaf (closing or not), the lemmas it actually used are recorded
  in `leafLemmas` in `MODULE.jsonl`, computed the way `simp?` computes them (re-running the call
  and reading `usedTheorems`). 25 toy and 86 slice `simp` calls carry their lemma sets.

Effect: on the toy corpus, 9 step leaves in 8 theorems; no automation call is expanded any more
(the remaining `expandedAutomation` count is 0), and the normal form of the 120 M1a theorems
shrank from 8,494 to 7,611 characters (−10.4%), e.g.

```lean
-- M1a (the simp proof term, expanded)
theorem Toy.List.length_append_comm (xs ys : List α) : (xs ++ ys).length = (ys ++ xs).length :=
  (id (congr (congrArg Eq List.length_append) List.length_append)).mpr (by omega)
-- M1b
theorem Toy.List.length_append_comm (xs ys : List α) : (xs ++ ys).length = (ys ++ xs).length :=
  by simp; omega
```

Two toy theorems were added to exercise `simp at h` / `simp only [...] at h`. On the slice there is
1 step leaf; 15 automation calls in 5 theorems are still expanded: 10 in 2 generated declarations
(`mul_zpow`, `multiplicative_of_total`), and 5 in 3 written theorems (`Relation.reflGen_transGen`,
`div_left_injective`, `div_right_injective`) where the call was not a usable step (a macro-produced
node, more than one new goal, or a step whose proof did not round-trip, so the extractor fell back).
The slice's normal form is therefore nearly unchanged by step leaves (50,942 vs 50,943 characters
over the 300 measured theorems). Round-trip rates are unchanged: toy 122/122 (M0 and normal form),
slice 747/749.

## 2. The compressor

`lake exe paclib compress --data DIR --learned FILE MODULE...` (`Paclib/Tactic/Compress.lean`,
`Paclib/Tactic/IR/Sexp.lean`):

1. **Encoding.** Each normal form is stored by `extract` as a lossless s-expression
   (`nf.sexp` in `MODULE.jsonl`, with the theorem's namespace and `open`s). For Stitch, binders keep
   their names (tactic texts refer to them), printing hints are folded into constant tokens, and
   everything the printer would not print is dropped: binder types under `binderTypes := false`,
   leaf goals, and the motive of a rewrite step (`rw` infers it again). Types (pi types, binder types,
   `show` types) become one opaque token each, so Stitch looks for patterns in proofs, not in
   statements. Stitch's cost model is set per token to ~100 × the characters it prints as (`+` is 1,
   `x.trans` costs `trans`, `⟨…⟩` 2), so its utility approximates the source size being reported.
2. **Baseline.** Every normal form is decoded, printed and round-tripped again in a fresh environment
   that imports the corpus. This drops what only works inside the original file: matchers of
   imported theorems (`foo.match_1`) are not exported by Mathlib's `.olean`s, and some `simp` calls
   behave differently without the file's local `simp` set. Slice: 669 of 735 normal forms pass (the
   66 others are left as they are); toy: 116 of 122.
3. **Search.** [Stitch](https://github.com/mlb2251/stitch) (pinned, built by `scripts/stitch.sh`)
   proposes 100 abstractions of arity ≤ 3 over the proof bodies (theorem headers excluded), with
   no curried bodies or metavariables, so that abstractions are full applications.
4. **Check, in Stitch's order.** For each abstraction:
   * abstractions rejected earlier are inlined into it (Stitch builds on its own earlier results);
   * trivial ones are skipped: a bare tactic leaf, one constant applied to the arguments (an alias),
     or binders around a bare argument;
   * the body is printed with arguments `x₁ … xₖ` (in order of appearance, else reversed, so that an
     argument can occur in the type of a later one; an argument standing for a binder body is a
     function and is eta-expanded) and elaborated **without an expected type**; what is left open is
     moved out of the arguments' scope and generalized into implicit / instance parameters
     (`abstractMVars`). It must be a proof — data abstractions would turn terms in statements into
     definitions that elaboration must unfold — with no implicit proof parameters;
   * it is added as a theorem (kernel check), and its printed declaration must round-trip;
   * every proof containing the pattern is rewritten and round-tripped with `open Paclib.Learned`; a
     proof that fails keeps its previous form;
   * it is **kept only if at least two proofs use it and the characters it saves in them exceed the
     size of its own declaration** (a description-length criterion, as in DreamCoder). Without this
     criterion (`--no-mdl`) the slice keeps 8 lemmas instead of 5 (at the time of that comparison)
     and the total is *larger* (416,991 vs 416,776), because the extra lemmas cost more than they
     save.
5. **Output.** `deprecated/Learned/{Toy,Slice}.lean` (the learned library; `lake build` and CI build
   both), `DIR/MODULE.m1b.lean` (all proofs, rewritten where it paid, for review) and
   `DIR/compress.json` (all numbers below, every candidate with the reason it was rejected, and
   examples). Names follow SPEC §5.4: built from the head constants of the conclusion and the
   hypotheses, made unique, and never the name of an existing root constant.

## 3. Results

Source size is characters with whitespace runs collapsed (SPEC §5.1), of the proof bodies as the
normal form prints them (CSE-only, the M1a default); *after* includes the learned library.

| corpus | theorems | compressed | rewritten | before | after (proofs) | library | after (total) | change |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| toy | 122 | 116 | 0 | 7,679 | 7,679 | 0 | 7,679 | 0.0% |
| slice | 735 | 669 | 91 | 418,012 | 413,849 | 944 | 414,793 | −0.77% |
| slice, written theorems only | 331 | | 4 | 44,142 | 44,039 | | | −0.23% (before the library) |

Per file (slice; "written" = theorems with a proof in the source file; the rest are generated by
`to_additive`, order duality, structure commands, …):

| file | theorems | written | rewritten (written) | before | after | written: before → after |
|---|---:|---:|---:|---:|---:|---|
| Mathlib.Order.Lattice | 121 | 34 | 8 (2) | 241,473 | 241,153 | 22,178 → 22,138 |
| Mathlib.Logic.Relation | 176 | 156 | 0 (0) | 28,825 | 28,813 | 15,769 → 15,769 |
| Mathlib.Algebra.Group.Basic | 438 | 141 | 83 (2) | 147,714 | 143,883 | 6,195 → 6,132 |

Toy per file: Logic 3,247, Nat 1,528, List 2,347, Shared 557 — all unchanged. Stitch proposed 75
toy abstractions; the 15 that survived elaboration and rewriting (e.g. `Iff.intro` of two
lambdas in 11 proofs, `Or.elim` with an `Or.inr` branch in 9) save at most 76 characters each,
less than their declarations cost (51–131 characters): the toy proofs are short and already printed
with notation, so the toy library is empty (it is still generated and diffed in CI, which runs the
whole pipeline).

Run time: slice ~4 min (mostly the baseline and per-proof round trips), toy ~3 s.

## 4. The top 20 abstractions

The 7 abstractions that were kept (all slice), in the order Stitch found them, with their Lean text
as generated in `deprecated/Learned/Slice.lean`. "Proofs" is the number of proofs whose final form uses
the lemma (a later lemma can take over uses: `of_eq_2` was introduced in 76 proofs, and 54 of those
now go through `eq_of_eq_of_eq` and `eq_of_eq_2`, which are built on it); "saved" is what the
lemma saved in the proofs when it was accepted.

| # | lemma | proofs | files | saved |
|---|---|---:|---:|---:|
| 1 | `of_eq_2` | 22 (+2 lemmas) | 1 | 1,695 |
| 2 | `eq_of_eq` | 58 | 2 | 828 |
| 3 | `eq_of_eq_of_eq` | 44 | 2 | 750 |
| 4 | `eq_add_of_eq_of_eq` | 28 | 1 | 348 |
| 5 | `eq_ite` | 2 | 1 | 156 |
| 6 | `of_iff` | 6 | 2 | 200 |
| 7 | `eq_of_eq_2` | 10 | 1 | 174 |

```lean
theorem of_eq_2 {α : Sort _} {β : Prop} (x₁ : α) (x₂ : β = (x₁ = x₁)) : β :=
  of_eq_true (x₂.trans (eq_self x₁))

theorem eq_of_eq {α β γ : Sort _} {a b : α} (x₁ : α → β → γ) (x₂ : a = b) (x₃ : β) : x₁ a x₃ = x₁ b x₃ :=
  congrFun' (congrArg x₁ x₂) x₃

theorem eq_of_eq_of_eq {α : Sort _} {a b : α} (x₁ : α) (x₂ : a = x₁) (x₃ : b = x₁) : a = b :=
  Paclib.Learned.of_eq_2 x₁ (congr (congrArg Eq x₂) x₃)

theorem eq_add_of_eq_of_eq {α β : Type _} {a b : β} {γ : Type _} [HAdd α β γ] {c : γ} (x₁ : α) (x₂ : a = b) (x₃ : x₁ + b = c) : x₁ + a = c :=
  (congrArg (HAdd.hAdd x₁) x₂).trans x₃

theorem eq_ite {α : Sort _} {β : Prop} [Decidable β] (x₁ x₂ : α) (x₃ : β) : (if β then x₁ else x₂) = x₁ :=
  ite_eq_left_of_eq_true x₁ x₂ (eq_true x₃)

theorem of_iff {α β : Prop} (x₁ : Prop → Prop) (x₂ : α ↔ β) (x₃ : x₁ β) : x₁ α :=
  by rw [x₂]; exact x₃

theorem eq_of_eq_2 {α : Sort _} {a : α} (x₁ : α) (x₂ : a = x₁) : x₁ = a :=
  Paclib.Learned.of_eq_2 x₁ (congrArg (Eq x₁) x₂)
```

Only 7 of Stitch's 100 candidates were kept, so the rest of the top 20 are the strongest
**rejected** candidates (by Stitch's utility), with the reason. Counts over all 93 rejected: 44 did
not elaborate into a proof lemma, 32 were trivial, 15 did not pay for themselves or did not
round-trip at their uses, 2 did not print back.

| # | pattern (Stitch, slightly simplified) | uses | why not kept |
|---|---|---:|---|
| 8 | `@PartialOrder.toPreorder #1 (@SemilatticeInf.toPartialOrder #1 #0)` | 175 | data (an instance path), not a proof |
| 9 | `Eq.mpr (id (congrArg _ #2)) (Eq.mpr (id (congrArg _ #1)) #0)` — two `rw` steps | 222 | a rewrite needs its goal: no lemma without the motive |
| 10 | `sub_eq_add_neg #1 #0` | 107 | alias of one constant |
| 11 | `@forall_congr (∀ a, _) (fun a => #2) (fun a => #1) #0` | 9 | lemma fine; 0 of 5 uses round-trip |
| 12 | `@Preorder.toLE #0 (#8 #1 #0)` | 111 | data |
| 13 | same as 11 with another binder | 8 | 0 of 4 uses round-trip |
| 14 | `fun a => #1 #0` (a binder) | 49 | trivial |
| 15 | `#9 (Eq.refl #2) #1 #0` | 109 | rewrite steps (as 9) |
| 16 | `@forall_congr Type (fun a => #2) (fun a => #1) #0` | 22 | 0 of 7 uses round-trip |
| 17 | `#1.trans #0` | 214 | alias (printed `h.trans h'` already) |
| 18 | `Eq.mpr (id (congrArg #2 #1)) #0` — one `rw` step with its motive | 107 | 16 of 170 uses round-trip; saves 0 |
| 19 | `Relation.ReflTransGen #2 #1 #0` | 39 | alias (data) |
| 20 | `#9 Iff.rfl (propext #1) #0` | 29 | rewrite steps (as 9) |

## 5. Before / after

All from `data/slice-m1b/*.m1b.lean` (each rewritten proof round-tripped through the kernel).

`comp_add_left` (Algebra.Group.Basic), two lemmas stacked:

```lean
-- before (M1a normal form)
  funext fun z =>
    of_eq_true ((congrArg (Eq (x + (y + z))) (add_assoc x y z)).trans (eq_self (x + (y + z))))
-- after
  funext fun z => eq_of_eq_2 (x + (y + z)) (add_assoc x y z)
```

`ite_add_zero` (Algebra.Group.Basic), `eq_ite`:

```lean
-- before
      of_eq_true
        ((congr (congrArg Eq (ite_eq_left_of_eq_true (a + b) 0 (eq_true h)))
              (congr (congrArg HAdd.hAdd (ite_eq_left_of_eq_true a 0 (eq_true h)))
                (ite_eq_left_of_eq_true b 0 (eq_true h)))).trans
          (eq_self (a + b))))
-- after
      of_eq_true
        ((congr (congrArg Eq (eq_ite (a + b) 0 h))
              (congr (congrArg HAdd.hAdd (eq_ite a 0 h)) (eq_ite b 0 h))).trans
          (eq_self (a + b))))
```

`Function.update_inf` (Order.Lattice), `eq_of_eq_of_eq` (the last step of a `simp` proof of an
equation: rewrite both sides to the same term):

```lean
-- before
          (fun a b =>
            of_eq_true
              ((congr (congrArg Eq (update_self j (min a b) f))
                    (congr (congrArg min (update_self j a f)) (update_self j b f))).trans
                (eq_self (min a b))))
-- after
          (fun a b =>
            eq_of_eq_of_eq (min a b) (update_self j (min a b) f)
              (congr (congrArg min (update_self j a f)) (update_self j b f)))
```

`sub_sub_sub_eq` (Algebra.Group.Basic), `eq_add_of_eq_of_eq` and `eq_of_eq` inside a `simp` proof of
`a - b - (c - d) = a + d - (b + c)`:

```lean
-- before
              (((congrArg (HAdd.hAdd (a + -b))
                        ((neg_add_rev c (-d)).trans (congrFun' (congrArg HAdd.hAdd (neg_neg d)) (-c)))).trans
                    (add_left_comm (a + -b) d (-c))).trans
-- after
              ((eq_add_of_eq_of_eq (a + -b)
                    ((neg_add_rev c (-d)).trans (eq_of_eq HAdd.hAdd (neg_neg d) (-c)))
                    (add_left_comm (a + -b) d (-c))).trans
```

`div_eq_div_iff_mul_eq_mul` (Algebra.Group.Basic, printed without notation), `of_iff` replaces
`Eq.mpr (id (congrArg (fun x => …) (propext h)))`:

```lean
-- before
  Eq.mpr
    (id
      (congrArg (fun (x_1 : Prop) => Iff x_1 (Eq (HMul.hMul a d) (HMul.hMul c b)))
        (propext div_eq_iff_eq_mul)))
    (…)
-- after
  Paclib.Learned.of_iff (fun x_1 => Iff x_1 (Eq (HMul.hMul a d) (HMul.hMul c b))) div_eq_iff_eq_mul
    (…)
```

## 6. Mathematics or boilerplate? An honest assessment

**All seven learned lemmas are Lean boilerplate; none is a mathematical pattern of the slice.**

* `of_eq_2`, `eq_of_eq_of_eq`, `eq_of_eq_2` are the closing steps of `simp` proofs:
  `of_eq_true (h.trans (eq_self _))` ("the goal rewrote to `x = x`"), and its two-sided and
  symmetric variants. They are general facts about equality (`eq_of_eq_of_eq` is `h₁.trans h₂.symm`).
* `eq_of_eq` is `congrFun (congrArg f h) x` and `eq_add_of_eq_of_eq` is congruence of `x + ·`
  followed by transitivity: the congruence steps `simp` emits when it rewrites under a function.
* `eq_ite` is `if_pos` in the form `simp` produces it (`ite_eq_left_of_eq_true … (eq_true h)`).
* `of_iff` is `propext`-rewriting (`h ▸ p` for an `Iff`), i.e. a `rw` step that is printed without
  notation.

The candidates that came closest to mathematics were rejected: chains such as
`neg_add_rev`/`neg_neg`/`add_comm` in `Algebra.Group.Basic` (each with 3–10 uses, failing to
elaborate generically or saving less than they cost), and `Subrelation.antisymm (EqvGen.eqvGen_le _)
(EqvGen.eqvGen_mono _)` in `Logic.Relation` (4 uses, verified, saves 100 characters against a
233-character declaration).

Why compression finds so little here, and what it suggests for M2:

1. **The normal form already compresses the common structure.** The largest raw patterns are
   rewrite steps, anonymous constructors and projections, which are printed as `rw [h]`, `⟨a, b⟩` and
   `h.trans h'`; a lemma call is longer than the notation. Pure rewrite chains cannot become lemmas
   at all without their goal (the motive).
2. **What is left is generated code.** 87 of the 91 rewritten proofs are declarations with no source
   proof (`to_additive` translations, order duals, structure projections); their proofs are
   elaborated `simp` terms, which step leaves cannot cover because there is no `simp` call to keep.
   Restricted to the 331 written theorems, the reduction is 103 characters (−0.23%).
3. **The written proofs in this slice are short and already factored by Mathlib.** The repeated
   mathematics lives in Mathlib's own lemmas, which the proofs call by name.

Natural next steps: compress at the level of the printed tactic/term syntax (so that `rw` chains and
`simp` lemma sets can be abstracted as tactic macros, using the recorded lemma sets), treat generated
declarations separately (or recover their `simp` calls from the source declaration they were
generated from), and use a larger slice where the same argument is actually repeated.
[M1c.md](M1c.md) does the first and the last of these: tactic-level compression over 3,832 written
theorems saves 0.41%.

## Limitations

* 66 slice normal forms (9%) are not compressed because they do not round-trip outside their file
  (unexported matchers, `simp` with a file-local simp set); they are counted unchanged in "after".
* Stitch is run once; rejected abstractions are inlined into later ones, but Stitch is not re-run
  on the rewritten corpus, so it never searches around what was rejected.
* Lemma names are mechanical (`of_eq_2` exists because `of_eq` is already a root constant).
* The Stitch cost model approximates printed length per token; the acceptance decision uses the
  exact printed sizes.
