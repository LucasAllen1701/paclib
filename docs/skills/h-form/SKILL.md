---
name: lean-h-form
description: Put Lean 4 proofs into H-form (have steps, then show and a proof of the goal, with obtain and choose below the show and no nested steps), by hand or with the paclib metaprogram; strict one-call level on request.
---

# Putting Lean proofs into H-form

H-form is the proof shape of the E1 experiment in `paclib` (SPEC.md §6, docs/E1.md). The owner's
definition of 2026-12-20 is the default. The earlier one-call definition is kept as the **strict
level**, used only when asked.

## The definition

A proof in H-form is a list of **steps**, then `show [goal]` and **a proof of the goal**:

```lean
  have s₁ : A := by unfold f; simp; omega         -- leaf proof: any goal tactics
  have s₂ : ∀ y, P y → Q y := fun y hy => by grind   -- for every witness, not for the one of `s₁`
  show G
  obtain ⟨x, hx⟩ := s₁                            -- below the `show`
  exact ⟨x, s₂ x hx⟩                              -- one tactic after it
```

- **Steps:** `have`, `let`, `set`, `intro`, and `rintro` that only names things.
- **`obtain` and `choose` are not steps** (the owner, 2026-12-27, SPEC §6.3). They stand below the `show`, and so do `rcases h with ⟨x, hx⟩`,
  `rintro ⟨x, hx⟩` and `have ⟨x, hx⟩ := h`. Before the `show`, prove what is required of the witness in `have` steps, for all
  elements of the type that satisfy the hypotheses: `have s (x : α) (hx : P x) : Q x := …`, used as `s x hx`.
  - Give a step only the hypotheses it uses, and for a family `∀ i, …` only the instance it uses (`hv : P (v i)`).
  - For `choose f hf using h`, the steps are for every function `f` that satisfies `hf`.
  - A `let` built from the witness becomes a function of it: `let w (v : Fin s → A) : Fin t → A := …`.
  - `obtain ⟨x, hx⟩ : ∃ x, P x := by …` states a new fact: `have ex : ∃ x, P x := by …` first, then `obtain ⟨x, hx⟩ := ex`.
  - `obtain h | h := e` is a split, and `obtain rfl := e` is a `subst`. Both are goal tactics.
- **Names.** A step is called `h_` and the naming tool's name for its statement: `have h_pow_pos : 0 < a ^ n` (SPEC §6.3). If that is too long,
  use `h1`, `h2`, …. A step that proves the goal in one case is named after the case (`h_of_not_reachable`). `lake exe paclib steps --out FILE MODULE` finds the names, and `scripts/hform/run.py` puts them in.
- **Leaf proofs.** A step's proof and the proof of the goal can be any tactics on the goal, with
  five limits:
  1. no steps of their own;
  2. no tactic that rewrites a hypothesis and leaves the goal open (`simp at h`, `rw [R] at h`,
     `specialize h x` all become steps);
  3. every arm of a split and every bullet is **one `exact`** (or `rfl`), after any `intro`s, `obtain`s and `choose`s, and not
     `exact by …`. Every other arm or bullet becomes a step, also when it is a single `simp` (the owner, 2026-12-28);
  4. the `exact` of an arm or bullet **builds no proof inside** (the owner, 2026-12-28; SPEC §6.3). It applies one step, hypothesis or lemma to
     things that have names: `exact foo x hx`. A `fun` that proves something, a `by` block, `h x hx` and `h.symm` inside it are facts without a
     name. If the fact holds for the whole proof, it gets its own `have`: `exact (foo fun j _ => hf j).mp h i hi` becomes
     `have h_foo : ∀ i ∈ s, f i = 0 := (foo fun j _ => hf j).mp h` and `exact h_foo i hi`. If it depends on the case, the case becomes the step:
     `exact Or.inl (h_a hx)` becomes `have h_of_mem (hx : x ∈ s) : A ∨ B := Or.inl (h_a hx)` and `exact h_of_mem hx`;
  5. what follows an `obtain` or a `choose` is **one tactic**, after any further `intro`s, `obtain`s and `choose`s. The rest becomes steps.
- **Tactics that change hypotheses and the goal.** Split them when you can: `simp at h ⊢` becomes a
  step for `h` plus `simp` on the goal. Ones that cannot be split (`subst`, `cases h`, `simp_all`,
  `contrapose`) stay in the proof of the goal.

### The procedure (apply until nothing changes)

1. Put the proof of every existing `have` into H-form (recursively).
2. Turn each bullet into `have s : [its goal] := [its proof]`. Treat the arms of a split
   (`cases`, `induction`, `rcases` with `|`, `match`, `by_cases`) like bullets: each arm becomes a
   step closed over its case variables and hypotheses (`∀ n, P n → P (n + 1)` for a `succ` arm),
   and the arm becomes `exact s n ih`.
3. Turn each tactic that changes a hypothesis into a step for the changed hypothesis. The old one
   stays.
4. Replace tactics that are a proof term (`intro`, `apply`, `exact`, `ext`, `use`, `constructor`,
   `by_contra`) by `refine` with that term. The goals it leaves are bullets.
5. Write `show [goal]` after the steps, and move the tactics that change the goal, and every `obtain` and `choose`, into its proof. The
   steps that used the witness are stated for every element that satisfies the hypotheses.
6. Hoist nested steps to the top, adding the variables and hypotheses they use (`∀ x, hx → …`).
7. Remove steps nothing uses.

### The strict level

The same shape, but each step and the final line are **one call**:

- a single tactic (`grind [L]`, `simp [L]`, `simpa [L] using e`, `omega`, `lia`, `exact e`,
  `rwa [R] at h`, …);
- or a split whose arms are each one call;
- or `refine`/`apply` followed by one bullet per goal, each one call;
- or a term of at most 100 characters, or one whose `by` parts are each one call.

Under the strict level, `convert`, `unfold`, `simp_rw` and tactic chains must be folded into one
call or stated as facts (see *Stating intermediate facts*).

Lemmas whose names start with `e1_` are hoisted helpers, and the scorer leaves them out. Do not
count a theorem as converted by moving a proof that is not in H-form into an `e1_` lemma.

## Workflow

For any file or folder, start with the command (SPEC §6.5): `python3 scripts/hform/run.py PATH...`. It does steps 1 and 2 below,
checks that the file compiles with the same statements, and lists what is left for step 3. It also asks for the `show` after the
steps. Read its results: often a shorter step or a one-line term does the same, a hypothesis `∀ i, …` can sometimes be one instance,
and a step that got no name (`h1`) can use one. Steps 1 and 2 as written are for the working copies of the E1 experiment.

1. **Measure.** Score the module from the repo root (`export PATH=$HOME/.elan/bin:$PATH`):
   `python3 scripts/e1/score.py .lake/e1/src MOD`. It prints `MOD hform strict total` and writes
   per-theorem records (`hform`, `why`, `strict`, `whyStrict`) to `/tmp/score-MOD.json`. The reason
   names the first thing that fails, for example `in a step: nested step (line N)`,
   ``arm or bullet that is not an `exact` ``, ``arm or bullet whose `exact` builds a proof inside`` or `hypothesis rewrite in a proof`. erdos_613 needs more than
   6 GB, so run it on its own with `PACLIB_HF_MEM_KB=11000000`.
2. **Try the metaprogram first.** List the theorem names in `data/e1/hform/MOD.only` (one per
   line), then run `python3 scripts/e1/hform.py MOD`. It rewrites each theorem it can, checks the
   new proof in Lean, and keeps it only if the whole file still compiles. Set
   `PACLIB_HF_DEBUG=1` (or `=2`) to see why a theorem failed. To run on one theorem without touching
   the working copy:
   `PACLIB_SOURCE_ROOT=ROOT lake env .lake/build/bin/paclib hform --only FILE --out OUT.json MOD`.
3. **Convert the rest by hand** with the patterns below. Edit the file, then compile it with
   `lake env lean path/to/File.lean` and re-run the scorer. Keep a theorem's statement exactly as
   it was.
4. **Skip what is not easy.** Long case analyses, five-part `calc` proofs and proofs whose facts
   are hard to state are usually not worth it. Record each skipped theorem with a one-line reason.
5. **Record.** Add a section to docs/E1.md with the count before and after, what was converted,
   what was skipped and why, and any pattern that could be mechanized. `.lake` is not in git, so
   save hand edits as a diff under `docs/`.

## Stating intermediate facts

This is how hypothesis rewrites become steps (rule 3), and, at the strict level, how tactic chains
become one call each. When a run of tactics transforms the goal or a hypothesis, state what
holds after each meaningful stage as a `have`, prove it with one call, then close with one call
that uses those facts. To find the facts, put the cursor after each tactic (or use
`PACLIB_HF_DEBUG=2`, or a temporary `trace_state`) and read the goal. State it in source syntax and
check that it elaborates back to the same statement. Watch numerals (`(2:ℕ)` rather than
`OfNat.ofNat 2`), coercions and implicit arguments.

| Original | H-form |
|---|---|
| `unfold d; rw [a]; rw [b]; …; grind [L]` | `have hdef : d x = <unfolded, rewritten> := by simp only [d, a, add_comm]`, then one step per later fact (`have hbit : … := by rw [b, c]`), then `simpa only [hdef, hbit] using hfin` |
| `convert! h.lemma _; change …; simp_rw [defs]` | `have hlt := h.lemma c`, one have per atom the `simp_rw` rewrote (`have hB : dist B c = r := cfg.B_mem_circumsphere`), then `rwa [hB, hC, max_self] at hlt` |
| `convert! refl _ using 1; rw [e₁, e₂]` | `have e₁ := …`, `have e₂ := …`, then `e₁ ▸ e₂ ▸ refl _` |
| `simp_rw [defs]; ext i; fin_cases i <;> rfl` | state the definitional facts (`have hQ : cfg.symm.Q = cfg.P := rfl`), then `simp [defs, hQ, hP]` |
| `intro h; simp_all [L]; omega` inside a step | state the computed fact (`have hsum : ∑ … = 88 := by simp [Fintype.sum_sum_type, L]`), then `lia` |
| induction `succ` arm with an `rw` chain about cardinalities | steps `hsplit` (split the range), `hdisj`, `hcard` (card of the union), the fact for each block, then a final `lia` (it treats the cards as atoms) |

## Syntactic patterns

- **A `by` block inside a have that has its own haves:** move its haves and lets into the
  outer proof, before the `have`, which is then closed by the block's last call. Check first that
  no moved name shadows a hypothesis used later.
- **One-arm `cases e with | intro x => …`:** a step for the arm's body, for every `x`, then `obtain ⟨x⟩ := e` below the `show`.
- **`haveI h : T := by rw [...]; exact e; h.subset …`:** state the un-rewritten fact
  (`have h' : T' := e`), give the reordering of a set literal as a subset step
  (`by simp [Set.insert_subset_iff]`), and close with `h'.subset hsub`.
- **Final `rwa [e] at h` with a bullet for its side goal:** make the side goal a have, then
  `exact (lemma side).mp h`.
- **`fun n => by match n with | 0 => exact a | …`:** the term `fun n => match n with | 0 => a | …`.
- **`rwa [e] at h` as a term:** `e ▸ h`.
- **`congr; ext; simp; constructor` on a filter:** `Finset.filter_congr` with a pointwise fact.
- **A multi-tactic membership proof:** a `Finset.mem_filter.mpr ⟨…⟩` term.
- **An induction inside a step:** an `e1_` lemma whose proof is the split, with one call per arm.
- **`rw [R]` that leaves side goals:** prove the side goals first and pass them as arguments,
  `rw [R (by call₁) (by call₂)]`. `rw [a, b]` puts `b`'s side goals first.
- **`convert e`:** try `simpa using e`, then `simpa [d] using e` with this file's definitions
  unfolded. If neither works, state the goals `convert` leaves as haves and close with
  `simpa [h₁, h₂] using e`.

## Pitfalls

- `simp [h]` can normalize terms in ways that break later steps (`Fin.ofNat` turns into a cast).
  Prefer `simp only [...]` with the exact lemmas.
- `decide` fails when a relation is decided classically (`propDecidable`).
- A statement with a `match` or a local instance may print but not elaborate back. Name the
  `let`-bound function (`E' n`) rather than unfolding it.
- Replacing a textbook proof with a library one-liner (for example `ENNReal.tsum_prod`) changes the
  proof instead of factoring it. Flag it rather than doing it.
- Every edited file must compile with no errors before you count it.
