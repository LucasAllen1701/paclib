---
name: lean-h-form
description: Put Lean 4 proofs into H-form (a flat chain of have/obtain steps, each closed by one call, then one final call), by hand or with the paclib metaprogram, stating intermediate facts where needed.
---

# Putting Lean proofs into H-form

H-form is the proof shape of the E1 experiment in `paclib` (docs/E1.md, SPEC.md §8). A proof is in
H-form when it is:

1. **Steps:** `intro`, `have`, `obtain`, `let` and `set` lines. Each `have` is closed by one call,
   or by a term. A term counts if it is at most 100 characters, or if every `by` block inside it
   is one call.
2. **A final line:** one call, or `show T; call`, or an `exact`/`refine` term whose `by` parts
   are each one call.
3. **No nested steps:** no step's proof has steps of its own.

These count as one call:

- A single tactic, such as `grind [L]`, `simp [L]`, `simpa [L] using e`, `omega`, `lia`,
  `linarith`, `exact e`, `rwa [R] at h` or `rw [R]` (when it closes the goal), `decide`, `norm_num`
  or `positivity`.
- A case split (`rcases`, `obtain`, `cases`, `induction`, `match`, `by_cases`, `split_ifs`,
  `fin_cases`, `interval_cases`) where each arm is one call. An arm may also be a chain of
  `have`/`obtain`/`set`/`let`/`intro` lines followed by one call. `split <;> call` also counts.
- `refine f ?_ ?_` or `apply f`, followed by one bullet per goal it leaves, each one call.
- `intro xs` followed by any of the above, as the proof of a step or as the final line.

These do **not** count as one call:

- a tactic followed by another (`simp at h; exact h`, `unfold d; rw [a]; grind`);
- `convert`, `convert!`, `change`, `simp_rw`, `unfold` or `rw` that leaves goals or side goals
  for later lines;
- bullets after anything other than a split or a `refine`/`apply`;
- a `calc` whose steps are not each one call.

Lemmas whose names start with `e1_` are hoisted helpers. The census leaves them out. Do not count
a theorem as converted by moving a non-H-form proof into an `e1_` lemma, unless the lemma is itself
in H-form or is only a split whose arms are each one call.

## Workflow

1. **Measure.** Run the census on the module to list the theorems not in H-form and why, from the
   repo root with `export PATH=$HOME/.elan/bin:$PATH`:
   ```
   python3 -c "import sys; sys.path[:0]=['scripts/e1','scripts/c1']; import hoist, json
   c = hoist.census('MOD', '.lake/e1/src')
   for h in c['hformList']:
       if not h['hform'] and not h['theorem'].split('.')[-1].startswith('e1_') and not h.get('sorry'):
           print(h['theorem'], '|', h['why'])"
   ```
   The reason names the first block that fails: `step not one call (line N)`, `nested step`,
   `final step not one call` or `non-step tactic X`. erdos_613 needs more than 6 GB. Run it on its
   own.
2. **Try the metaprogram first.** List the theorem names in `data/e1/hform/MOD.only` (one per
   line), then run `python3 scripts/e1/hform.py MOD`. It rewrites each theorem it can, checks the
   new proof in Lean, and keeps it only if the whole file still compiles. Set
   `PACLIB_HF_DEBUG=1` (or `=2`) to see why a theorem failed. To run on one theorem without touching
   the working copy:
   `PACLIB_SOURCE_ROOT=ROOT lake env .lake/build/bin/paclib hform --only FILE --out OUT.json MOD`.
3. **Convert the rest by hand** with the patterns below. Edit the file, then compile it with
   `lake env lean path/to/File.lean` and re-run the census. Keep a theorem's statement exactly as
   it was.
4. **Skip what is not easy.** Long case analyses, five-part `calc` proofs and proofs whose facts
   are hard to state are usually not worth it. Record each skipped theorem with a one-line reason.
5. **Record.** Add a section to docs/E1.md with the count before and after, what was converted,
   what was skipped and why, and any pattern that could be mechanized. `.lake` is not in git, so
   save hand edits as a diff under `docs/`.

## Stating intermediate facts

This is the main technique. When a run of tactics transforms the goal or a hypothesis, state what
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

- **A `by` block inside a have that has its own haves:** move its haves, obtains and lets into the
  outer proof, before the `have`, which is then closed by the block's last call. Check first that
  no moved name shadows a hypothesis used later.
- **One-arm `cases e with | intro x => …`:** `obtain ⟨x⟩ := e`, then the arm's body at top level.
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
