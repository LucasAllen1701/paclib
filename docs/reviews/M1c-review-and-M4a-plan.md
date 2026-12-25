# Review of M1c, and whether to do M4a next

*Independent check of PR #7 (merged into `main` at 7004b77), `docs/M1c.md`, `docs/M1b.md` and `SPEC.md`. No code was changed.*

## 1. Bottom line

* **The M1c work is sound.** The numbers add up, the corpus really is what it says, generated copies (`to_additive` and friends) really are excluded, the "pay for yourself" rule is applied as described, and every rewritten proof was compiled by Lean, both on your laptop and in CI (both CI jobs green on the PR and on `main`). I found one typo in the write-up and one small gap in what was searched. Neither changes the conclusion.
* **The four learned macros are what the write-up says they are.** Two are real mathematics but only used inside one file, one is a real proof technique used in one file, and one is Lean plumbing. None is a cross-cutting pattern.
* **The no-go for M2 is justified.** Two different experiments (proof terms in M1b, tactic scripts in M1c) both found under about 1% of shared structure in Mathlib. M2 would be searching with a library that has almost nothing in it.
* **M4a is a sensible next test, with one caveat.** The repetition that does exist is between sibling *statements* (8 interval versions of one fact, `WithTop`/`WithBot` twins, `<`/`≤`/`>`/`≥` families), and M4a is the step in the spec aimed at exactly that. The caveat is that most of these families vary in a *definition* (like `Ici` vs `Iic`), not in a *type* (like `ℕ` vs `ℤ`). Generalizing over a definition needs an extra assumption that ties the variants together, which drifts toward M4b (constructions). So M4a should start with a cheap census that measures which kind of family dominates before building anything heavy.
* **Recommendation: do M4a, in two stages with a fixed pass/fail bar** (section 7), keeping "rerun on a less curated corpus" as the fallback if M4a is inconclusive. A ready-to-paste prompt is in section 8.

## 2. What M1c did, in plain words

M1b looked for repeated pieces inside the *compiled* proofs and found almost nothing useful. M1c looked one level up, at the tactic text people actually type (`rw [...]`, `simp [...]`, short runs of tactics), across a much bigger slice: 123 Mathlib files on order theory and ordered algebra, 3,832 hand-written theorems. Whenever the same piece of tactic text appeared in at least two proofs, it tried turning it into a named shortcut (a macro). A shortcut was only kept if it saved more characters across its uses than it cost to define. Then every Mathlib file that used a shortcut was recompiled to prove nothing broke.

Result: 4 shortcuts kept, total size down 0.41%. Even with every assumption tilted in favour of finding things (3-letter names, longer windows, no compile check), the ceiling is 1.22%, and only 0.40% comes from shortcuts used in more than one file.

## 3. Are the numbers sound?

| Check | What I did | Result |
|---|---|---|
| Corpus size | Downloaded the same 123 files of Mathlib v4.36.0 and counted `theorem`/`lemma` declarations myself with a separate, cruder script | 3,833 vs 3,832 reported, and about 229k vs 225k characters of proof text. Spot checks match exactly (e.g. 162 in the pointwise-interval file, 129 in `Order.Basic`). |
| Exclusions | Read the extractor (`Paclib/Tactic/TacticScripts.lean`) | Only `theorem`/`lemma` commands written in the source are recorded, so `to_additive`, `to_dual`, `simps` copies are excluded by construction. Files with 0 theorems (e.g. `Algebra.Order.Monoid.Prod`) really do have none. |
| Size-saving rule | Read `scripts/m1c/compress.py` | Saving = characters removed from proofs minus the full size of the shortcut's definition, at least 2 proofs, uses may not overlap, greedy re-scoring. Matches the write-up and M1b's rule. |
| Arithmetic | Re-added the tables | 744 + 372 + 266 + 200 = 1,582 characters saved; library 252 + 158 + 123 + 129 = 662; net 920 = 0.41%. The 32 rewrites in `edits.json` match the 8 + 6 + 14 + 4 uses. **Typo:** the §1 total row says "224,820 + 662 = 224,482"; it should be **223,820** + 662 (the per-file appendix sums to 223,820). |
| Compile / kernel check | Read `check.py` and CI | CI re-applies the 32 rewrites to the pinned Mathlib sources, refuses if the source text no longer matches, and compiles every rewritten file with Lean. Compiling with Lean includes the kernel check. Both jobs passed. |
| Do the shortcuts exist in Mathlib? | Looked at the source | Yes, e.g. the `image_comp` two-liner appears verbatim in 8 consecutive theorems (`image_const_div_Ici` … `_Ioo`). |

**One gap.** M1c only searched inside `by` blocks. About 47% of the proof text is term-mode proofs (one-liners without `by`), and these were never searched at the source level in this bigger corpus (M1b searched terms, but on a smaller 3-file slice). My own rough estimate of what exact duplicate term proofs could add is about 0.5% at most. So the overall picture stays "about 1–2% at best", and the conclusion does not change.

## 4. Real patterns or boilerplate?

| Shortcut | Uses | What it really is | Verdict |
|---|---|---|---|
| `pac_have_image_comp` | 8, one file | "dividing `a` by `x`" is "invert, then multiply by `a`", copied into 8 interval versions | Real maths, but one fact copied 8 times. A lemma would be the right fix, not a macro. |
| `pac_have_mulLeftMono_of` | 6, two files | derives two typeclass facts from stronger ones | Lean plumbing |
| `pac_cases_coe_add` | 14, one file | split `WithTop`/`WithBot` values into "infinity" and "ordinary" cases, then simplify | A genuine technique, but only recurs because Mathlib writes every fact twice (top and bottom) |
| `pac_apply_le_antisymm2` | 4, one file | half of "the sup over `j < i` equals the sup over all `i`", and its `≤`/`>`/`≥` versions | Real maths, one family of 4 neighbouring lemmas |

I agree with the write-up's reading: what repeats is copy-paste between sibling lemmas in the same file, not a reusable pattern across Mathlib. Across files, only plumbing repeats.

## 5. Is the no-go for M2 justified?

Yes.

* M2 (wake) searches for shorter proofs using the learned library as its vocabulary. With a library of 4 macros and 7 boilerplate lemmas, that search would mostly be ordinary proof search with Mathlib's own lemmas, which is what LLM provers do, and the spec lists competing with them as a non-goal.
* By the spec's own gate, M1 hasn't passed: its exit needs "measurable source-size reduction on both corpora", and the toy corpus gave 0% and Mathlib under 1%.
* The result is about **Mathlib**, which the spec already flagged as a risk (R8: "Mathlib is already well factored"). It does not show the DreamCoder idea is wrong in general, only that Mathlib's proofs are short (median 38 characters) and already well factored by its reviewers.

## 6. M4a: what it is and whether it makes sense now

**What it is.** In the spec, M4a means "statement anti-unification": line up theorem *statements* (not proofs) that look alike, find the general statement they are all instances of, prove that once, and turn each original into a one-line consequence. For example, 8 statements "the image of interval X under `x ↦ a / x` is interval Y" could become one general theorem plus 8 one-liners. The originals stay (the spec's "file level is additive" rule), so nothing that uses them breaks.

**Why it fits the data.** M1c's main finding was that repetition sits between neighbouring statements. A quick census of my own (crude, by text) finds that about 21% of the 3,833 theorems belong to a same-file family whose statements are identical up to swaps like `Ici`↔`Iic`, `⊤`↔`⊥`, `<`↔`≤`, `left`↔`right`. That's a lot more raw material than M1c had.

**The catch.** The spec's example for M4a is "the same statement for ℕ, ℤ, ℚ", where the general version just ranges over a type with a typeclass (Lean can work that out). But in this corpus most families vary in a *definition* instead: `Ici` vs `Iic`, `WithTop` vs `WithBot`, `<` vs `≤`. "For any interval-maker `I`, …" is usually false without an extra assumption that says how `I` behaves. Finding that assumption is the hard part, and it overlaps with M4b (constructions). Also, each general theorem costs characters to state, so small families won't pay for themselves (my crude estimate puts the ceiling around 10% before that cost, and realistically a few percent after).

So M4a is the right *question*, but it should first measure how many families are the easy kind (type varies) versus the hard kind (definition varies), and stop early if the material isn't there.

## 7. A clear pass/fail bar for M4a

Same 123-file corpus, and the same headline metric as M1c (proof text plus the new library, in characters), so the numbers compare directly.

**Gate (must hold):** every general theorem and every rewritten proof compiles; CI recompiles them, as in M1c.

**Stage A, census (stop early if it fails):** if fewer than **5%** of written theorems fall into families of 3 or more members whose shared statement keeps most of the structure, stop and report a fail. There's no point building Stage B.

**Stage B, verdict:**

* **Pass** if all of these hold:
  1. net saving of at least **2%**: about 5× M1c's real result, and clearly above its 1.22% best case, so it shows statements find something tactics can't;
  2. at least **10** general theorems kept, each used by 3 or more originals;
  3. at least **3** of them used in 2 or more files;
  4. in a review of the top 10, at least **5** are real mathematics, not plumbing (whether or not Mathlib already has the general version; that's reported separately).
* **Fail** if the net saving is under **1%**, or fewer than 5 general theorems are kept.
* **Inconclusive** in between: before deciding, rerun the census on a less curated corpus.

Also reported, but not part of the pass: how many families were skipped because they need an extra assumption (this tells us whether M4b is the real next step), and how much statement text could be removed later if the originals became aliases.

## 8. Prompt for Claude Code on the laptop

Paste everything inside the box.

````text
Milestone M4a of paclib: statement-level generalization ("statement anti-unification"),
run as a measured experiment with a pass/fail bar fixed in advance.

Context. Read SPEC.md (§2.1 View B, §5.7, §5.7.1, §8 M4), docs/M1b.md and docs/M1c.md first.
M1b (terms) and M1c (tactic text) both found under ~1% shared structure in Mathlib; M1c found
that what repeats is sibling *statements* in the same file (8 interval variants, WithTop/WithBot
twins, </≤/>/≥ families). M4a tests whether generalizing statements captures more.

Machine and rules.
- Laptop with 8 GB RAM. Use `lake exe cache get`; never build Mathlib from source. Run at most
  3 Lean jobs in parallel (each peaks around 1 GB, as in M1c).
- Work on a new branch, open a PR when done, and merge it once CI is green.
- Only ask me about real design decisions; otherwise pick the option that best fits SPEC.md and
  note the choice in the write-up.
- Keep the M1c corpus (scripts/m1c/corpus.txt, 123 files, written theorem/lemma commands only,
  generated declarations excluded) and the M1c headline metric (characters of proof text after
  `:=`, comments removed, whitespace collapsed, plus the size of the new library) so results
  compare directly with M1c.
- Also fix a typo in docs/M1c.md §1: the total row should read "223,820 + 662 library = 224,482"
  (not 224,820).

Before running anything, add the pass/fail bar below to SPEC.md §8 under M4a, and say in the
write-up that it was fixed before the run.

Stage A: family census (cheap; stop here if it fails).
1. Extract the elaborated statement of every written theorem in the corpus into the paclib IR
   (implicit and instance arguments erased, de Bruijn binders), reusing the M0/M1c extraction.
2. Anti-unify statements to find families: bucket by conclusion shape to keep comparisons cheap,
   compute the least general generalization, and call a group of 2 or more statements a family
   when the generalization has at most 3 holes and keeps at least 70% of each member's IR nodes.
   Search within files and across files.
3. Classify every hole as: type (ℕ vs ℤ …), constant/definition (Ici vs Iic, ⊤ vs ⊥, < vs ≤,
   WithTop vs WithBot …), or other term. Flag families that are order-dual pairs.
4. Report: number of families, theorems covered, and their proof characters, broken down by hole
   kind, by family size (2, 3+), and by within-file vs cross-file; plus 10 example families.
5. Stop rule: if fewer than 5% of written theorems are in families of size 3 or more, stop, write
   up Stage A, and report M4a as a fail.

Stage B: generalize, rewrite, check.
1. For each family (largest expected saving first): build the general statement from the
   anti-unifier with holes as universally quantified arguments. For type holes, infer the
   class assumptions as M1b does (elaborate, then abstractMVars). For constant holes, the plain
   generalization is usually false: try adding at most 3 hypotheses taken from what the members'
   proofs actually use about those constants (the M1c simp sets and rw constants are a good
   source); if that fails, skip the family and record it as "needs a construction (M4b)".
2. Prove the general theorem by, in order: generalizing one member's proof, then
   `simp_all`/`grind`/`aesop` with the hypotheses, with a budget of about 10 s each.
3. Rewrite each member's proof as a one-line use of the general theorem. Statements and names stay
   unchanged (SPEC §5.7.1: file level is additive). Put the general theorems in
   Paclib/Learned/Statements.lean.
4. Keep a general theorem only if at least 2 members use it and the characters it saves in their
   proofs exceed its full declaration size (the M1b/M1c rule). Re-select after reverts, as M1c does.
5. Compile every rewritten corpus file; revert any member that fails. Commit the rewrites as an
   edits file and add a CI step that re-applies them to the pinned Mathlib and compiles them, as
   scripts/m1c/check.py does.
6. For the top 10 kept theorems, check whether Mathlib already has the general statement
   (search by name and with `exact?`) and say so.

Pass/fail bar (same corpus, same metric as M1c).
- Gate: 100% of kept general theorems and rewritten proofs compile, also in CI.
- PASS if all hold: (1) net saving of at least 2%; (2) at least 10 kept general theorems, each
  used by 3 or more members; (3) at least 3 of them used in 2 or more files; (4) in an honest
  review of the top 10, at least 5 are real mathematics rather than Lean plumbing (whether or not
  Mathlib already has them; report that separately).
- FAIL if the net saving is under 1% or fewer than 5 general theorems are kept, or if the Stage A
  stop rule triggers.
- INCONCLUSIVE otherwise; then recommend running the Stage A census on a less curated corpus.

Write-up: docs/M4a.md in the style of docs/M1c.md: corpus, method, Stage A census table,
results table vs M1b and M1c, top 20 general theorems with their Lean text and uses, before/after
examples, an honest "mathematics or plumbing" section, the number of families skipped as
"needs a construction (M4b)", an upper-bound figure for statement text that could be removed
later if members became aliases (reported, not counted), limitations, and a clear
pass/fail/inconclusive verdict against the bar with a recommendation for the next milestone.
Add a scripts/m4a.sh that reproduces the run.
````
