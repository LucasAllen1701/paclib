# The H-formalizer

The H-formalizer puts Lean proofs into *H-form*: a flat list of `have` steps, then `show` and a proof of the goal, with no steps inside steps. The definition is in
[SPEC §6](../SPEC.md#6-h-form), and the tool follows it. So a change to H-form starts there, and not here.

It works on whole files, and Lean checks everything it writes. It finishes about 80 to 90% of proofs, and lists the others with the reason. Those are for a person, or for
Claude with [the skill](skills/h-form/SKILL.md). Every proof in `Paclib/` is in H-form, and CI checks it.

## What it should do

Put every proof of a file into H-form, so that people can read it and the [antiunifier](antiunifier.md) has steps to compare. In particular:

- **No statement changes, and no file breaks.** A new proof stays only if the whole file still compiles.
- **It says what it could not finish**, with the reason.
- **The steps get names** that say what they state, by the rule in [SPEC §6.3](../SPEC.md#63-details). A name that a person chose stays.
- **It need not finish every proof.** The project owner judged 80 to 90% enough for now. The skill covers the rest, and the tool can be improved later.

## An example

```lean
-- before
theorem even_mul_succ (n : ℕ) : Even (n * (n + 1)) := by
  rcases Nat.even_or_odd n with h | h
  · exact h.mul_right _
  · have h2 : Even (n + 1) := by
      obtain ⟨k, hk⟩ := h
      exact ⟨k + 1, by omega⟩
    exact h2.mul_left _

-- after, as the tool wrote it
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

The step inside the second case is now at the top and says what it needs (`h : Odd n`). So it makes sense by itself, and the [antiunifier](antiunifier.md) can compare it with
steps of other proofs.

## Using it

From the root of paclib:

```sh
lake exe cache get                                     # once: Mathlib, already compiled
lake build paclib                                      # the tool, and the modules that your files import
python3 scripts/hform/run.py --check PATH...           # only list the proofs that are not in H-form
python3 scripts/hform/run.py PATH...                   # rewrite them
```

`PATH` is a Lean file or a folder. It may be anywhere, as long as this project's Mathlib has what the file imports. **The files are changed in place**, so commit them first.

| Option | What it does |
|---|---|
| `--check` | Changes nothing. Exits with 1 if a proof is not in H-form |
| `--names all`, `--names no` | Names every step, or none. Without it, only steps called `h`, `h1`, `this` and the like get a name, and a name that a person chose stays |
| `--exclude PATH` | Leaves out a file or folder. Can be repeated |
| `--jobs N` | Files at a time, 4 at most by default. Each needs several GB of memory |
| `--log FILE` | Writes the report as JSON |
| `-Dopt=v` | Options for Lean, as in the project's lakefile |

**If it says "it used too much memory".** The script stops a file at 6 GB, and a file with `import Mathlib` can need more. Import only what the file needs, or allow more:
`PACLIB_HF_MEM_KB=11000000 python3 scripts/hform/run.py --jobs 1 PATH`. The example above needed this.

## How it works

1. Finds the theorems that are not in H-form (`lake exe paclib census`).
2. Rewrites each one by the procedure of SPEC §6.1 (`lake exe paclib hform`). It does not edit the text. It reads what Lean recorded while it checked the proof (for every tactic, the goal before it and the goals
   after it) and writes a new proof from that.
3. Puts the new proofs into the file, and keeps those with which the whole file still compiles.
4. Checks that every theorem is still there with the same statement. If not, the file goes back to what it was.
5. Repeats while there is progress.
6. Names the steps with the [naming tool](naming.md) (`lake exe paclib steps`, SPEC §6.3), again only if the file still compiles.
7. Lists what it could not finish.

The tool is `Paclib/Tactic/HForm.lean`, the step names are `Paclib/Tactic/StepNames.lean`, and `scripts/hform/run.py` runs both.

**Read what it wrote.** It is correct, but often longer than needed. It can make a step that only repeats a hypothesis, or a chain of steps where one would do. In the second
batch of Tau Ceti, 42 of its 103 proofs were changed by hand to be shorter or easier to read.

## How it is tested

**In CI.** Every pull request checks that all proofs of `Paclib/` are in H-form, and those of two case studies (`run.py --check`). This tests the definition that the checker has. No test in CI
runs the rewriting itself. What protects a file there is that Lean compiles each result.

**On other people's files.** The tool was developed on two batches of files and then run on a third that had been held out. These are theorems with tactic proofs, starting from the original files ([E1.md](E1.md) §32):

| Batch | In H-form before | After | Theorems |
|---|---|---|---|
| 1 (development) | 152 | 270 (88%) | 308 |
| 2 (development) | 178 | 327 (86%) | 379 |
| 3 (held out) | 303 | 524 (85%) | 617 |
| 24 further files ([A1.md](A1.md) §6) | 448 | 610 (80%) | 766 |

These numbers do not ask for the `show`, and they count `obtain` and `choose` as steps, as the rule was then. The command above asks for the `show`, with `obtain` and
`choose` below it.

Since then, on proofs that were not in H-form:

| Date | Proofs | Finished by the tool | Notes |
|---|---|---|---|
| 2026-12-27 | paclib's own, first use | 52 of 59 | 37 of the 59 only had no `show`. A minute and a half |
| 2026-12-27 | paclib, after `obtain` and `choose` moved below the `show` | 12 of 14 | written by hand all the same, to keep the statements of the steps short |
| 2026-12-28 | Tau Ceti and abc-lean, first batch | 148 of 158 | 14 of them shortened by hand, and steps in 24 got a better name |
| 2026-12-28 | Tau Ceti's `Fin`, `Nat` and `Finsupp` | 103 of 115 | 29 stayed as they were, 32 got better names, 42 were shortened |
| 2026-12-28 | a copy of 444 files of Tau Ceti | 1,098 of 1,267 | [antiunifier-runs.md](antiunifier-runs.md) §2 |
| 2026-12-28 | paclib, after the rule on facts built inside a case (SPEC §6.3) | 74 of 75 | about 70 steps got a better name, and about 20 statements were shortened |

The later batches from Stacks, CFSG and gln were written in H-form by hand, so they say nothing about the tool.

**The version of 2026-12-28.** Until then the raw output needed much tidying by hand. The new version was compared with the old one on the proofs that PR 53 had put into H-form by tool and by hand:

| Proofs | Before | After |
|---|---|---|
| the 57 of PR 53, which the work was based on | 50 | 56 |
| 56 in 14 Mathlib files picked at random, some of whose failures were then fixed | 47 | 49 |
| 45 in 11 more random Mathlib files, not looked at before (new proofs only, before compiling the files) | 32 | 36 |

The text of the proofs that both versions could do was 41% longer than the hand-tidied text before, and is 8% longer now.

## What it can't do yet

- **Names that get lost** after a case split or an `obtain`.
- **Tactics that rewrite a hypothesis and leave side goals**, and `all_goals` with open ends.
- **A `let` inside a proof**, in some places, and `generalize`, when the new statement is not type correct.
- **Statements that Lean prints in a form it can't read back.**
- **Induction hypotheses that become too general**, and proofs by recursion on the theorem itself.
- **Proofs that are terms with several `by` blocks.** It judges a theorem by the first `by` block, so such a proof is only partly checked.
- **Lean's module system.** A project whose files start with `module` needs a copy without those keywords first: `scripts/au/sources/strip.py` makes one.

The failures that were looked at were gaps in the tool or facts that a tactic uses without naming them (SPEC §6.3), and nothing pointed to a problem with the definition.

## How it came about

It grew out of experiment E1, which asked whether a tool could do to other proofs what had been done to the [Euclid–Euler proof](case-studies/euclid-euler/README.md) by hand. The
first bar was missed, the project owner redefined H-form on 2026-12-20 by the procedure that is in the SPEC now, and the tool was written again for it. [E1.md](E1.md) has every round. The scripts in
`scripts/e1/` belong to that experiment. `scripts/hform/run.py` uses two of them, and is the one to run.
