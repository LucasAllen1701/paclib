# The review check

`scripts/review/run.py` compares the library with the version that a branch started from, and looks at every theorem that is new or whose statement changed. It stops what must not go in, and lists what a
person should look at.

## What it should do

Keep the rules for what goes into the library ([SPEC §9.1](../SPEC.md#91-what-goes-in)), as far as a program can, and leave the rest to a person. It is the same check for new mathematics and for what the tools
find in paclib itself ([SPEC §9.6](../SPEC.md#96-how-mathematics-comes-in)).

| It stops the pull request if | It lists for a person to judge |
|---|---|
| `exact?` proves a new lemma from Mathlib | new definitions, with the names chosen for them, and definitions or statements that changed or are gone |
| a new lemma states the same as another lemma of paclib, up to renaming variables and reordering hypotheses, or two files have a lemma with the same name | new lemmas that are a case of another lemma of paclib, and older ones that are a case of a new one |
| anything in the library uses `sorry`, or an axiom that is not one of Lean's three | new lemmas with a hypothesis or variable that the proof does not use |
| a new file is in a folder that `lakefile.toml` does not list, so nothing would build it | new lemmas whose proof rests on a single theorem of Mathlib, because they may be a case of it (SPEC §9.1) |
| | new lemmas on which `exact?` ran out of time |
| | new lemmas that do not have the name that the naming tool gives them; whoever opens the pull request adds the reason for each |

"A case of" means that one application of the other lemma proves it, as `exact?` would find.

A link between a definition of Mathlib and one of paclib ([SPEC §9.2](../SPEC.md#92-constructions)) may hold by definition. `exact?` then proves it, and it stays.

## Using it

Run it from the root of paclib before you open the pull request, and put its report at the top of the description:

```sh
lake exe cache get                                  # once
python3 scripts/review/run.py --out review.md       # about 10 seconds of one core for each new theorem
python3 scripts/review/run.py --quick               # without `exact?`, which takes most of the time
```

| Option | What it does |
|---|---|
| `--base REF` | Compares with the commit where the branch left `REF` (default `origin/main`) |
| `--quick` | Leaves out `exact?` |
| `--jobs N` | Processes for the search, about 4 GB each (default 3) |
| `--out FILE`, `--log FILE` | Writes the report as Markdown, and the results of the search as JSON |

It exits with 1 if something has to be fixed first. Then write a word on each point of the report, such as the reason for each name that is not the tool's. CI runs it again on every pull request, and shows the report on
the page of the run. After a merge CI runs it with `--quick`.

## How it works

1. It builds the library and the tools, and the library of the other commit beside it (`.lake/review-base`) with the same Mathlib. If that commit has another Lean or Mathlib, every theorem counts as new.
2. `lake exe paclib decls` lists the declarations of both builds: name, kind, axioms, the hypotheses that the proof does not need, the lemmas that it uses, the naming tool's name, and a key for the statement. The key is
   that of the [antiunifier](antiunifier.md), so two theorems have the same key when they are the same up to renaming variables and reordering hypotheses ([SPEC §7](../SPEC.md#7-when-two-statements-are-the-same)).
3. `lake exe paclib review` looks for one theorem that proves a statement, as `exact?` does: among Mathlib's and Lean's for the [exact? rule](exact-rule.md), and among paclib's own for "a case of another lemma". It also asks
   whether an older lemma is a case of a new one.
4. `scripts/review/run.py` compares the two lists and writes the report.

Both commands are in `Paclib/Tactic/Review.lean`. They read a build, so a statement is checked as Lean has it and not as it prints. Lemmas that hold by definition and steps of logic do not count as the theorem that a proof rests on.

## How it is tested

CI runs the check itself on every pull request (the job `review`). It has no examples with a known answer, so nothing would notice if it stopped finding something. What it has found in use:

- Two files of paclib had a theorem with the same name, and Lean says nothing about that when the statements agree. The check has stopped it since ([antiunifier-runs.md](antiunifier-runs.md) §1).
- "Is a theorem a case of another one of paclib?" was asked for the whole library three times. Five theorems are, and all of them are meant to be ([existing-tools.md](existing-tools.md)).
- Six lemmas that are a case of one theorem had been missed by `exact?`. Most of them turned up in the list of proofs that rest on a single theorem ([existing-tools.md](existing-tools.md) §3).

## What it can't do yet

- **When `exact?` misses that a lemma is a case of a Mathlib theorem**, the check has only the hint that its proof rests on a single theorem.
- **It does not judge places.** Those stay with whoever sorts the batch.
- **`exact?` can run out of time**, and then the lemma counts as not proved and is listed. A small budget for each candidate found more in a trial ([existing-tools.md](existing-tools.md) §6), and would be a good change here.
- **It does not read the case studies or the tools**, only the library.
- **It can't tell whether a statement says what was meant**, or whether a lemma is worth having.
