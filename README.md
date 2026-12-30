# paclib

**Patterns, Abstractions, Constructions.** paclib is a Lean 4 library of small theorems that connect bigger ones, together with the tools that find them, check them
and present them. It builds on Mathlib and does not compete with it: Mathlib has the muscles, and paclib is the tissue between them.

- **The library** has 1,249 theorems and about 20 general definitions (30 December 2026). They come from other Lean projects, most of them written by AI models, and each is
  proved again here. Every proof is written in the same readable form.
- **The tools** put proofs into that form, find statements that repeat, make lemmas more general, suggest names, check what goes in, and turn Lean into a graph and into English.

The project is still at the stage of building and trying its tools, and paclib is not published as a package yet.

## What it looks like

A theorem from the library. The proof is in *H-form*: a flat list of `have` steps, then `show` and a proof of the goal.

```lean
theorem Finset.card_filter_not_le_card_filter {α : Type*} {s : Finset α} {f : α → α} {p : α → Prop} [DecidablePred p]
    (hf : ∀ x ∈ s, f (f x) = x) (hfs : ∀ x ∈ s, f x ∈ s) (hp : ∀ x ∈ s, p x ∨ p (f x)) :
    #{x ∈ s | ¬p x} ≤ #{x ∈ s | p x} := by
  have h_mapsTo : Set.MapsTo f {x ∈ s | ¬p x} {x ∈ s | p x} := by grind [Set.MapsTo]
  have h_injOn : Set.InjOn f {x ∈ s | ¬p x} := by grind [Set.InjOn]
  show #{x ∈ s | ¬p x} ≤ #{x ∈ s | p x}
  exact card_le_card_of_injOn f (by simpa using h_mapsTo) (by simpa using h_injOn)
```

The translator turns this into English by fixed rules, without a language model. Its text for this proof is in [docs/english.md](docs/english.md) §1.

## Getting started

You need [elan](https://github.com/leanprover/elan), which installs the right version of Lean by itself, and Python 3.11 or later. From the root of the repository:

```sh
lake exe cache get             # Mathlib, already compiled
lake build Lemmas paclib       # the library and the tools: about 6 minutes with four cores
```

paclib is on Lean `v4.36.0` and Mathlib `v4.36.0`. Then a Lean file can use the library, with `lake env lean FILE.lean` to check it:

```lean
import Paclib.Data.Finset.Card

#check @Paclib.Finset.card_filter_not_le_card_filter
```

A lemma is at the path of the Mathlib file that it belongs next to, and in the namespace `Paclib`. So what would be in `Mathlib/Data/Finset/Card.lean` is in `Paclib/Data/Finset/Card.lean`.

## The tools

This is the list of what exists and how to run it. All commands are run from the root of the repository, after the two commands above.

### Working, with no big changes planned

| Tool | What it does | How to run it | More |
|---|---|---|---|
| **H-formalizer** | Puts the proofs of Lean files into H-form, checks the result, and lists what it could not finish. It finishes about 80 to 90% of proofs, and there is a [skill](docs/skills/h-form/SKILL.md) for the rest | `python3 scripts/hform/run.py PATH...`<br>`--check` only lists | [h-formalizer](docs/h-formalizer.md) |
| **Antiunifier**, for equal statements | Finds statements that are the same up to renaming variables, in theorems and in the steps of proofs, within and across files. Turning them into lemmas is still partly done by hand | `scripts/au/a5/same_all.py`, then `cross.py` | [antiunifier](docs/antiunifier.md) |
| **Naming tool** | Suggests Mathlib-style names. Mathlib's own name comes first for 33% of theorems. Good enough for first drafts | `#suggest_name STATEMENT` in a Lean file with `import Paclib.Tactic.Naming` | [naming](docs/naming.md) |
| **Review check** | Checks what a branch adds: nothing that Mathlib or paclib already has, no `sorry`, no extra axioms. It lists what a person should look at | `python3 scripts/review/run.py` | [SPEC §9.6](SPEC.md) |
| **Patterns census** | Lists the shapes that come up most in proofs, as a catalogue | `python3 scripts/patterns/run.py read` and `list` | [patterns](docs/patterns.md) |
| **Graph** | Draws which result of paclib uses which, in layers, as a page for the browser | `python3 scripts/graph/run.py --out FILE.html` | [graph](docs/graph.md) |

### Working, and still being developed

| Tool | What it does | How to run it | What is missing | More |
|---|---|---|---|---|
| **Generalizer** | Turns constants of a lemma into variables, and writes one definition that covers several. In its test 23 of 30 lemmas and 21 of 30 definitions were worth stating. It also states theorems about several rings for a system of any number | `#generalize THM over CONSTANT` and `generalize_decl` in a Lean file with `import Paclib.Tactic.Gen` | For a lemma, it has to be told what to generalize | [generalize](docs/generalize.md) |
| **Search for weaker assumptions** | Finds type classes that are stronger than a proof needs, such as a ring where a semiring is enough | `lake build Paclib.Tactic.Gen.Classes`, then `python3 scripts/gen/classes.py find OUT` | Found 58 of 78 known cases | [existing-tools](docs/existing-tools.md) §7 |
| **Bundle search** | Lists sets of hypotheses that many theorems share, which could become structures, and reads them as families of any size | `python3 scripts/bundles/run.py read`, `list` and `families` | Does not see that Mathlib has a structure for part of a bundle | [bundles](docs/bundles.md) |
| **Translator into English** | Puts statements and proofs in English | `python3 scripts/english/run.py --out FILE.md PATH...` | Some sentences are still hard to read | [english](docs/english.md) |

### Not started

In the order planned now ([SPEC §8.4](SPEC.md)):

1. a harder antiunifier, for statements that differ by more than the names of their variables;
2. finding repeats inside one proof;
3. a tool that writes the structures which the bundle search finds;
4. a skill for the parts of an English proof that need judgement.

A browser interface and a tool that invents statements are for later.

## How the library grows

Work goes in rounds of four turns, one pull request at a time: build a tool, test the tools, add mathematics, run the tools on paclib.

New mathematics comes from the repositories in [docs/corpora.md](docs/corpora.md), definitions and basic lemmas first. 10 of the 15 sources on the list have been started, each with small batches. A lemma goes in if

- it is not a case of a single theorem of Mathlib, and `exact?` does not prove it;
- it is in general form, and credits its source;
- its proof is in H-form.

A lemma does not have to be deep. [SPEC §2](SPEC.md) says why, and §9 has all the rules. CI builds everything, checks H-form, and runs the review check on every pull request.

## What is where

| Folder | |
|---|---|
| `Paclib/` | The mathematics, in folders named as in Mathlib, and the tools in `Paclib/Tactic/` |
| `scripts/` | The Python scripts that run the tools, one folder for each |
| `docs/` | A page for each tool, each source and each experiment. [docs/README.md](docs/README.md) lists them |
| `CaseStudies/` | What the library and the tools do to other people's Lean, checked by CI |
| `ToyCorpus/`, `deprecated/`, `data/` | From the first experiments |

[SPEC.md](SPEC.md) has the philosophy, the goals, the definition of H-form, the rules of the library, and what comes next.

## Where it came from

paclib began as an attempt to apply [DreamCoder](https://arxiv.org/abs/2006.08381) to Lean: learn a library by compressing proofs. On about 13,000 theorems this never saved more than 1.5%
([docs/M1-summary.md](docs/M1-summary.md)), so shorter code is no longer the aim. What was worth sharing was a repeated *fact*, stated once, and the tools above come from that. [SPEC §8](SPEC.md) has every
experiment with its result, including those that failed.

## Licence

Apache 2.0, as Mathlib. The headers and docstrings in `Paclib/` name the projects that lemmas were adapted from.
