# paclib

**Patterns, Abstractions, Constructions.** paclib is a library of small theorems in [Lean 4](https://lean-lang.org) that connect bigger ones, together with the tools that find them, tidy them and present them. It builds on
[Mathlib](https://github.com/leanprover-community/mathlib4): Mathlib has the muscles, and paclib is the tissue between them.

On 30 December 2026 it has 1,249 theorems. They were found in other Lean projects, and each is stated once, in general form, with a proof that is easy to read. paclib is an experiment, and isn't published as a package yet.

## Where to start

| | |
|---|---|
| **[ABOUT.md](ABOUT.md)** | What paclib is and the ideas behind it. Follows one theorem from its original proof to a general lemma |
| **[TOOLS.md](TOOLS.md)** | Every tool, with an example and how to run it |
| **[CONTRIBUTING.md](CONTRIBUTING.md)** | How to add a lemma, step by step |
| [SPEC.md](SPEC.md) | The shared reference: goals, the exact definition of H-form, how the tools fit together, the rules of the library, and what comes next. Each tool has its own page in [docs/](docs/README.md) |
| [docs/](docs/README.md) | A page for each tool, each source of theorems and each experiment |

## Quick start

You need [elan](https://github.com/leanprover/elan), which installs the right version of Lean by itself, and Python 3.11 or later.

```sh
git clone https://github.com/LucasAllen1701/paclib
cd paclib
lake exe cache get             # Mathlib, already compiled
lake build Lemmas paclib       # the library and the tools: about 6 minutes with four cores
```

Then a Lean file can use the library. Check it with `lake env lean FILE.lean`:

```lean
import Paclib.Data.Finset.Card

#check @Paclib.Finset.card_filter_not_le_card_filter
```

A lemma is at the path of the Mathlib file that it belongs next to, and in the namespace `Paclib`. So what would be in `Mathlib/Data/Finset/Card.lean` is in `Paclib/Data/Finset/Card.lean`. paclib is on Lean `v4.36.0` and
Mathlib `v4.36.0`.

## What is where

| Folder | |
|---|---|
| `Paclib/` | The mathematics, in folders named as in Mathlib, and the tools in `Paclib/Tactic/` |
| `scripts/` | The Python scripts that run the tools, one folder for each |
| `docs/` | The detailed pages |
| `CaseStudies/` | What the library and the tools do to other people's Lean, checked by CI |
| `ToyCorpus/`, `deprecated/`, `data/` | From the first experiments |

## Licence

Apache 2.0, as Mathlib. The headers and docstrings in `Paclib/` name the projects that lemmas were adapted from.
