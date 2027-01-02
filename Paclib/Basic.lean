/-!
# paclib

Patterns, Abstractions, Constructions. Start with `ABOUT.md`, and `TOOLS.md` for how to run the tools. `SPEC.md` has the goals, the definition of H-form, how the tools fit together and the page of each tool.

The tools are in `Paclib/Tactic/`, one file or folder per tool, as Mathlib keeps its tactics in `Mathlib/Tactic/`. `Paclib.Tactic` imports them,
except `Paclib.Tactic.Gen.Classes` and `Paclib.Tactic.Gen.System`. The mathematics is beside them, in folders named by subject. Retired code is outside the library, in `deprecated/`.

* `Paclib.Tactic.HForm`, `Paclib.Tactic.StepNames`: proofs into H-form, and names for their steps (docs/h-formalizer.md).
* `Paclib.Tactic.AU`: the antiunifier (docs/antiunifier.md).
* `Paclib.Tactic.Factor`: repeats into lemmas (docs/factor.md).
* `Paclib.Tactic.Gen`: the generalization tools (docs/generalize.md lists them, with the page of each).
* `Paclib.Tactic.Bundles`, `Paclib.Tactic.Families`: hypotheses that go together, and families of any size (docs/bundles.md, docs/families.md).
* `Paclib.Tactic.Patterns`: shapes that recur in proofs (docs/patterns.md).
* `Paclib.Tactic.Naming`: Mathlib-style names for statements (docs/naming.md).
* `Paclib.Tactic.Review`: what a pull request adds (docs/review-check.md).
* `Paclib.Tactic.Graph`: which result uses which (docs/graph.md).
* `Paclib.Tactic.English`: statements and proofs in English (docs/english.md).

`Paclib.Tactic.IR`, `Extract`, `Compress`, `TacticScripts` and `Generalize` belong to the first milestones (docs/M0.md to docs/M4a.md). Section numbers
of the SPEC in those files are of the old one, `docs/SPEC-v0.7.md`.
-/
