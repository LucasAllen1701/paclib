/-!
# paclib

Patterns, Abstractions, Constructions. See `SPEC.md`, `docs/M0.md` and `docs/M1a.md`.

The tools live in `Paclib/Tactic/` (one file or folder per tool, as Mathlib keeps its tactics in
`Mathlib/Tactic/`; `Paclib.Tactic` imports them all). The mathematics lives beside them, in folders
named by subject. Retired code is outside the library, in `deprecated/`.

* `Paclib.Tactic.IR`: the stripped proof IR (SPEC §5.2).
* `Paclib.Tactic.IR.FromExpr`: `Expr` → IR.
* `Paclib.Tactic.IR.ToSyntax`: IR → Lean syntax, optionally with notation restored (M1a).
* `Paclib.Tactic.IR.RoundTrip`: re-elaboration and kernel check.
* `Paclib.Tactic.IR.NormalForm`: the `have`/`show` normal form (SPEC §5.3, M1a).
* `Paclib.Tactic.Naming`: Mathlib-style names for statements (docs/naming.md).
* `Paclib.Tactic.Extract`: per-file extraction with tactic leaves from the info tree.
-/
