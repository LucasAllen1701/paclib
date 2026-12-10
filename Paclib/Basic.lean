/-!
# paclib

Patterns, Abstractions, Constructions. See `SPEC.md`, `docs/M0.md` and `docs/M1a.md`.

* `Paclib.IR`: the stripped proof IR (SPEC §5.2).
* `Paclib.FromExpr`: `Expr` → IR.
* `Paclib.ToSyntax`: IR → Lean syntax, optionally with notation restored (M1a).
* `Paclib.RoundTrip`: re-elaboration and kernel check.
* `Paclib.NormalForm`: the `have`/`show` normal form (SPEC §5.3, M1a).
* `Paclib.Extract`: per-file extraction with tactic leaves from the info tree.
-/
