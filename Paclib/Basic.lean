/-!
# paclib

Patterns, Abstractions, Constructions. See `SPEC.md` and `docs/M0.md`.

* `Paclib.IR`: the stripped proof IR (SPEC §5.2).
* `Paclib.FromExpr`: `Expr` → IR.
* `Paclib.ToSyntax`: IR → Lean syntax.
* `Paclib.RoundTrip`: re-elaboration and kernel check.
* `Paclib.Extract`: per-file extraction with tactic leaves from the info tree.
-/
