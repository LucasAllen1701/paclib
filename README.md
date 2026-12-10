# paclib
paclib: Patterns, Abstractions, Constructions. A Lean 4 library of shared structure mined from existing Lean code, found with DreamCoder-style library learning.

## Design

The full design, including the DreamCoder mapping, the IR, and the milestones, is in [SPEC.md](SPEC.md).

## Status

Milestone M0 (infrastructure) is done: proof terms are extracted from Lean files into the paclib IR
and round-trip back through Lean and the kernel for 100% of the toy corpus and 99.7% of the
Mathlib slice. See [docs/M0.md](docs/M0.md). The package is pinned to Lean `v4.36.0` and Mathlib `v4.36.0`.

Milestone M1a (the `have`/`show` normal form, printed as ordinary Lean with notation and `rw`
steps restored) is done: normal forms round-trip for 100% of the toy corpus and 99.7% of the
Mathlib slice. See [docs/M1a.md](docs/M1a.md).

```sh
lake build
lake exe paclib extract ToyCorpus.Logic ToyCorpus.Nat ToyCorpus.List ToyCorpus.Shared
# normal forms for review: data/ToyCorpus.*.nf.lean; --flatten full for the G1 shape
```
Notes on the hardware this runs on, including GPU support, are in [docs/compute.md](docs/compute.md).
