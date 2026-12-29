# The graph of paclib in layers

`scripts/graph/run.py` draws which result of paclib uses which, for people to read (project owner, 2026-12-28). It is like the dependency graph of the
formalization of Fermat's Last Theorem, but in layers: the basic definitions and lemmas are at the bottom, and each result is one layer above
the highest one that it uses. Every edge goes up, and some skip layers.

```sh
lake build Lemmas paclib
python3 scripts/graph/run.py --out /tmp/paclib-graph.html
```

This takes a few seconds. To have the English too, which takes about two minutes more (`--jobs 9`):

```sh
python3 scripts/english/run.py --jobs 9 --json /tmp/english.jsonl
python3 scripts/graph/run.py --english /tmp/english.jsonl --out /tmp/paclib-graph.html
```

The page is one file that opens in any browser. The graph is not in the repository, because every pull request with mathematics changes it.

## 1. What it shows (2026-12-29)

| Layer | Definitions and results | For example |
|---|---|---|
| 6 | 4 | `RingSystem.chain_injective` |
| 5 | 6 | `RingSystem.chain_induction`, `Matrix.le_rank_iff_exists_submatrix_det_ne_zero` |
| 4 | 9 | `Submodule.exists_sub_one_mem_and_span_image_eq_top`, `Subgroup.isSubnormal_iSup` |
| 3 | 31 | `RingSystem.chain`, `Relation.Square.reflTransGen` |
| 2 | 79 | `Relation.Square.reflTransGen_right` |
| 1 | 242 | `Relation.Square.reflTransGen_left` |
| 0 | 878 | `RingSystem`, `Relation.Square` |

There are 1,249 definitions and results, with 536 links. **686 of them (55%) are not linked to any other**: they use only Mathlib, and nothing in paclib uses
them yet. The day before it was 673 of 1,128 (60%). The other 563 are in 152 separate parts, and 95 of those parts are pairs. So paclib is not yet the web that
SPEC §2 has in mind, at least not through its own lemmas. The graph does not show which lemmas of Mathlib they share.

`RingSystem` is used most, by 24 others, then `IsDerivation` (20), `Relation.Square` (13) and `AdaptedIntegrable` (12). All four are general definitions.

## 2. Reading it

- **Squares** are definitions, structures and inductive types. **Circles** are lemmas and theorems.
- **A dashed line** means that the statement above uses the one below. **A full line** means that only its proof or definition does.
- **Pick a result** to see its docstring, its statement and proof in [English](english.md), its statement in Lean, what it uses and what uses it. Everything that it rests on, directly or not, becomes orange, and
  everything that rests on it becomes blue.
- **The search** looks in names and statements, also in the English ones.
- **Results without links** are left out of the drawing. They are in the list, by subject, and the search finds them.
- Zoom with the wheel or two fingers, and drag to move. More names appear when there is room.

## 3. How it works

`lake exe paclib graph` (`Paclib/Tactic/Graph.lean`) reads a build, so it sees what Lean used and not only what the file mentions. `scripts/graph/layers.py` finds the layers and a place for
each result, `scripts/graph/page.html` is the page, and `scripts/graph/run.py` puts them together.

- **What is a node.** What a person wrote, and the additive versions that `to_additive` makes. What Lean makes on the side is not a node.
- **What counts as using it.** Any use in the statement, the proof or the definition. Using a constructor, a field or an equation of a definition is using the definition.
- **Statements** are copied from the file, so a `variable` line above them is not repeated.

**Checked.** `python3 scripts/graph/test.py` compares small examples with what has to come out, and CI runs it. On the library, the links were compared with
the text of the files (2026-12-28): every longer name of a paclib lemma (with an underscore) that occurs in a proof is a link, or is a lemma of Mathlib with the same last name.

**Limits**

- `simp` leaves no trace of a lemma that holds by `rfl`, so such a use is missing.
- Two types that are defined together have no link between them, because neither comes first.
- The case studies and the tools are not in the graph.
