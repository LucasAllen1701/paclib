# The graph of paclib in layers

`scripts/graph/run.py` draws which result of paclib uses which, for people to read (project owner, 2026-12-28). It is like the dependency graph of the
formalization of Fermat's Last Theorem, but in layers: the basic definitions and lemmas are at the bottom, and each result is one layer above
the highest one that it uses. Every edge goes up, and some skip layers.

```sh
lake build Lemmas paclib
python3 scripts/graph/run.py --out /tmp/paclib-graph.html
```

This takes a few seconds. The page is one file that opens in any browser. The graph is not in the repository, because every pull request with mathematics changes it.

## 1. What it shows (2026-12-28)

| Layer | Definitions and results | For example |
|---|---|---|
| 5 | 1 | `Matrix.le_rank_iff_exists_submatrix_det_ne_zero` |
| 4 | 2 | `straightLine_iff`, `Matrix.exists_det_ne_zero_of_le_finrank` |
| 3 | 24 | `Relation.Square.reflTransGen` |
| 2 | 60 | `Relation.Square.reflTransGen_right` |
| 1 | 211 | `Relation.Square.reflTransGen_left` |
| 0 | 830 | `Relation.Square` |

There are 1,128 definitions and results, with 402 links. **673 of them (60%) are not linked to any other**: they use only Mathlib, and nothing in paclib uses
them yet. The other 455 are in 131 separate parts, and 86 of those parts are pairs. So paclib is not yet the web that SPEC §2 has in mind, at least not
through its own lemmas. The graph does not show which lemmas of Mathlib they share.

`IsDerivation` is used most, by 20 others, then `Relation.Square` (13) and `AdaptedIntegrable` (11). All three are general definitions.

## 2. Reading it

- **Squares** are definitions, structures and inductive types. **Circles** are lemmas and theorems.
- **A dashed line** means that the statement above uses the one below. **A full line** means that only its proof or definition does.
- **Pick a result** to see its docstring, its statement in Lean, what it uses and what uses it. Everything that it rests on, directly or not, becomes orange, and
  everything that rests on it becomes blue.
- **The search** looks in names and statements.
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

**Later.** The English version of a statement or a proof (the next tool that is planned) can go into the panel, as one more field of each node.
