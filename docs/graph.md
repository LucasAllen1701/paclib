# The graph of paclib in layers

`scripts/graph/run.py` draws which result of paclib uses which, for people to read (project owner, 2026-12-28). It is like the dependency graph of the
formalization of Fermat's Last Theorem, but in layers: the basic definitions and lemmas are at the bottom, and each result is one layer above
the highest one that it uses. Every edge goes up, and some skip layers. The results that are not linked to any other are drawn too, in an area of their own
at the right side.

## 1. What it should do

Let a person see paclib as the web that [SPEC §2](../SPEC.md#2-philosophy) has in mind.

- **Every definition and every theorem of the library is in the drawing** (project owner, 2026-12-30), also those that are not linked to any other.
- **The height says what rests on what.** Nothing is below something that it uses.
- **Picking a result shows what it says**, in Lean and in English, what it rests on and what rests on it.
- **It is one file** that opens in any browser, without a server.

## 2. Using it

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

### Reading it

- **Squares** are definitions, structures and inductive types. **Circles** are lemmas and theorems.
- **A dashed line** means that the statement above uses the one below. **A full line** means that only its proof or definition does.
- **Pick a result** to see its docstring, its statement and proof in [English](english.md), its statement in Lean, what it uses and what uses it. Everything that it rests on, directly or not, becomes orange, and
  everything that rests on it becomes blue.
- **The search** looks in names and statements, also in the English ones.
- **Results without links** are at the right side, by subject, and there are no lines between them. Among the layers they would hide the links, since they are
  most of the bottom layer.
- Zoom with the wheel or two fingers, and drag to move. More names appear when there is room. Those at the right side need a closer look, or the pointer on them.

## 3. How it works

`lake exe paclib graph` (`Paclib/Tactic/Graph.lean`) reads a build, so it sees what Lean used and not only what the file mentions. `scripts/graph/layers.py` finds the layers and a place for
each result, `scripts/graph/page.html` is the page, and `scripts/graph/run.py` puts them together.

- **What is a node.** What a person wrote, and the additive versions that `to_additive` makes. What Lean makes on the side is not a node.
- **What counts as using it.** Any use in the statement, the proof or the definition. Using a constructor, a field or an equation of a definition is using the definition.
- **Statements** are copied from the file, so a `variable` line above them is not repeated.

## 4. How it is tested

`python3 scripts/graph/test.py` compares small examples with what has to come out, and CI runs it. On the library, the links were compared with
the text of the files (2026-12-28): every longer name of a paclib lemma (with an underscore) that occurs in a proof is a link, or is a lemma of Mathlib with the same last name.
Each of the 1,249 theorems in the files was looked up in the page (2026-12-30), and all of them are drawn.

## 5. What it can't do yet

- `simp` leaves no trace of a lemma that holds by `rfl`, so such a use is missing.
- Two types that are defined together have no link between them, because neither comes first.
- The case studies and the tools are not in the graph.
- It does not show which lemmas of Mathlib two results share.

## 6. What it shows (2026-12-30)

Every theorem of paclib is in the drawing (project owner, 2026-12-30).

| Layer | Definitions and results | For example |
|---|---|---|
| 8 | 1 | `MonoidHom.relIndex_range_ker_mul_relIndex_range` |
| 7 | 1 | `MonoidHom.relIndex_range_ker_mul_of_finite_ker` |
| 6 | 6 | `RingSystem.chain_injective`, `GroupExtension.relIndex_range_ker_mul_of_finite_left` |
| 5 | 7 | `RingSystem.chain_induction`, `GroupExtension.relIndex_range_ker_mul` |
| 4 | 12 | `Submodule.exists_sub_one_mem_and_span_image_eq_top`, `Subgroup.isSubnormal_iSup` |
| 3 | 36 | `RingSystem.chain`, `Relation.Square.reflTransGen` |
| 2 | 81 | `Relation.Square.reflTransGen_right` |
| 1 | 250 | `Relation.Square.reflTransGen_left` |
| 0 | 897 | `RingSystem`, `Relation.Square` |

There are 1,291 definitions and results, with 580 links. 1,268 are theorems: the 1,249 that the files state, 14 additive versions of them, and 5 that come with the
structure `RingSystem` and its instances. **693 of them (54%) are not linked to any other**: they use only Mathlib, and nothing in paclib uses
them yet. On 2026-12-28 it was 673 of 1,128 (60%). The other 598 are in 156 separate parts, and 98 of those parts are pairs. So paclib is not yet the web that
[SPEC §2](../SPEC.md#2-philosophy) has in mind, at least not through its own lemmas. The graph does not show which lemmas of Mathlib they share.

`RingSystem` is used most, by 24 others, then `IsDerivation` (20), `Relation.Square` (13) and `AdaptedIntegrable` (12). All four are general definitions.
