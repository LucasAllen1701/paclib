# Turning repeats into lemmas

2027-01-02. Three tools find repeats: the [antiunifier](antiunifier.md) (the same statement up to renaming), [`paclib join`](join.md) (statements that are cases of one general
lemma) and [`#repeats`](repeats.md) (steps of one proof that are cases of one lemma). Until now they only reported. `scripts/au/factor.py` writes the lemma into the file and
replaces the repeats by calls. It works on any project that is built with paclib's version of Lean.

## 1. Using it

```
lake build paclib
python3 scripts/au/factor.py --out OUT Paclib/GroupTheory/Index.lean                     # a file, a folder or a module, or several
python3 scripts/au/factor.py --project ../other --out OUT Other/Basic.lean               # in another project
python3 scripts/au/factor.py --out OUT --write Paclib/GroupTheory/Index.lean             # and change the files
```

Without `--write` nothing in the project changes. `OUT` gets

* `report.md`: each new lemma with the places that call it, and each repeat that was left out, with the reason;
* `MODULE.patch` for each file that would change, and the new files themselves in `work/`.

For example, `Paclib/GroupTheory/Index.lean` has two steps, in two theorems, that differ in the order of their variables. From them it makes

```lean
theorem Function.Surjective.map_range {M M' N N' : Type*} [Group N'] [Group M] [Group N] [Group M']
    (g : M →* N) {g' : M' →* N'} {b : M →* M'} {c : N →* N'} (hg : Function.Surjective ⇑g)
    (hbc : g'.comp b = c.comp g) : b.range.map g' = c.range := by
  rw [← MonoidHom.range_comp, hbc, MonoidHom.range_comp, MonoidHom.range_eq_top.2 hg, ← MonoidHom.range_eq_map]
```

and the steps become `Function.Surjective.map_range g hg hbc` and `Function.Surjective.map_range g' hg' hbc'`.

| Option | |
|---|---|
| `--ways near,same,inside` | Only some of the three kinds of repeats |
| `--short` | Also repeats whose proofs are short or one call of a lemma |
| `--seconds N` | How long to look for near repeats, and for those inside a proof, in each file (90) |
| `--jobs N` | How many files at once (2) |
| `--opt=-Dname=value` | An option for Lean. Those in `lakefile.toml` are read. For a `lakefile.lean` they have to be given |
| `--source-root DIR` | A folder with sources, besides the project and the `srcDir` of its libraries |

**Put the proofs into H-form first**, with the [H-formalizer](h-formalizer.md). The tools compare steps, and a proof without steps has none.

## 2. How it works

1. **Find.** `paclib factor` reads a file once and runs the three tools on it. Whatever the tool, a repeat comes out in one form: a closed statement, where its proof can come
   from, and for each place the arguments of the call (`Paclib/Tactic/Factor.lean`). So there is one step that writes, and it does not know which tool found the repeat.
2. **Order.** First the repeats that several files share, then in each file the near ones, the exact ones, and those inside one proof. Each kind is looked for again if the file
   has changed. A general lemma comes before the exact repeats because it takes the place of several of them.
3. **The lemma.** If one of the places is a theorem, the later ones call it and nothing new is written. Otherwise the lemma goes before the first place, in the earliest file, and the
   other files have to import that one. Its proof is the shortest one of the places, as the file has it. In a general lemma the new variables and hypotheses are put in for the
   constants and the facts about them. If this does not compile, the next proof is tried, and at last the proof that the generalizer found, printed by Lean as steps.
4. **The calls.** Each place gets the call as one would write it, and if Lean does not accept it, the call with all arguments (`@lemma …`), and then `grind`. A hypothesis of a general lemma
   that no variable of the place proves is proved by a tactic such as `norm_num`.
5. **Compiling.** All changes of a file are compiled together, and the ones with errors are taken back, until the file compiles. A new lemma stays if two places call it.
6. **The check.** At the end the file has to compile, every theorem has to have the statement that it had, every definition its type and its value, and nothing may use `sorry` that did not. Otherwise
   the file is put back as it was, with the files that import it.

**What is left out.** A lemma that saves nothing is not written: if all the proofs but one are short (at most 60 subterms, as in [antiunifier.md](antiunifier.md)), if one call of a lemma proves the
statement, or if one of the places calls the other already. For near repeats, the rules of [join.md](join.md) §2 hold. Each such repeat is in `report.md`.

**Two general lemmas.** The proof of each of two statements can give a general lemma, and these can differ. `join` used to keep the one with fewer hypotheses. Now, if one of them follows from the
other, the stronger one is kept, and if neither does, both are. The places call the first one, and the report says that the second one has no calls yet.
"Follows" means here that the one is a call of the other, with hypotheses that `join` can prove. So two lemmas may both stay although a person sees that one of them follows.

**Names** are the first suggestion of the [naming tool](naming.md) that is free. A person should look at them, and at the docstring, which only says that the tool wrote the lemma.

## 3. How it is tested

* `scripts/au/factor-test/FactorTest.lean` has one example of each kind, and `FactorTest2.lean`, which imports it, repeats two things of it. `scripts/au/factor-test/run.py`
  makes a small project of the two, runs the tool on it with `--write`, checks that the lemmas and the calls are the expected ones, and builds the project again. CI runs this.
* The bar below.

## 4. The bar

Written on 2027-01-02, before the tool ran on any of the files below. It was developed on `Paclib/GroupTheory`, `Paclib/Data/Nat/Factorization` and `Paclib/Order/Partition`, on folders of Tau Ceti and
abc-lean (`SEEN` in `scripts/au/factor-test/sample.py`) and on six files of the C1 sample.

**The files.** 84 files, drawn with a fixed seed by `sample.py`: 24 of Mathlib's Archive and Counterexamples and of compfiles that no experiment of paclib has used, 30 of Tau Ceti and 30 of abc-lean.
All as they are, not in H-form. One run, with 25 seconds for finding near repeats in each file.

| | Measure | Bar |
|---|---|---|
| 1 | Files that were changed and had to be put back | none |
| 2 | Of the repeats that no rule leaves out, those that become a lemma or calls of a theorem | at least 70% |
| 3 | New lemmas | at least 10, from at least 6 files |
| 4 | Of 20 new lemmas at random, or of all if there are fewer, those worth having | at least half |

**How they are read.**

* The rules for measure 2 are those of "What is left out" in §2, and that the files have to import one another.
* A lemma is *worth having* if its statement is something that one would state by itself, if a person could leave it as it is but for the name and the docstring, and if it is not one call of a lemma
  of Mathlib. Claude marks them. A mark that could go either way counts as a failure.
