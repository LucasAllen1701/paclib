# Turning repeats into lemmas

2027-01-02. Three tools find repeats: the [antiunifier](antiunifier.md) (the same statement up to renaming), [`paclib join`](join.md) (statements that are cases of one general
lemma) and [`#repeats`](repeats.md) (steps of one proof that are cases of one lemma). Until now they only reported. `scripts/au/factor.py` writes the lemma into the file and
replaces the repeats by calls. It works on any project that is built with paclib's version of Lean.

## 1. What it should do

Turn every repeat that the three tools find into one lemma and calls of it, in any project that is built with paclib's version of Lean.

- **Nothing breaks.** Every changed file compiles, every statement and definition is what it was, and nothing uses `sorry` that did not. Otherwise the file is put back.
- **A theorem that is there already is used** in place of a new lemma.
- **A lemma that saves nothing is not written**, and each repeat that is left out is listed with the reason.
- **A person decides what stays.** Without `--write` it changes nothing. It can't tell which lemmas are worth having, and its names and docstrings are drafts.

## 2. Using it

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

## 3. How it works

1. **Find.** `paclib factor` reads a file once and runs the three tools on it. Whatever the tool, a repeat comes out in one form: a closed statement, where its proof can come
   from, and for each place the arguments of the call (`Paclib/Tactic/Factor.lean`). So there is one step that writes, and it does not know which tool found the repeat.
2. **Order.** First the repeats that several files share, then in each file the near ones, the exact ones, and those inside one proof. Each kind is looked for again if the file
   has changed. A general lemma comes before the exact repeats because it takes the place of several of them.
3. **The lemma.** If one of the places is a theorem, the later ones call it and nothing new is written. Otherwise the lemma goes before the first place, in the earliest file, and the
   other files have to import that one. Its proof is the shortest one of the places, as the file has it. In a general lemma the new variables and hypotheses are put in for the
   constants and the facts about them. The name of a local definition (`let` or `set`) is replaced by its value. If this does not compile, the next proof is tried, and at last the proof that the generalizer found, printed by Lean as steps.
4. **The calls.** Each place gets the call as one would write it, and if Lean does not accept it, the call with all arguments (`@lemma …`), and then `grind`. A hypothesis of a general lemma
   that no variable of the place proves is proved by a tactic such as `norm_num`.
5. **Compiling.** All changes of a file are compiled together, and the ones with errors are taken back, until the file compiles. A new lemma stays if two places call it.
6. **The check.** At the end the file has to compile, every theorem has to have the statement that it had, every definition its type and its value, and nothing may use `sorry` that did not. Otherwise
   the file is put back as it was, with the files that import it.

**What is left out.** A lemma that saves nothing is not written: if all the proofs but one are short (at most 60 subterms, as in [antiunifier.md](antiunifier.md)), if one call of a lemma proves the
statement, or if one of the places calls the other already. For near repeats, the rules of [join.md](join.md) §3 hold. Each such repeat is in `report.md`. A step that is in the proof term twice and in the text once, as after `wlog`, is no repeat and is not
mentioned.

**Two general lemmas.** The proof of each of two statements can give a general lemma, and these can differ. `join` used to keep the one with fewer hypotheses. Now, if one of them follows from the
other, the stronger one is kept, and if neither does, both are. The places call the first one, and the report says that the second one has no calls yet.
"Follows" means here that the one is a call of the other, with hypotheses that `join` can prove. So two lemmas may both stay although a person sees that one of them follows.

**Names** are the first suggestion of the [naming tool](naming.md) that is free. A person should look at them, and at the docstring, which only says that the tool wrote the lemma.

## 4. How it is tested

* `scripts/au/factor-test/FactorTest.lean` has one example of each kind, and `FactorTest2.lean`, which imports it, repeats two things of it. `scripts/au/factor-test/run.py`
  makes a small project of the two, runs the tool on it with `--write`, checks that the lemmas and the calls are the expected ones, and builds the project again. CI runs this.
* Two runs on files that it had not seen, each with a bar that was written down first (§6 to §9). No file broke in 138. Of the repeats, 56% and then 93% became lemmas or calls (bar 70%), and
  10 of 20 and then 6 of 20 lemmas were worth having (bar 10). So it **missed one measure in each run**, and not the same one.

## 5. What it can't do yet

* **A near repeat in two files.** `join` compares the statements of one file. Only exact repeats are looked for across files, and only files that import one another can share a lemma.
* **Constructions.** A `let` that a proof makes twice is listed by `#repeats`, and is not written as a definition.
* **Proofs without steps.** What is not a theorem or a named `have` is not seen. So the H-formalizer comes first.
* **Steps that were rewritten in place** (`rw … at h`), and local definitions with arguments or on several lines: the lemma does not know them, and the repeat is left out.
* **Good names and docstrings.** The name is a suggestion, and the docstring only says where the lemma came from.
* **The best form of a lemma.** It says what the places say. Whether `Odd (2 * t + 1) → …` should be about any odd number is for a person to see. So is whether a lemma is worth having: 16 of 40 were. Taking one out again means putting its proof back at its calls, so look at `report.md` before using `--write`.
* **Two general lemmas of which one follows from the other**, if `join` can't prove that it does. Then the second one is there without a call, and should go.
* **Files that were not named.** They are not compiled again. A new lemma has a name that is free in its own file and in what it imports, but a file that imports it could have the same name.
* **Projects on another version of Lean** than paclib's. The options of a `lakefile.lean` have to be given with `--opt`.

## 6. The bar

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

* The rules for measure 2 are those of "What is left out" in §3, and that the files have to import one another.
* A lemma is *worth having* if its statement is something that one would state by itself, if a person could leave it as it is but for the name and the docstring, and if it is not one call of a lemma
  of Mathlib. Claude marks them. A mark that could go either way counts as a failure.

## 7. The first result

All 84 files, 2027-01-02. The run took 12 minutes.

| | Measure | Result | |
|---|---|---|---|
| 1 | Files that had to be put back | none | pass |
| 2 | Repeats that become a lemma or calls | 22 of 39, 56% | fail (bar 70%) |
| 3 | New lemmas | 21, from 9 files, with 47 calls | pass |
| 4 | Lemmas worth having | 10 of 20 | pass, just |

The marks are in [factor-marks.md](factor-marks.md). Nearly everything came from the competition files: 18 lemmas from 24 files. The 30 files of Tau Ceti gave 3 and those of abc-lean none. These two
libraries have few repeats with long proofs.

**What this showed.** The 17 repeats that did not become lemmas had these causes:

* **Eight were no repeats.** After `wlog` the rest of the proof is twice in the proof term, so each of its steps seemed to be there twice. Now a step has to be in the text twice.
* **Two good lemmas were blamed for the errors of two others.** An error in the line `have h : T := lemma a` counted against the change before it. Now it counts against the change in that line, and
  these two are kept.
* **Four needed a local definition** (`let` or `set`) that a lemma does not have. Now its value is put in, if it is written on one line and takes no arguments. Two of the four still fail, because their
  proofs also use a hypothesis that was rewritten in place.
* **Two could not be printed** in a way that Lean reads back: `l.toFinset = {i | c i = true}` could mean a `Set` or a `Finset`. Another form is tried now, which helps for `{i | c i = true}.card` but
  not for these two.
* **One step was made by a tactic**, and is not in the text.

Another bug was found by the test with two files: a lemma that is used in a second file was never written, because the first file did not compile in its new place.

## 8. The second bar

Written after these changes and before the second run. The same four measures and the same bars, on files that were not in the first run: 24 of the Archive, Counterexamples and compfiles, and 30 of Tau Ceti
(`sample.py outside 2` and `sample.py project DIR TauCeti 30 2`). abc-lean is left out, since it gave nothing. A repeat that is only once in the text of the file does not count.

## 9. The second result

All 54 files, 2027-01-02. The run took 7 minutes.

| | Measure | Result | |
|---|---|---|---|
| 1 | Files that had to be put back | none | pass |
| 2 | Repeats that become a lemma or calls | 25 of 27, 93% | pass (bar 70%) |
| 3 | New lemmas | 24, from 13 files, with 48 calls | pass |
| 4 | Lemmas worth having | 6 of 20 | fail (bar 10) |

So the tool fails one measure in each run, and not the same one. What it was built for works now: nearly every repeat that it finds becomes a lemma, and no file broke in 138. Which lemmas are worth having it can't tell.
Over both runs that is 16 of 40.

**Why lemmas were not worth having.** Six of the 14 came close, mostly because they say something for one set, point or function that holds for all. Three are one call of a tactic such as `linarith`, and two are nearly in Mathlib. Two have a hypothesis that says that something is itself,
which comes from `set S := … with hS`. One was the same as another lemma, because `join` did not see that the two general lemmas were one. That is the only thing that was changed after this run.

## 10. Running it again

```
lake build paclib
python3 scripts/au/factor-test/run.py                                                    # the test, half a minute
scripts/m1d/fetch.sh && lake build ProblemExtraction                           # once, for the files of compfiles
python3 scripts/au/factor.py --out OUT/1 --jobs 3 --seconds 25 --source-root .lake/packages/mathlib $(python3 scripts/au/factor-test/sample.py outside)
python3 scripts/au/factor.py --out OUT/2 --project TAUCETI --seconds 25 $(python3 scripts/au/factor-test/sample.py project TAUCETI TauCeti 30)
python3 scripts/au/factor.py --out OUT/3 --project ABCLEAN --seconds 25 $(python3 scripts/au/factor-test/sample.py project ABCLEAN src/Lib 30)
python3 scripts/au/factor-test/sample.py lemmas 20 OUT/*/report.json                      # the lemmas to mark
```

`TAUCETI` and `ABCLEAN` are checkouts that are built with paclib's Lean. With `2` at the end, `sample.py` draws the files of the second run.
