# paclib: Specification (DRAFT v0.8)

> **Patterns - Abstractions - Constructions**
>
> Status: draft for review by Lucas, the project owner. This version (2026-12-24, last updated 2026-12-30) describes the project as it is now: what it is for, the rules, and what comes next. It is the detailed reference. For an introduction read [ABOUT.md](ABOUT.md), and for how to run the tools [TOOLS.md](TOOLS.md). It replaces v0.7, which is kept in [docs/SPEC-v0.7.md](docs/SPEC-v0.7.md) with every bar, rule and amendment as they were written.
>
> **Old section numbers.** A reference such as "SPEC §8" in the code, or in a write-up dated before 2026-12-24, means v0.7.
>
> Points marked **(open)** are not settled. They are collected in §14.

---

## 1. Summary

paclib is a Lean 4 library, together with the tools that build it **(open)**.

- **The library** is a web of many small theorems that connect bigger ones (§2).
- **The tools** find those theorems in existing Lean code. They rewrite each proof as a flat list of small facts followed by the conclusion, and wherever the same fact appears more than once they state it once, as a lemma.

There are two main tools for this:

1. The **H-formalizer** puts a proof into *H-form*: a series of `have` steps, then `show` and a proof of the goal, with no steps inside steps (§6). It works, and is good enough for now.
2. The **antiunifier** finds statements that are the same up to relabeling variables and factors them out into one lemma (§7). It works within a file and across the files of a project, names each lemma with the naming tool, and puts it where the rule of §9.1 says.

Around them are tools that generalize lemmas and definitions (§9.4), look for bundles of hypotheses and patterns (§9.2, §8.3), name and check what goes into the library (§9.1, §9.6), and present it to people as a graph and in English. §5 lists them all.

Every result is checked by Lean, and the original theorems keep their exact statements.

The project began as an attempt to apply DreamCoder (Ellis et al., 2021) to Lean: learn a library by compressing proofs, then use it to search for shorter ones. Compression turned out to save very little on proofs written by people, so making code shorter is no longer the aim. §8 tells that story.

---

## 2. Philosophy

**The theorems of paclib are like fascia.** Fascia is the web of connective tissue that links muscles together. In the same way, paclib is meant to be a library of lots of little connective facts: a web of theorems that link bigger, more interesting, human-level theorems together.

What follows from this:

- **A small lemma is not a poor lemma.** A lemma does not have to be deep, or interesting on its own, and a one-line proof is not a reason to leave it out. It earns its place by being a link that proofs share. Not worrying about whether each lemma is impressive is part of the philosophy.
- **paclib does not compete with other libraries**, such as Mathlib or Tau Ceti. They hold the muscles, and paclib is the tissue between them.
- **The analogy only goes so far.** Theorems that are interesting to humans are not ruled out, and are welcome in paclib when they turn up.

**An example.** The definition `Preserves` in §9.2 shows what paclib is after. Mathlib defines `Monotone` and `StrictMono` separately. Both say that a function carries one relation to another, and `Preserves` names that shared idea and links the two.

**A proof is a graph.** The nodes are lemmas and steps, and the edges say which ones use which. The main theorem sits at the center and everything radiates out from it, as in the dependency graph of the formalization of Fermat's Last Theorem. A step's own proof is a small graph of the same kind, and at the very bottom are Lean's axioms. The nodes should be close enough together that a person can make each leap unaided. That makes a Lean proof easier for people to read, and easier for machines to put into words.

---

## 3. Vocabulary

The three words of the slogan, as the tools now see them:

- **Pattern.** *How* a goal is proved from facts, whatever the facts are: the shape of the proof that comes after the steps. Examples are `⟨_, _⟩`, `fun h => _`, `h.elim _ _`, `le_antisymm _ _`, or an induction with one fact per case.
- **Abstraction.** A *fact* that proofs can use: a lemma, a theorem, or the statement of a step.
- **Construction.** A *bundle* of variables and hypotheses that several statements share, made into a `structure` or a `class`. A definition that names what several existing definitions share is a construction too (§9.2).

Other terms:

- **Step.** A `have` in a proof (or a `let`, `set` or `intro`; the full list is in §6).
- **Leaf proof.** A proof with no steps of its own.
- **H-form.** The proof shape defined in §6.
- **Closed statement.** A step's statement with every variable and hypothesis it uses added in front, so that it makes sense outside its proof. This is what turns a step into a lemma.
- **The same up to relabeling variables.** Two closed statements that become identical once their variables are renamed. `∀ a b : ℕ, a + b = b + a` and `∀ x y : ℕ, x + y = y + x` are the same. `2 ∣ 4` and `3 ∣ 9` are not: they differ in constants, and making one lemma of them would be *generalization*.

---

## 4. Goals

1. **G1. Readable proofs.** Put Lean proofs into H-form.
2. **G2. State each fact once.** Where a statement appears more than once, up to relabeling variables, factor it out as one lemma, with a proof in H-form (§9.1).
3. **G3. Find patterns and constructions** in proofs that are already in H-form, once abstractions work.
4. **G4. Correct by construction.** Every output is checked by Lean, and every original theorem keeps its name and its exact statement.
5. **G5. Publish paclib** as a Lean 4 library that other projects can import.
6. **G6. Build new theory.** Build tools that generalize lemmas and definitions (§9.4). Later, propose statements that no file contains (§11).

**What is not a goal**

- **Shorter code.** A file may get longer, and H-form comes before a shorter proof (§9.1). A proof that is flat and clear is a success even if it takes more characters.
- **Picking out only impressive lemmas** (§2).
- **Competing with existing libraries or theorem provers.**
- **Changing Mathlib.** We read Mathlib. We don't open pull requests against it.
- **Keeping the original layout.** Comments and formatting inside rewritten proofs may be lost.
- **Changing definitions while rewriting proofs.** Lean does not care which proof a theorem has, so replacing a proof is safe for the code that uses it. Replacing a definition is not (§9.3).
- **Lean 3.**

---

## 5. The tools

The first two tools rewrite a Lean file, in this order:

```
original Lean file
   → H-formalizer     each proof becomes steps, then show and a proof of the goal
   → antiunifier      statements that repeat become one lemma; each place uses it
   → checks           the file compiles and every original statement is unchanged
   → library          the shared lemmas are sorted and go into paclib by pull request (§9.6)
```

The others read the library, or another project, and report what they find. A person or Claude decides what comes of it.

**Which tools work, how to run each one, and where its page is, is in [TOOLS.md](TOOLS.md).** It is kept there and not here, so that there is one list to update. This table says what each tool is for and where its rules and its code are.

| Tool | What it is for | Rules | Code |
|---|---|---|---|
| **H-formalizer** | Puts proofs into H-form | §6 | `Paclib/Tactic/HForm.lean`, `scripts/hform/` |
| **Step namer** | Names `have` steps, as the last stage of the H-formalizer | §6.3 | `Paclib/Tactic/StepNames.lean` |
| **H-form skill** | Tells Claude how to do the proofs that the H-formalizer can't finish | §6 | [docs/skills/h-form](docs/skills/h-form/SKILL.md) |
| **Antiunifier** | Finds statements that are the same, and factors them out | §7 | `Paclib/Tactic/AU/`, `scripts/au/` |
| **Join** | Looks for one general lemma for statements that differ in a constant or a type | §7.1 | `Paclib/Tactic/Gen/Join.lean`, `scripts/gen/join.py` |
| **Repeats inside one proof** | Finds facts that one proof proves twice, and halves that mirror each other | — | `Paclib/Tactic/Gen/Repeats.lean`, `RepeatsBatch.lean`, `scripts/gen/repeats.py` |
| **Repeats into lemmas** | Writes the lemma and the calls for what the last three find, in any project ([factor](docs/factor.md)) | §7 | `Paclib/Tactic/Factor.lean`, `scripts/au/factor.py` |
| **Naming tool** | Suggests Mathlib-style names for a statement | §9.1 | `Paclib/Tactic/Naming.lean`, `Naming/` |
| **Review check** | Checks what a pull request adds, and lists what a person should look at | §9.6 | `Paclib/Tactic/Review.lean`, `scripts/review/` |
| **exact? check** | Asks whether Mathlib already proves a lemma | §9.1 | `scripts/exact/` |
| **Generalization tools** | Turn constants into variables, in a lemma or a definition | §9.4 | `Paclib/Tactic/Gen.lean`, `Gen/`, `scripts/gen/` |
| **Search for weaker assumptions** | Finds type classes that are stronger than a proof needs | §9.4 | `Paclib/Tactic/Gen/Classes.lean`, `scripts/gen/classes.py` |
| **Theorems for systems of rings** | States a theorem about several rings for a system of any number | §9.4 | `Paclib/Tactic/Gen/System.lean`, `scripts/gen/systems.py` |
| **Search for shared parts of definitions** | Finds definitions that match exactly in a part | §8.2, §9.2 | `scripts/d1/` |
| **Bundle search** | Lists the sets of hypotheses that come up most | §9.2 | `Paclib/Tactic/Bundles.lean`, `scripts/bundles/` |
| **Families** | Reads a bundle about two, three or four objects as a family of any size | §9.2 | `Paclib/Tactic/Families.lean` |
| **Patterns census** | Lists the shapes that come up most in proofs | §8.3 | `Paclib/Tactic/Patterns.lean`, `scripts/patterns/` |
| **Graph** | Draws which result uses which, in layers | — | `Paclib/Tactic/Graph.lean`, `scripts/graph/` |
| **Translator into English** | Puts statements and proofs in English, without a language model | — | `Paclib/Tactic/English/`, `scripts/english/` |
| **Extractor** | Reads proof terms from Lean files and prints them back (M0) | v0.7 | `Paclib/Tactic/Extract.lean` |
| **Scores** | Scores the experiments on H-form and the antiunifier | §10 | `scripts/e1/score.py`, `scripts/au/bar.py` |

What is not built yet is in §8.4 and §11.

**Where things live.** The repository copies Mathlib's layout (project owner, 2026-12-25 and 2026-12-27). A lemma is at the path of the Mathlib file it belongs next to (§9.1), so anyone who knows where something is in Mathlib knows where it is in paclib. Folders are not merged or renamed, even when two of them cover one subject: `Algebra/Group` and `GroupTheory` are separate because they are in Mathlib. The tools are in a folder next to the mathematics, and each is treated the way Mathlib treats a tactic.

```
Paclib/
  Tactic/        the tools: the H-formalizer (HForm), the antiunifier (AU), …
  Algebra/       mathematics, in folders named by subject as in Mathlib
  GroupTheory/
  Order/         … and 16 more
CaseStudies/     what the library and the tools do to other people's Lean, checked by CI
docs/            a page for each tool, each source and each experiment (docs/README.md lists them)
deprecated/      retired code, outside the library
  Learned/       results of the old compression pipeline
```

The Python scripts that run the tools and keep score are in `scripts/`.

The compression pipeline (`compress`, `tactics` and `generalize`, with Stitch) is still in the repository. Its results are in `deprecated/`, but nothing new is built on it. CI checks them only when a file that they depend on changes (`.github/workflows/experiments.yml`).

---

## 6. H-form

A proof in H-form is a list of steps, then `show [goal]`, then a proof of the goal:

```lean
theorem foo (args) : G := by
  have s₁ : A := by …                          -- each step has a leaf proof
  have s₂ : ∀ y, P y → Q y := fun y hy => by …
  show G
  …                                            -- a leaf proof of G that uses the steps
```

### 6.1 The procedure

H-form is defined by the procedure that produces it (project owner, 2026-12-20), applied until the proof no longer changes:

1. Recursively put the proof of every existing `have` into H-form.
2. Turn each bullet into a step `have s : [the bullet's goal] := [its proof]`. The cases of a split (`cases`, `induction`, `rcases` with `|`, `match`, `by_cases`) are treated like bullets. Each case becomes a step, stated for all values of the case's variables and hypotheses, and the split itself stays in the proof of the goal.
3. Turn a tactic that changes a hypothesis into a step that states the changed hypothesis. The old hypothesis stays. A tactic that changes hypotheses and the goal together is split when it can be (`simp at h ⊢`). When it can't (`subst`, `cases h`, `simp_all`), it moves into the proof of the goal.
4. Write every tactic that can be a `refine` with a proof term that way (`intro`, `apply`, `exact`, `ext`, `use`, `constructor`, `by_contra`, …). The goals it leaves are treated as bullets.
5. Write `show [goal]` after the steps, and move the tactics that change the goal below it, and every `obtain` and `choose` (§6.3).
6. Hoist nested steps, adding the variables and hypotheses they need to their statements, so that no step contains steps of its own.
7. Remove steps that nothing uses.
8. Repeat until nothing changes.

Step 4 comes before step 5 to avoid going around in circles.

### 6.2 What a leaf proof may contain

A step's proof, and the proof of the goal, may use any tactics on the goal, with five limits:

- no steps of its own;
- no tactic that rewrites a hypothesis and leaves the goal open;
- each case or bullet is one `exact` (or `rfl`), after any `intro`s, `obtain`s and `choose`s. Everything else in it is a step of its own (§6.1, step 2), also when it is a single tactic such as `simp` (project owner, 2026-12-28);
- the `exact` of a case or bullet builds no proof inside: it applies a step, a hypothesis or a lemma to things that have names (project owner, 2026-12-28; details in §6.3);
- what follows an `obtain` or a `choose` is a single tactic, after any further `intro`s, `obtain`s and `choose`s (it is about the witness, so the rest belongs in steps, §6.3).

Tactic proofs and proof terms are both fine.

What counts as a step: `have`, `let`, `set`, `intro`, and `rintro` that only names things. `generalize` and `lift` count as tactics on the goal. `obtain` and `choose` are not steps (§6.3). A `rintro` with a bare `rfl` in it is a `subst`, and one with `|` is a split, so neither may stand in a case or bullet.

### 6.3 Details

- **`obtain` and `choose` stand below the `show`** (project owner, `obtain` on 2026-12-17 and again on 2026-12-27, `choose` on 2026-12-27; from 2026-12-20 until then both counted as steps). What the proof needs of the witness is proved first, in `have` steps, for every element of the type that satisfies the hypotheses:

  ```lean
  -- before                                 -- after
  obtain ⟨x, hx⟩ := h                       have s (x : α) (hx : P x) : Q x := …
  have s : Q x := …                         show G
  show G                                    obtain ⟨x, hx⟩ := h
  exact foo x s                             exact foo x (s x hx)
  ```

  The steps no longer depend on a witness that only this proof has, so the antiunifier can compare them with the steps of other proofs. The same goes for the other ways to take a witness out: `rcases h with ⟨x, hx⟩`, `rintro ⟨x, hx⟩` and `have ⟨x, hx⟩ := h`. For `choose f hf using h`, the steps are stated for every function `f` that satisfies `hf`. A `let` built from the witness becomes a function of it (`let w (v : α) := …`). An `obtain` with alternatives (`h | h`) is a split, and `obtain rfl := h` is a `subst`.
- **A new existence is a step of its own.** `obtain ⟨x, hx⟩ : ∃ x, P x := by …` states a fact, so it becomes `have ex : ∃ x, P x := by …`, and `obtain ⟨x, hx⟩ := ex` below the `show`. When the existence is a hypothesis, or a lemma applied to arguments, there is no new fact to state. (This part was proposed while carrying out the rule and is not yet confirmed by the owner.)
- **Bullets that share a witness.** When bullets prove `∃ x, P x ∧ Q x` with one unknown `x`, the `Q` bullet becomes `∀ x, P x → Q x`, the `P` bullet becomes its own step, and the witness is filled in after the `show`. If the general statement is false, the bullet stays in the proof of the goal.
- **Facts built inside a case.** A fact that the `exact` of a case or bullet builds on the spot, such as `fun j _ => hf j`, gets a `have` of its own (project owner, 2026-12-28):

  ```lean
  -- before
  · exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hf j)).mp h i hi
  -- after
  have h_support : ∀ i ∈ f.support, f i = 0 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hf j)).mp h
  · exact h_support i hi
  ```

  `exact foo x hx` stays as it is, because a `have` for it would only repeat the goal. The reading is strict: already `exact Or.inl (h_eq_one h0)` breaks the rule, because `h_eq_one h0` has no name. In detail:
  - *Things with names* are variables, hypotheses, steps and lemmas, the parts `h.1` and `h.2` of a hypothesis, pairs `⟨x, hx⟩` of things with names, and all objects, such as `n + 1`, unless a proof is built in them. `h.symm`, `h.le` and `hp.two_le` are lemmas applied to `h`, so inside an `exact` they count as built there. (Parts and pairs are Claude's reading.)
  - *What the `exact` applies* is one step, hypothesis or lemma. For an equivalence `(foo x).2 h` counts as applying `foo`. `(foo x).symm` and `(foo x).trans h` build `foo x` first.
  - *Where the new step goes.* If the fact holds for the whole proof, as in the example, it is the step. If it depends on the case (`h_eq_one h0`), the case itself becomes the step: `have h_of_eq_zero (h0 : e 0 = 0) : e = 1 ∨ e = Equiv.swap 0 1 := Or.inl (h_eq_one h0)`, and `exact h_of_eq_zero h0`.
  - The `fun`s at the start of the `exact` are the case's `intro`s.
  - The rule is about cases and bullets only. The proof of a step, and the last `exact` of a proof without cases, may build facts inside. (Confirmed by the project owner on 2026-12-30, after thinking about a stricter rule for the last `exact`. If this ever changes, the definition changes first and the tool follows.)
- **Rewritten hypotheses.** The new step is `h'`, and everything after it uses `h'` in place of `h`. A rewrite that turns a hypothesis into `False` becomes `have s : False`.
- **Names.** A step is named by the naming tool, with `h_` in front: `have h_pow_pos : 0 < a ^ n := …`. Without the `h_`, a step called `pow_pos` would hide Mathlib's `pow_pos` for the rest of the proof. A step that proves the goal itself in one case is named after the case: `have h_of_not_reachable (hu : ¬G.Reachable w u) : …`. If the tool's name has more than 30 characters, the step stays `h1`. A name only matters inside its proof, so anyone may change it, and the command leaves a name that a person chose alone. (The owner left the choice to Claude, 2026-12-27. The limit of 30 is Claude's too.)
- **Order.** Steps come in dependency order, and a step may use earlier steps by name.
- **`let` and `set`** move up as far as their values allow. A value is substituted in only when its `let` can't be moved above a use.
- **Facts used without being named (open).** Some tactics use hypotheses silently (`grind`, `linarith`, `simp_all`) or need a local one (`subst h`). The rest of such a proof becomes a step that takes the fact as a hypothesis. This rule was proposed on 2026-12-20 and has been used since.
- **Statements of new steps.** A step takes what it needs before the colon, `have s (x : α) (hx : P x) : Q x := …`, and only the hypotheses that its proof uses. A step that uses an earlier step calls it, and does not take it as a hypothesis. When a step needs a `let` from the middle of the proof, it is stated for every value if that is still true, and otherwise with the value put in.
- **Printing.** A statement is written as the file writes it, whenever the file spells out the same statement for other values: the `nil` case of `(l.map f).sum ≤ l'.sum` is `(([] : List α).map f).sum ≤ ([] : List M).sum`. Otherwise Lean prints it. Either way it is checked to read back as the same statement.

There is also a **strict level**, the earlier definition, in which one tactic call closes each step. It is still scored, but it is not the target. Its rules, with the many decisions on particular tactics, are in v0.7 §8 (E1).

### 6.4 How well it works

The H-formalizer was developed on two batches of files and then run on a third that had been held out. These are theorems with tactic proofs, starting from the original files ([docs/E1.md](docs/E1.md) §32):

| Batch | In H-form before | After | Theorems |
|---|---|---|---|
| 1 (development) | 152 | 270 (88%) | 308 |
| 2 (development) | 178 | 327 (86%) | 379 |
| 3 (held out) | 303 | 524 (85%) | 617 |

On 24 further files, picked later for the antiunifier, it reached 610 of 766 (80%) ([docs/A1.md](docs/A1.md) §6). How it did on later batches is in [docs/h-formalizer.md](docs/h-formalizer.md).

The owner judged 80–90% enough for now. The failures looked at were tooling bugs or the unnamed facts above, and nothing pointed to a problem with the definition. The skill covers the rest, and the tool can be improved later.

These numbers do not ask for the `show` of §6.1, step 5, and they count `obtain` and `choose` as steps, as the rule was then. The command below asks for the `show`, with `obtain` and `choose` below it.

### 6.5 Running it on files

`python3 scripts/hform/run.py PATH...` takes files or folders. It rewrites the proofs that are not in H-form, keeps a new proof only if its file still compiles, checks that no statement changed, names the steps, and lists what it could not finish, with the reason. With `--check` it changes nothing and only lists.

[docs/h-formalizer.md](docs/h-formalizer.md) has an example, the options, how well it did on each batch, and what it can't do. It judges a theorem by the first `by` block of its proof, so a proof that is a term with several such blocks is only partly checked.

---

## 7. The antiunifier

### 7.1 What it does

How to run it is in [docs/antiunifier.md](docs/antiunifier.md).

Set by the project owner on 2026-12-24, and changed on 2026-12-27 to put H-form before length:

Determine whether two statements are equal up to relabeling variables. If they are the same, factor them out, and take a proof in H-form.

In practice:

1. Take every theorem in a file, and every step of its H-form proofs as a closed statement (§3).
2. Group the statements that are the same up to relabeling variables.
3. Turn each group into one lemma, with a proof from the group that is in H-form, the shortest if there are several (or the next one, if that one does not compile). If one of the statements is already a theorem, use that theorem. The scripts still choose by length alone. In a file that is in H-form this rarely matters, because the proof of a step has no steps of its own.
4. Replace each place in the group with a use of the lemma.
5. Check the file (§10.1).

**There are no quality filters.** A lemma is not dropped for being easy, short, or a restatement of something simple (§2).

**There is no generalization here.** Statements that differ in a constant do not match, and neither do twin lemmas about, say, left and right. `scripts/au/sources/near.py` lists such pairs for a person to read ([the runs on paclib and Tau Ceti](docs/antiunifier-runs.md) §5). A second tool, `paclib join`, looks for one general lemma that covers such a group ([join](docs/join.md)). It missed its bar twice (§8.3), and it only reports.

**What counts as the same**

- The order of the **variables** counts, and the order of the **hypotheses** does not (settled with the project owner, 2026-12-25). Hypotheses are sorted before statements are compared.
- A hypothesis that is stated twice counts once.
- Whether a variable is explicit, `(x : α)`, or implicit, `{x : α}`, does not count (since 2026-12-28; before that, equal statements in different files did not match for it).
- The order of the **type classes** does not count, so `[Fintype ι] [Fintype κ]` and `[Fintype κ] [Fintype ι]` are the same (since 2026-12-28).
- Which way Lean found an instance does not count (since 2026-12-28). The order of `ℕ` comes from its lattice or from its linear order, and both are the instance that Lean finds for `ℕ`. An instance that Lean does not find by itself still counts, and so does one that is only turned on in some files. With two topologies on a type, it matters which one is meant.
- Matching works within one file and across the files of a run (A4). A lemma shared across files goes where §9.1 says.
- Each new lemma gets the naming tool's first suggestion that is not taken (A4). A person or Claude then checks it by the rule of §9.1. If a suggested name already belongs to a theorem with the same statement, no lemma is made and the members call that theorem.

**How well it works** (milestone A3, 2026-12-24, [docs/A1.md](docs/A1.md) §12):

| | Development files | Test files |
|---|---|---|
| Files that pass the gate (§10.1) | 7 of 7 | 28 of 28 |
| Groups of the same statement | 199 | 220 |
| Factored out | 161 (81%), and 13 more already were | 146 (66%) |
| New lemmas | 86 | 104 |
| Existing theorems now used instead | 75 | 42 |
| Places that now use a shared lemma | 310 | 296 |

The test files are the 28 that A2 had already been run on, so they were not unseen. Most of the test groups that were not factored out failed because the lemma, or a use of it, did not compile (57 of 74). These are concentrated in two files, Imo 2014 P6 and Imo 2020 P4.

**Across files, with names** (milestone A4, 2026-12-25, [docs/A4.md](docs/A4.md)). Run on 13 files of Tao's measure theory companion (chapters 1.1 to 1.3), each importing the one before:

| | Within one file | Across files |
|---|---|---|
| Files that pass the gate (§10.1) | 13 of 13 | |
| Groups of the same statement (members) | 246 (594) | 22 (64) |
| Factored out | 210 (85%) | 18 (82%) |
| New lemmas: in the library, after a definition, before the first member | 51, 24, 106 | 2, 2, 3 |
| Existing theorems now used instead (of them in Lean or Mathlib) | 29 (3) | 11 (1) |
| Places that now use a shared lemma | 477 | 46 |

The web does reach between files, but thinly: 22 of 268 groups. Half of them are facts of chapter 1.1 that chapter 1.2 proves again, and in 10 of the 18 the later file had re-proved an earlier file's theorem. The library lemmas were staged in `scripts/au/a4/library`. 13 of the 53 are in paclib now, in general form, and Mathlib covers the others ([exact-rule](docs/exact-rule.md)).

### 7.2 What the earlier versions taught us

Two earlier versions tried to do more. **A1** turned differing constants into variables and tried to recover the lemmas a careful person would write. **A2** was narrowed to merging repeated arguments, but still turned constants into variables.

| | A1 (2026-12-22) | A2 (2026-12-24) |
|---|---|---|
| Files | 23, and Euclid–Euler | 28 held-out files |
| Hand-written target lemmas found | 1 of 22 | 1 of 23 |
| Lemmas kept | 13 | 12 |
| Lemmas the owner would keep | 12 of 13 | 12 of 12 |
| Every file compiles, statements unchanged | yes | yes |
| Verdict against its bar | FAIL | FAIL |

- **What the tool produced was good. It produced too little.**
- **Generalizing is the hard part.** Turning constants into variables gives a lemma that needs the right hypotheses and a new proof. In 10 of A2's 22 misses, the tool had matched the right places, but its lemma was filtered out or could not be proved.
- **The filters worked against the point of the library.** They dropped lemmas for being easy.
- **Tuning did not carry over.** A2 found 6 of the 10 lemmas it was tuned on, and 1 of 23 on new files.

On the same 28 files, where A2 kept 12 lemmas, A3 made 104.

---

## 8. Milestones

### 8.1 Milestones, up to 27 December

Every milestone from M4a to A2 had a pass/fail bar that was written down before the run. The bars are in v0.7 §8. All dates are in December 2026.

| Milestone | Question | Result |
|---|---|---|
| **M0** | Can proofs be read out of Lean and written back? | **Yes.** 100% of the toy corpus, 99.7% of a Mathlib slice ([M0](docs/M0.md)) |
| **M1a** | Can repeated sub-proofs become `have`s? | **Done**, same rates ([M1a](docs/M1a.md)) |
| **M1b, M1c** | Does a learned library shorten Mathlib proofs? | **Barely.** 0.77% and 0.41% ([M1b](docs/M1b.md), [M1c](docs/M1c.md)) |
| **M4a** | Can families of similar theorems become one general theorem? | **FAIL.** 865 families, 30 provable, none worth its size ([M4a](docs/M4a.md)) |
| **M1d** | Does less polished code compress better? | **INCONCLUSIVE.** At most 1.42% ([M1d](docs/M1d.md)) |
| **C1** | Can Claude suggest a lemma for each group of repeated steps? | **FAIL.** 21% of 372 groups. 57% of the lemmas kept were real mathematics or a proof technique ([C1](docs/C1.md)) |
| **E1** | Can proofs be put into a flat `have`/`show` form by a tool? | **FAIL** against its first bar. Continued with a new definition, and **done for now** at 85–88% ([E1](docs/E1.md)) |
| **A1** | Can the antiunifier find the lemmas a careful person would? | **FAIL.** 1 of 22 ([A1](docs/A1.md) §5) |
| **A2** | Can it merge repeated arguments? | **FAIL.** 1 of 23 ([A1](docs/A1.md) §11) |
| **A3** | Can it factor out statements that are the same up to relabeling variables? | **Yes, within one file.** 146 of 220 groups on the test files. It had no bar ([A1](docs/A1.md) §12) |
| **Generalizer** | Can constants in a proof or definition become variables, with what the proof uses as hypotheses? | **First version: FAIL**, 13 of 30 lemmas worth stating. **With the rules of §9.4: PASS**, 23 of 30 lemmas (bar 15) and 21 of 30 definitions (bar 20), on files not seen before ([generalize](docs/generalize.md)) |
| **A4** | Can it also name its lemmas, match across files, and place each lemma by §9.1? | **Yes.** On 13 measure theory files: 228 of 268 groups factored, 18 of the 22 that span files. It had no bar ([A4](docs/A4.md)) |
| **A5** | Do the tools work on large projects written by AI models, and do two proofs of one theorem share anything? | **They run**, on four large projects. The two VP ≠ VNP proofs share no statement, and the two refutations of ETH five small ones. 341 statements that repeat inside the projects were candidates for paclib ([A5](docs/A5.md)). It had no bar |

**What we learned.** Across five corpora and about 13,000 theorems, a learned library never saved more than 1.5% ([docs/M1-summary.md](docs/M1-summary.md)). What repeats across files is mostly routine tactic text that `simp` and `grind` already handle. What is worth sharing is a repeated *fact*. In the [Euclid–Euler case study](docs/case-studies/euclid-euler/README.md), copying the repeated text into a macro saved less than 1%, while a clean-up by hand that stated the repeated fact as a lemma shortened the proof by 42%. H-form and the antiunifier come from that observation.

**Dropped.** Wake search (M2) and dreaming (M3) needed a learned library, and there wasn't one. Reorganizing files (M5) was a way to save space, so it is set aside too **(open)**.

### 8.2 Shared parts of definitions

The antiunifier produces shared lemmas. The same can be done for definitions (§9.2). A small trial (**D1**, 2026-12-25, [docs/D1.md](docs/D1.md)) asked whether definitions have parts that match exactly, up to renaming. **They do.**

| In Mathlib | Groups |
|---|---|
| Definitions that share a part | 243 |
| … of these, only constructors of inductive types | 37 |
| … Mathlib already names or links the shared part | 110 |
| … no name or link that the search could see | 96 |

Most of the 96 share only one short condition, such as "`s` is open".

Two shared parts were carried through by hand. They are paclib's first definitions of its own:

- **`IsRoundedDiv`** is what floor division and ceiling division have in common.
- **`AdaptedIntegrable`** is what submartingales and supermartingales have in common.

Each is linked to Mathlib's originals, and lemmas proved once for it give back several of Mathlib's lemmas, with their statements unchanged. Since 2026-12-27, `generalize_decl` writes the common definition of several, with links, when they differ only in constants (§9.4).

### 8.3 Since 27 December: feeding paclib, and work in rounds

Only three tools have had a bar since the generalizer, all in round 4: join, the search for repeats inside one proof, and the step that turns repeats into lemmas. The library grows from other repositories (§9.6), and the tools are built and tried on it as it grows. Since 28 December the work goes in rounds of four turns, one pull request at a time (project owner, 2026-12-28): build a tool, test the tools, add mathematics, run the existing tools on paclib. Claude decides which tool and which mathematics come next.

| Round | Tool | Test | Mathematics | Running the tools on paclib |
|---|---|---|---|---|
| Before the rounds | review check, H-formalizer for files, patterns census, bundle search, families | antiunifier on paclib and Tau Ceti ([runs](docs/antiunifier-runs.md)) | crypto-notes, CSLib, formal-conjectures, Tau Ceti, abc-lean, and the A5 statements | — |
| 1 | [graph](docs/graph.md) | theorems for systems of rings, by hand ([bundles](docs/bundles.md) §7) | [Stacks](docs/stacks.md) | 16 lemmas more general, five new, six out ([existing tools](docs/existing-tools.md) §1 to §5) |
| 2 | [translator into English](docs/english.md) | naming tool, on the names overruled before ([naming](docs/naming.md)) | [CFSG](docs/cfsg.md) | 86 lemmas more general, most with weaker type classes; seven new, four out (§6 there) |
| 3 | theorems for systems of rings ([bundles](docs/bundles.md) §8), and a search for weaker classes ([existing tools](docs/existing-tools.md) §7) | translator, on three proofs that the owner rewrote | [gln](docs/gln.md) | 14 lemmas with weaker assumptions; short exact sequences as arguments (§8 there) |
| 4, under way | [join](docs/join.md), for statements that differ in a constant or a type, and [repeats inside one proof](docs/repeats.md). Then the step that [turns repeats into lemmas](docs/factor.md) | | | |

What was settled on the way:

- **Patterns census.** Patterns are a **catalogue**, not tactics (project owner, 2026-12-28, [patterns](docs/patterns.md)). A shape that turns out to state a fact becomes a lemma, as three have so far (Claude's addition).
- **Bundles are real objects**, and paclib wants to keep them (project owner, 2026-12-28, [bundles](docs/bundles.md)). Three structures have been written by hand: two for Tau Ceti (§5 there), and `RingSystem` for the homomorphisms between several rings, after an idea of the project owner (§6 there). Theorems about several rings are stated for a `RingSystem` and not for three explicit rings, and Mathlib's theorems apply to one as they are (§7 there). `GroupExtension`, a structure of Mathlib, came into use the same way.
- **Generalization is part of the work now** (project owner, 2026-12-26). It was parked until the basics were done.
- **The naming tool is good enough for drafts** (agreed with the project owner, 2026-12-30). The same statement always gets the same name, which is its main point, and the names need not be perfect. What is still worth fixing is a name that misleads, such as one that leaves out a hypothesis without which the statement is false. The tool names new lemmas and never renames old ones by itself.
- **H-form stays as it is** (project owner, 2026-12-30, §6.3).
- **Join missed its bar twice** (2026-12-30, [join](docs/join.md)), each time on files not seen before. The first version had 3 of 30 lemmas worth stating (bar 15), and found none of A2's 23 target lemmas (bar 5). The second kept 8 lemmas from 80 files (bar 15), and 4 of them are worth stating (bar half). Two ways to make it see more, a standard form for statements and unfolding definitions, found no new general lemma on the same 80 files (2027-01-02), so neither was kept.
- **The search for repeats inside one proof missed its bar twice** (2026-12-30, [repeats](docs/repeats.md)), each time on files not seen before. In the second run it found 6 lemmas in 120 files (bar 8), 4 of them worth it (bar 5), and 2 of 20 repeats that Claude saw by reading (bar 8). It does find what the project owner noticed in `MonoidHom.relIndex_range_ker_mul_of_finite_ker`.
- **Repeats become lemmas in any project** (2027-01-02, [factor](docs/factor.md)). One step writes the lemma and the calls for what the antiunifier, join and the search inside one proof find. It missed one measure of its bar in each of two runs on files not seen before. In the first, 56% of the repeats became lemmas (bar 70%), and in the second 93%. Of the lemmas, 10 of 20 and then 6 of 20 were worth having (bar 10). No file broke in 138.
- **Join keeps two general lemmas** when neither follows from the other (project owner, 2027-01-02).

### 8.4 Next

Not started, with the next one first. The order after that is Claude's to choose, and can change.

1. **A constructions tool** that writes the structures which the bundle search finds, with the links (§9.2). Choosing the fields was a mathematical decision each time so far, so the tool should propose and a person choose.
2. **A skill for English proofs**, for what the translator can't do by rule: leaving out the obvious, and saying the main idea first ([english](docs/english.md) §3).

What the tools that exist are still missing is on their pages. The main points: the generalizer has to be told what to generalize in a lemma, the search for weaker classes finds 58 of 78 known cases, the bundle search does not see structures that cover part of a bundle, and the translator needs more of the owner's corrections.

**Publishing** (§9) comes after the tools. Two more tools are for later: a browser interface and a statement inventor (§11).

---

## 9. The library

### 9.1 What goes in

The starting point is every shared lemma the antiunifier finds, with no selection by quality (§2).

**paclib builds on Mathlib** (settled with the project owner, 2026-12-25)

- Lemmas are stated using Mathlib's definitions and paclib's own. Mathlib's definitions are not copied: to Lean, a copy is a different thing, and theorems about the original would not apply to it.
- paclib adds its own definitions for the parts that existing definitions share, and links each original to the new one (§9.2).
- Existing statements do not change. A new lemma may be stated with the new definition. The old lemma keeps its statement and gets a short proof through the link.
- What this gives up: Mathlib's own definitions keep their repetition. The shared part sits beside them instead of replacing anything, which suits the fascia idea (§2).

A lemma about definitions that only one project has is not covered by this. For now it stays in the rewritten file **(open)**.

**Where a lemma shared across files goes** (settled with the project owner, 2026-12-25)

- The dependency graph sets the limits. The lemma comes after everything its statement and proof use, and before everything that uses it.
- Often several places fit. Pick the earliest, which is usually next to the last definition its statement mentions.
- The proof must fit there too: it may not need a later file, or depend on a theorem that uses the lemma.

**H-form comes before a shorter proof** (settled with the project owner, 2026-12-27)

- Every proof that goes into paclib is in H-form (§6), and CI checks it. A proof that is one term or one tactic has no steps, so it is in H-form as it is and needs no `show`.
- The reason is what the steps are for. When the `have` statements of different theorems antiunify, even across files, they are abstracted out into theorems of their own (§7). A shorter proof that hides its steps gives the antiunifier nothing to find.
- Length only decides between proofs that are both in H-form, and a step is not folded away to make a proof shorter. Whether a step is useful elsewhere is for the antiunifier to find out.

**What Mathlib already proves: the exact? rule** (settled with the project owner, 2026-12-25, [docs/exact-rule.md](docs/exact-rule.md))

- A lemma does not go into paclib if `exact?` proves it from Mathlib alone. The proof `exact?` finds applies one theorem that Mathlib or Lean already has, so the lemma is an instance of a pattern that is already there.
- Each lemma removed this way is recorded with the proof `exact?` found. That record is the start of paclib's patterns.
- `exact?` runs with Mathlib imported and nothing from paclib, so it cannot find the lemma itself or a neighbour. For lemmas about paclib's own definitions, the check has a copy of the definitions and none of the lemmas. A proof counts only once it compiles, and a time-out counts as not proved (`scripts/exact/check.py`).
- A statement that restates a Mathlib theorem on purpose, to show that a shared part gives it back (§9.2), is an `example`, not a theorem.
- First use (2026-12-25): 10 of the 27 D1 lemmas, all of them such restatements, and 26 of the 53 lemmas A4 staged. The other 27 A4 lemmas went into `Paclib/` (the `Lemmas` library).
- A lemma that is a case of one Mathlib theorem does not go in either, even if `exact?` misses it (settled with the project owner, 2026-12-27). To see this, put the statement in general form first: constants become variables, equations are substituted, and hypotheses that are not needed go. For example, `K ≤ K ^ 8` is a case of `Nat.le_self_pow`. The Mathlib theorem is recorded, as above. First use: 115 of the 341 statements of A5 ([A5-library](docs/A5-library.md)). The A4 lemmas have been checked for this since, and 14 of the 27 are out ([exact-rule](docs/exact-rule.md)).
- A lemma that needs more than one Mathlib theorem still passes, however short its proof is (§2).

**Names** (2026-12-27; the owner left the choice to Claude, and either may change a name later)

- **A lemma has the name that the naming tool gives it, unless there is a clear reason against it.** That name is the first suggestion that is not taken and has at most 40 characters after the namespace. In Mathlib, 96% of names are that short. The namespace is still chosen by hand.
- **The reasons are:** the name is too long, it reads as a different or a false statement, it says too little (`pos`, `exists_and`), or it goes against Mathlib's own habit. [naming](docs/naming.md) has the list, with examples.
- **Definitions are named by hand.** The tool only reads statements.
- **Steps** follow §6.3.
- Each pull request lists the lemmas that do not have the tool's name, with the reason for each, and the new definitions. The review check finds them (§9.6). The count goes into the table in [naming](docs/naming.md), so that it shows whether the tool gets better.
- Until paclib is published, a lemma that is renamed does not keep its old name. Every use changes with it.
- First use (2026-12-27): 167 of the 367 lemmas were renamed, at 329 places. 110 have a name that is not the tool's.

**To settle before publishing**

- **What Mathlib already has.** Settled by the exact? rule above. The antiunifier does not apply it yet: it catches a Mathlib theorem only when the naming tool suggests its name, and the rule is run afterwards. The lemmas A4 placed in the corpus files have not been checked.
- **Statements.** Variables and hypotheses go before the colon, each hypothesis on its own line when there are many. This is only partly done.
- **Long statements.** Statements that Lean prints can be much longer than a person would write. Prefer the source text, or break them up.
- **Proofs inside statements.** Lift a `(by grind)` inside a statement out to a `have` where possible.
- **Proofs with `sorry`.** They are left out for now. They could be put into H-form with the `sorry` carried along.

### 9.2 Constructions

**Shared parts of definitions.** When definitions have a part in common, the shared part becomes a new paclib definition, and each original is linked to it. The lead example:

```lean
-- Mathlib:  Monotone f    says  a ≤ b → f a ≤ f b
--           StrictMono f  says  a < b → f a < f b

def Preserves (r : α → α → Prop) (s : β → β → Prop) (f : α → β) : Prop :=
  ∀ a b, r a b → s (f a) (f b)

-- the links
theorem monotone_iff_preserves   : Monotone f   ↔ Preserves (· ≤ ·) (· ≤ ·) f := Iff.rfl
theorem strictMono_iff_preserves : StrictMono f ↔ Preserves (· < ·) (· < ·) f := Iff.rfl

-- proved once; the versions for Monotone and StrictMono follow through the links
theorem Preserves.comp (hg : Preserves s t g) (hf : Preserves r s f) : Preserves r t (g ∘ f) :=
  fun a b h => hg _ _ (hf a b h)
```

`Preserves` turns `≤` and `<` into variables, which is generalization (§9.4): `generalize_decl Preserves := Monotone, StrictMono, Antitone` writes it, with the links. The first step looks only for parts that already match up to renaming. The two found so far are in `Paclib/Algebra/Order/Floor/Div.lean` and `Paclib/Probability/Martingale/Basic.lean` (§8.2).

**Structures and classes.** Fields that several structures or classes share become a smaller paclib structure, with a proof that each original gives one. The originals are not changed. The same idea applies to the constructors of inductive types, but how it would work there is not worked out yet.

**Bundles.** When several steps, lemmas or theorems share a set of variables and hypotheses, that set becomes a `structure`, and the statements take it as one argument.

The first step is a search that only lists them (2026-12-28, [docs/bundles.md](docs/bundles.md)). A bundle there is a set of hypotheses, tied together by the terms they are about, that several theorems have in their statement or in a step, up to renaming variables. By Claude's reading, 10 of the 20 at the top of Mathlib's list with three or more hypotheses are real mathematical objects, such as a prime ideal over a prime ideal. Pairs rarely are, and paclib itself has almost no bundles yet. The first large one came up on 2026-12-30, two short exact sequences with homomorphisms between them, and the theorems use Mathlib's structure `GroupExtension` for it since ([existing tools](docs/existing-tools.md) §8).

**Families.** A bundle often spells out one idea for two, three or four objects. The variables that play the same role then become a family with any index type, and the hypotheses become laws about the indices (2026-12-28, [docs/bundles.md](docs/bundles.md) §6). Lean checks that the bundle is a case of the family. Whether the family is the right generalization is for a person to say, above all when the bundle has only two members.

**Rules**

- **Classes or structures.** Follow Mathlib's rule: a `class` is for an interface that many types can satisfy, and a `structure` or `inductive` is for concrete data. A concrete inductive type is never turned into a class.
- **Inductive types** with several constructors are not restructured. The code around them can be shared instead, for example through a common recursion principle.
- **No new diamonds.** When paclib's own structures would provide the same field twice, the field goes into one common ancestor, and Lean checks that both paths to it agree.

### 9.3 Safety for code that depends on a rewritten file

- Lemmas and constructions are added next to the originals. Theorems may be re-proved from them right away.
- Definitions stay as written, and are never replaced. A new construction comes with a lemma that links it to each original.
- A change is accepted only if everything that depends on the file still builds.

### 9.4 Generalization

There are two kinds (project owner, 2026-12-26):

- **Definitions.** Constants become variables, and the old definition is the new one at those constants.
- **Lemmas.** Start from an existing proof. Constants become variables, and the properties of the constants that the proof uses become new hypotheses. This avoids false statements, because the proof shows which constants can change.

The rules of §9.2 apply: the general form is added next to the original, the original keeps its statement, and a link gives it back.

**What is kept** (project owner, 2026-12-26). Being correct is not enough. The tools keep a general form only if it follows these rules:

- **A general definition covers two or more definitions**, and at least one useful lemma can be proved once for it and then applies to all of them. `Preserves` covers `Monotone`, `StrictMono` and `Antitone`, and `Preserves.comp` holds for all three. `Function.Injective` and `Function.Surjective` have a common form too, but no lemma was found that is about both, so it is not kept.
- **A general lemma has no new hypothesis that is nearly the theorem itself**, and none that is only a step copied from the proof.
- **A general lemma may cover a single original** if it needs no new hypotheses, such as a fact about `ℝ` that holds in any ordered ring.

**What else can be varied** (since 2026-12-30). A type variable can get weaker classes, `#generalize THM over R`, and theorems about several rings can be stated for a system of rings, `#generalize THM over RingSystem`. [docs/generalize.md](docs/generalize.md) says which command to use for what.

`generalize_decl` refuses a result that breaks a rule and says which one. `(keep)` overrides it, for trying things out. "Nearly the theorem", "a step" and "useful" are judged by the tool with simple tests ([docs/generalize.md](docs/generalize.md)), so a person still reads what goes into the library.

**First use: circuits.** The VP ≠ VNP proofs of Anthropic and OpenAI define a circuit differently: in what is free, what costs a gate, and whether there is subtraction. Both are cases of `Paclib.StraightLine` (`Paclib/Computability/Circuit/Basic.lean`), and `CaseStudies/VPVNP/Links.lean` proves that they agree up to a factor of about 5 in size. That one was written by hand. Anthropic's proof also defines a circuit twice, once in the statement and once in the proof, and the tool finds the common definition of those two by itself. It finds none that covers OpenAI's too, because that is written in another way. Details and limits are in [docs/generalize.md](docs/generalize.md).

**Second use: the crypto-notes library** (2026-12-27). Four general definitions cover 24 of its definitions and four of Mathlib's: `IsDerivationOf` (refutations and proofs), `ReducibleBy` (reductions and decidable problems), `HasCostLE` (computed at cost at most `s`) and `ExpandsOn` (expansion). What went in, what did not and why is in [docs/crypto-notes.md](docs/crypto-notes.md) §3.

**Third use: CSLib and formal-conjectures** (2026-12-27). Two general definitions cover 12 of CSLib's definitions, two of formal-conjectures' and three of Mathlib's. `Relation.Square` is behind confluence, commutation and simulation, and `leastCard` is behind cofinality, the rank of a submodule and the density of a space ([docs/cslib-formal-conjectures.md](docs/cslib-formal-conjectures.md) §1).

### 9.5 Versions

paclib uses semantic versioning. Removing or changing a published declaration is a major version, and adding one is a minor version. Each release pins a Lean version and a Mathlib commit, so people who build on paclib don't see definitions shift.

### 9.6 How mathematics comes in

The process has two steps (project owner, 2026-12-27):

1. **New mathematics.** Lemmas from the repositories in [docs/corpora.md](docs/corpora.md) are put into H-form and come in by pull request. The most basic definitions and lemmas of all of them come first.
2. **Improvements.** The abstraction and generalization tools work on paclib itself, and what they find comes in by pull request too.

These are two of the four turns of a round (§8.3). There is one pull request at a time (project owner, 2026-12-28).

**Before a pull request, each lemma is sorted** (proposed as a fixed step). This is what the batches so far have done ([crypto-notes](docs/crypto-notes.md), [A5-library](docs/A5-library.md)):

1. Put the statement in general form (§9.1).
2. If it is a case of one Mathlib theorem, leave it out and record the theorem (§9.1).
3. If paclib already covers it, leave it out.
4. Name it, place it (§9.1), and credit its source in the docstring.
5. Put its proof into H-form (§6).

**The review check.** `python3 scripts/review/run.py` compares the library with the version that the branch started from, and looks at every theorem that is new or whose statement changed. It works for both steps. Run it before opening the pull request, and put its report at the top of the description. CI runs it again, and shows the report on the page of the run.

| It stops the pull request if | It lists for a person to judge |
|---|---|
| `exact?` proves a new lemma from Mathlib | new definitions, with the names chosen for them, and definitions or statements that changed or are gone |
| a new lemma states the same as another lemma of paclib, up to renaming variables and reordering hypotheses, or two files have a lemma with the same name | new lemmas that are a case of another lemma of paclib, and older ones that are a case of a new one |
| anything in the library uses `sorry`, or an axiom that is not one of Lean's three | new lemmas with a hypothesis or variable that the proof does not use |
| a new file is in a folder that `lakefile.toml` does not list, so nothing would build it | new lemmas whose proof rests on a single theorem of Mathlib, because they may be a case of it (§9.1) |
| | new lemmas on which `exact?` ran out of time |
| | new lemmas that do not have the name that the naming tool gives them; whoever opens the pull request adds the reason for each |

- "A case of" means that one application of the other lemma proves it, as `exact?` would find.
- A link between a definition of Mathlib and one of paclib (§9.2) may hold by definition. `exact?` then proves it, and it stays.
- When `exact?` misses that a lemma is a case of a Mathlib theorem, the check has only that hint about its proof. It does not judge places. Those stay with whoever sorts the batch.

**Proposed, not settled (open)**

- **The antiunifier runs on the source repositories too**, not only on paclib, because a finished lemma does not show what repeats inside the proofs. It has run on part of Tau Ceti, which gave 24 lemmas ([docs/antiunifier-runs.md](docs/antiunifier-runs.md)), and not on the others that paclib takes lemmas from.
- **What step 2 finds goes through the same sorting and check** as new mathematics.
- **When an older lemma becomes a case of a new one**, it keeps its statement and gets a short proof from the new one.

---

## 10. Checking and measuring

### 10.1 The gate

Nothing counts unless, for every rewritten file:

- the file compiles;
- every original theorem has the same name and exactly the same statement;
- no theorem that was in H-form leaves it.

### 10.2 What is measured

- **H-form:** the share of theorems with tactic proofs that are in H-form.
- **Antiunifier:** of the groups of repeated statements found, the share that is factored out, with a reason for each one that isn't. Also the number of new lemmas and of places that use them. This is a proposal, and A3 was reported this way **(open)**.
- **Reported, not judged:** file size, lemmas per file, uses per lemma, run time.

### 10.3 How experiments are run

These habits have served well, and they stay:

- The measure and its bar are written down before the run.
- Tools are developed on some files and tested on others they have not seen.
- Failures are recorded as failures.
- Corpora are pinned to a commit and fetched by scripts. Only our edits and results are committed.

### 10.4 Corpora

| Corpus | Source |
|---|---|
| Toy corpus | `ToyCorpus/`, written for this project |
| Mathlib slice | Files on logic, order and algebra (M0 to M4a) |
| *Analysis I* companion | Terence Tao, `teorth/analysis` (Apache 2.0) |
| Archive and Counterexamples | Part of the Mathlib repository |
| compfiles | Competition problems, `dwrensha/compfiles` (Apache 2.0) |
| Euclid–Euler | `CaseStudies/EuclidEuler/`, the owner's own proof |

These are the files that the experiments ran on. The repositories that paclib takes mathematics from, with sizes, versions, licences and a suggested order, are in
[docs/corpora.md](docs/corpora.md). 10 of the 15 rows of that list have been started.

---

## 11. Later ideas

- **Finding what to generalize.** `paclib common` does this for definitions (§9.4). For lemmas, the tools still generalize what they are told to. The definitions trial found a cheap way to find candidates: count an operation that comes from an instance, such as the `≤` of an order, as a variable. `Monotone` and `StrictMono` then match by renaming alone, and Mathlib has 113 more groups of matching definitions ([docs/D1.md](docs/D1.md)).
- **A browser interface** that brings the Lean, the graph and the English together, once the tools are done (project owner, 2026-12-29).
- **A statement inventor.** A separate tool that proposes statements no file contains. This is where DreamCoder's wake and dreaming phases could come back.
- **Repeated sub-graphs.** Look for groups of steps, with their dependencies, that appear more than once, and factor out the whole group (project owner, 2026-12-16).
- **Bennett's abstracted logical depth (BALD).** The owner's measure of how much work a theorem's proof does. Each lemma's depth is computed once and reused, which avoids the exponential blow-up of unfolding everything. It can describe the library, but it should not be used to throw out shallow lemmas (§2). Details are in v0.7 §5.10.
- **Sharing across projects.** A web that links big theorems should eventually reach across files and projects. A1 looked across files and found nothing worth sharing, in files that are mostly one problem or chapter each. A4 matched across 13 chapter files of one book and found 22 groups that span files (§7.1). Across projects, A5 found that two proofs of one theorem share almost no statements, because each has its own definitions ([docs/A5.md](docs/A5.md) §8). So definitions have to be linked first (§9.4).
- **A linter.** An opt-in report that points at repeated proof text. It would be right about 2 times in 5 at best ([docs/C1.md](docs/C1.md) §9).

### What remains of DreamCoder

DreamCoder learns by alternating three phases: solve problems (wake), compress the solutions into a library (abstraction), and practice on made-up problems (dreaming). paclib keeps the idea that a library grows out of what its proofs share. It no longer scores a library by the size it saves, and it does not run the loop.

---

## 12. Practicalities

- **Languages.** The tools are Lean 4 metaprograms, with Python scripts to run them and keep score. Stitch (Rust) is used only by the old compression pipeline.
- **Versions.** Lean v4.36.0 and Mathlib v4.36.0. Bump both together.
- **Licence.** Apache 2.0, matching Mathlib.
- **Compute.** CPU only. Nothing planned needs a GPU. Runs have used cloud sessions and the owner's machines ([docs/compute.md](docs/compute.md)).
- **CI** builds the tools, the library and the case studies on every pull request, checks H-form (§6.5), and runs the review check (§9.6). The committed results of M1b to C1 are checked only when a file that they depend on changes. The H-form and antiunifier results on other people's files are checked by their scripts, not by CI.

---

## 13. Risks

| Risk | What we do about it |
|---|---|
| **Repeats that differ in more than names.** Asking for the same statement up to relabeling finds many repeats, but misses those that differ in a constant. Only 1 of A2's 23 target lemmas was found this way. | `paclib join` looks for them ([join](docs/join.md)). It finds few lemmas, and none of A2's 23. |
| **Clutter.** With no filters, a file could gain many tiny lemmas. | Accepted by design (§2). Look at real output before changing anything. |
| **Statements that don't print back.** What Lean prints can fail to read back, or be very long. | Prefer the source text, check that each statement reads back, and list the ones that don't. |
| **Fitting the tools to the files we know.** This happened with A2. | Test on unseen files, and pick new ones when the old have been used. |
| **Constructions that break other code.** | Only add, never replace in place (§9.3). |
| **Lean and Mathlib change.** | Pin versions, and bump on purpose. |

---

## 14. Open questions

The text above contains a best guess for each of these. They are for the owner to settle.

1. **What is the product?** §1 says the library is the product and the tools are how it is made. The alternative is a tool that people run on their own projects, with the library as a by-product.
2. **What about lemmas on one project's own definitions?** paclib's own definitions are settled (§9.1), but this is not. In a sample of 20 generalizations from E1, about 13 were facts about a file's own definitions ([docs/E1.md](docs/E1.md) §4), so leaving them in their files could leave out a lot.
3. **How do we judge the simple antiunifier?** §10.2 proposes the share of groups that are factored out. The blind "would you keep this lemma?" review is left out, because it judges each lemma's quality.
4. ~~When does generalization come back?~~ **Settled** on 2026-12-26: now (§9.4). When reorganizing files (M5) comes back, if it does, is still open.
5. ~~Where do lemmas shared across files go?~~ **Settled** on 2026-12-25 (§9.1).
6. **Facts used without being named** (§6.3): is the rule in use since 2026-12-20 the right one?
7. ~~H-form or the shortest proof?~~ **Settled** on 2026-12-27: H-form (§9.1).
8. ~~Does `choose` follow the rule for `obtain`?~~ **Settled** on 2026-12-27: yes, it goes below the `show` (§6.3).
9. **How mathematics comes in** (§9.6): the sorting step and the three proposals at its end.

---

## 15. References

- Ellis et al. *DreamCoder: Growing generalizable, interpretable knowledge with wake-sleep Bayesian program learning.* PLDI 2021. arXiv:2006.08381.
- Bowers et al. *Top-Down Synthesis for Library Learning* (Stitch). POPL 2023.
- Cao et al. *babble: Learning Better Abstractions with E-Graphs and Anti-Unification.* POPL 2023.
- Gandhi, Tadipatri and Gowers. *Automatically Generalizing Proofs and Statements.* ITP 2025.
- Grand et al. *LILO: Learning Interpretable Libraries by Compressing and Documenting Code.* 2023.
