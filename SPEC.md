# paclib: Specification (DRAFT v0.9)

> **Patterns - Abstractions - Constructions**
>
> Status: draft for review by Lucas, the project owner. This version is of 2027-01-02. It has what all parts of the project share: what paclib is for, the definition of H-form, how the tools fit together, and the rules of the library. **What each tool should do, how it works, how it is tested and what it can't do yet is on the tool's own page** (§5). For an introduction read [ABOUT.md](ABOUT.md), and for how to run the tools [TOOLS.md](TOOLS.md).
>
> **Section numbers.** They are those of v0.8, so older references still lead to the right subject. What moved from here to a page on 2027-01-02:
>
> | In v0.8 | Now |
> |---|---|
> | §6.4, how well the H-formalizer works | [docs/h-formalizer.md](docs/h-formalizer.md) |
> | §7, the antiunifier, without what counts as the same | [docs/antiunifier.md](docs/antiunifier.md) |
> | §8.1 and §8.3, milestones, rounds and what was settled | [docs/history.md](docs/history.md) |
> | §8.2, shared parts of definitions | [docs/D1.md](docs/D1.md) |
> | §9.2, the searches for bundles and families | [docs/bundles.md](docs/bundles.md), [docs/families.md](docs/families.md) |
> | §9.4, what the generalizer has been used for | [docs/generalize.md](docs/generalize.md) |
> | §9.6, the review check | [docs/review-check.md](docs/review-check.md) |
>
> A reference such as "SPEC §8" in code or in a write-up from before 2026-12-24 means the version before those, v0.7, which is kept in [docs/SPEC-v0.7.md](docs/SPEC-v0.7.md) with every bar, rule and amendment as they were written.
>
> Points marked **(open)** are not settled. They are collected in §14.

---

## 1. Summary

paclib is a Lean 4 library, together with the tools that build it **(open)**.

- **The library** is a web of many small theorems that connect bigger ones (§2).
- **The tools** find those theorems in existing Lean code. They rewrite each proof as a flat list of small facts followed by the conclusion, and wherever the same fact appears more than once they state it once, as a lemma.

There are two main tools for this:

1. The **H-formalizer** puts a proof into *H-form*: a series of `have` steps, then `show` and a proof of the goal, with no steps inside steps (§6).
2. The **antiunifier** finds statements that are the same up to relabeling variables (§7) and factors them out into one lemma. Two more tools look for repeats that it does not see, and one step turns all of them into lemmas.

Around them are tools that generalize lemmas and definitions, look for bundles of hypotheses and patterns, name and check what goes into the library, and present it to people as a graph and in English. §5 lists them all.

Every result is checked by Lean, and the original theorems keep their exact statements.

The project began as an attempt to apply DreamCoder (Ellis et al., 2021) to Lean: learn a library by compressing proofs, then use it to search for shorter ones. Compression turned out to save very little on proofs written by people, so making code shorter is no longer the aim. [docs/history.md](docs/history.md) tells that story.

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

### 5.1 How they fit together

```
a Lean file, of paclib or of another project
   → H-formalizer             each proof becomes steps, then show and a proof of the goal (§6)
   → antiunifier,             statements that repeat: the same (§7), cases of one general lemma,
     join, #repeats           or parts of one proof
   → repeats into lemmas      one lemma for each, and each place uses it
   → the gate                 the file compiles and every original statement is unchanged (§10.1)
   → sorting, review check    a person or Claude decides which lemmas go into paclib (§9)
   → paclib
        → generalizer and     more general lemmas and definitions, and
          searches            hypotheses that belong together
        → graph, translator   for people to read
```

- **H-form comes first.** The tools that look for repeats compare steps, and a proof without steps has none.
- **The tools share three things**, which is why these are in this document: the definition of H-form (§6), what it means that two statements are the same (§7), and the rules for what goes into the library (§9).
- **The naming tool** is used by the H-formalizer for steps, by the step that writes lemmas, and by the review check.
- **The tools that search a library only report.** A person or Claude decides what comes of it. Two tools change files, the H-formalizer and the step that turns repeats into lemmas, and both put a file back if it no longer compiles.
- **No tool asks a language model anything**, so the same input gives the same result.

### 5.2 The page of each tool

Every page says, in this order, **what the tool should do, how to use it, how it works, how it is tested, and what it can't do yet**. Results and dated records come after that. A change to what a tool should do starts on its page. Which tools work is in [TOOLS.md](TOOLS.md), with an example of each.

| Tool | What it is for | Page | Code |
|---|---|---|---|
| **H-formalizer** | Puts proofs into H-form, and names their steps | [h-formalizer](docs/h-formalizer.md) | `Paclib/Tactic/HForm.lean`, `StepNames.lean`, `scripts/hform/` |
| **H-form skill** | Tells Claude how to do the proofs that the H-formalizer can't finish | [skills/h-form](docs/skills/h-form/SKILL.md) | — |
| **Antiunifier** | Finds statements that are the same | [antiunifier](docs/antiunifier.md) | `Paclib/Tactic/AU/`, `scripts/au/` |
| **Join** | Looks for one general lemma for statements that differ in a constant or a type | [join](docs/join.md) | `Paclib/Tactic/Gen/Join.lean`, `scripts/gen/join.py` |
| **Repeats inside one proof** | Finds facts that one proof proves twice, and halves that mirror each other | [repeats](docs/repeats.md) | `Paclib/Tactic/Gen/Repeats.lean`, `RepeatsBatch.lean`, `scripts/gen/repeats.py` |
| **Repeats into lemmas** | Writes the lemma and the calls for what the last three find, in any project | [factor](docs/factor.md) | `Paclib/Tactic/Factor.lean`, `scripts/au/factor.py` |
| **Generalizer** | Turns constants into variables, in a lemma or a definition | [generalize](docs/generalize.md) | `Paclib/Tactic/Gen.lean`, `Gen/`, `scripts/gen/` |
| **Search for weaker assumptions** | Finds type classes that are stronger than a proof needs | [weaker-classes](docs/weaker-classes.md) | `Paclib/Tactic/Gen/Classes.lean`, `scripts/gen/classes.py` |
| **Theorems for systems of rings** | States a theorem about several rings for a system of any number | [ring-systems](docs/ring-systems.md) | `Paclib/Tactic/Gen/System.lean`, `scripts/gen/systems.py` |
| **Search for shared parts of definitions** | Finds definitions that match exactly in a part | [D1](docs/D1.md) | `scripts/d1/` |
| **Bundle search** | Lists the sets of hypotheses that come up most | [bundles](docs/bundles.md) | `Paclib/Tactic/Bundles.lean`, `scripts/bundles/` |
| **Families** | Reads a bundle about two, three or four objects as a family of any size | [families](docs/families.md) | `Paclib/Tactic/Families.lean` |
| **Patterns census** | Lists the shapes that come up most in proofs | [patterns](docs/patterns.md) | `Paclib/Tactic/Patterns.lean`, `scripts/patterns/` |
| **Naming tool** | Suggests Mathlib-style names for a statement | [naming](docs/naming.md) | `Paclib/Tactic/Naming.lean`, `Naming/` |
| **exact? check** | Asks whether Mathlib already proves a lemma | [exact-rule](docs/exact-rule.md) | `scripts/exact/` |
| **Review check** | Checks what a pull request adds, and lists what a person should look at | [review-check](docs/review-check.md) | `Paclib/Tactic/Review.lean`, `scripts/review/` |
| **Graph** | Draws which result uses which, in layers | [graph](docs/graph.md) | `Paclib/Tactic/Graph.lean`, `scripts/graph/` |
| **Translator into English** | Puts statements and proofs in English | [english](docs/english.md) | `Paclib/Tactic/English/`, `scripts/english/` |

Two parts belong to the experiments and have no page of their own: the extractor, which reads proof terms from Lean files and prints them back (`Paclib/Tactic/Extract.lean`, [M0](docs/M0.md)), and the scores of the experiments on H-form and the antiunifier (`scripts/e1/score.py`, `scripts/au/bar.py`).

What is not built yet is in §8 and §11.

### 5.3 Where things live

The repository copies Mathlib's layout (project owner, 2026-12-25 and 2026-12-27). A lemma is at the path of the Mathlib file it belongs next to (§9.1), so anyone who knows where something is in Mathlib knows where it is in paclib. Folders are not merged or renamed, even when two of them cover one subject: `Algebra/Group` and `GroupTheory` are separate because they are in Mathlib. The tools are in a folder next to the mathematics, and each is treated the way Mathlib treats a tactic.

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

### 6.4 The strict level

There is also a **strict level**, the earlier definition, in which one tactic call closes each step. It is still scored, but it is not the target. Its rules, with the many decisions on particular tactics, are in v0.7 §8 (E1).

### 6.5 Running it on files

`python3 scripts/hform/run.py PATH...` puts the proofs of files or folders into H-form, and with `--check` it only lists those that are not. It finishes 80 to 90% of proofs, and the skill covers the rest. Its page, [docs/h-formalizer.md](docs/h-formalizer.md), has the options, the results and the limits.

---

## 7. When two statements are the same

Theorems and steps are compared as closed statements (§3). Two of them are **the same** if they are equal up to relabeling variables. The antiunifier, the review check and the step that turns repeats into lemmas all use this definition.

- The order of the **variables** counts, and the order of the **hypotheses** does not (settled with the project owner, 2026-12-25). Hypotheses are sorted before statements are compared.
- A hypothesis that is stated twice counts once.
- Whether a variable is explicit, `(x : α)`, or implicit, `{x : α}`, does not count (since 2026-12-28; before that, equal statements in different files did not match for it).
- The order of the **type classes** does not count, so `[Fintype ι] [Fintype κ]` and `[Fintype κ] [Fintype ι]` are the same (since 2026-12-28).
- Which way Lean found an instance does not count (since 2026-12-28). The order of `ℕ` comes from its lattice or from its linear order, and both are the instance that Lean finds for `ℕ`. An instance that Lean does not find by itself still counts, and so does one that is only turned on in some files. With two topologies on a type, it matters which one is meant.

**There is no generalization here.** Statements that differ in a constant are not the same, and neither are twin lemmas about, say, left and right. One general lemma for such statements is the work of [join](docs/join.md), and inside one proof that of [`#repeats`](docs/repeats.md), for which the order of the variables does not count.

What the antiunifier does with statements that are the same is on [its page](docs/antiunifier.md).

---

## 8. The plan

What has been done so far, with the result of each milestone and what was settled on the way, is in [docs/history.md](docs/history.md).

**First the tools, then mathematics** (project owner, 2027-01-01). This replaces the rounds of four turns in which the work went before. There is one pull request at a time.

1. The four finished pieces come in by pull request: the graph, join, the translator into English and `#repeats`. Done.
2. The antiunifier turns the repeats that it finds into lemmas by itself, in any project. Done ([factor](docs/factor.md)).
3. Each tool has its own spec page, and this document has only the shared parts. That is this version.
4. Opus 5.5 adds mathematics to paclib and cleans its proofs, to keep the usage low. It does one small batch first, for the owner to look over before it does the rest. Claude decides the order in which mathematics is added.

**Two more tools are planned**, and not started:

- **A constructions tool** that writes the structures which the [bundle search](docs/bundles.md) finds, with the links (§9.2). Choosing the fields was a mathematical decision each time so far, so the tool should propose and a person choose.
- **A skill for English proofs**, for what the translator can't do by rule: leaving out the obvious, and saying the main idea first ([english](docs/english.md) §5).

What the tools that exist are still missing is on their pages.

**Publishing** (§9) comes after the tools. A browser interface and a statement inventor are for later (§11).

---

## 9. The library

### 9.1 What goes in

The starting point is every shared lemma the tools find, with no selection by quality (§2).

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

**What Mathlib already proves: the exact? rule** (settled with the project owner, 2026-12-25 and 2026-12-27)

- A lemma does not go into paclib if `exact?` proves it from Mathlib alone. The proof `exact?` finds applies one theorem that Mathlib or Lean already has, so the lemma is an instance of a pattern that is already there.
- A lemma that is a case of one Mathlib theorem does not go in either, even if `exact?` misses it. To see this, put the statement in general form first: constants become variables, equations are substituted, and hypotheses that are not needed go. For example, `K ≤ K ^ 8` is a case of `Nat.le_self_pow`.
- A lemma that needs more than one Mathlib theorem still passes, however short its proof is (§2).
- A statement that restates a Mathlib theorem on purpose, to show that a shared part gives it back (§9.2), is an `example`, not a theorem.
- Each lemma removed this way is recorded with the proof or the theorem. That record is the start of paclib's patterns.

How this is checked, and what it has removed so far, is in [docs/exact-rule.md](docs/exact-rule.md).

**Names** (2026-12-27; the owner left the choice to Claude, and either may change a name later)

- **A lemma has the name that the naming tool gives it, unless there is a clear reason against it.** That name is the first suggestion that is not taken and has at most 40 characters after the namespace. In Mathlib, 96% of names are that short. The namespace is still chosen by hand.
- **The reasons are:** the name is too long, it reads as a different or a false statement, it says too little (`pos`, `exists_and`), or it goes against Mathlib's own habit. [naming](docs/naming.md) has the list, with examples.
- **Definitions are named by hand.** The tool only reads statements.
- **Steps** follow §6.3.
- Each pull request lists the lemmas that do not have the tool's name, with the reason for each, and the new definitions. The [review check](docs/review-check.md) finds them.
- Until paclib is published, a lemma that is renamed does not keep its old name. Every use changes with it.

**To settle before publishing**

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

`Preserves` turns `≤` and `<` into variables, which is generalization (§9.4): `generalize_decl Preserves := Monotone, StrictMono, Antitone` writes it, with the links. Parts that already match up to renaming have a [search of their own](docs/D1.md). The two that came of it so far are in `Paclib/Algebra/Order/Floor/Div.lean` and `Paclib/Probability/Martingale/Basic.lean`.

**Structures and classes.** Fields that several structures or classes share become a smaller paclib structure, with a proof that each original gives one. The originals are not changed. The same idea applies to the constructors of inductive types, but how it would work there is not worked out yet.

**Bundles.** When several steps, lemmas or theorems share a set of variables and hypotheses, that set becomes a `structure`, and the statements take it as one argument.

**Families.** A bundle often spells out one idea for two, three or four objects. The variables that play the same role then become a family with any index type, and the hypotheses become laws about the indices. Whether the family is the right generalization is for a person to say, above all when the bundle has only two members.

The project owner wants to keep both (2026-12-28). So far tools only find them ([bundles](docs/bundles.md), [families](docs/families.md)), and a person writes the structure. Theorems about several rings are stated for a `RingSystem` ([ring systems](docs/ring-systems.md)).

**Rules**

- **Classes or structures.** Follow Mathlib's rule: a `class` is for an interface that many types can satisfy, and a `structure` or `inductive` is for concrete data. A concrete inductive type is never turned into a class.
- **Inductive types** with several constructors are not restructured. The code around them can be shared instead, for example through a common recursion principle.
- **No new diamonds.** When paclib's own structures would provide the same field twice, the field goes into one common ancestor, and Lean checks that both paths to it agree.

### 9.3 Safety for code that depends on a rewritten file

- Lemmas and constructions are added next to the originals. Theorems may be re-proved from them right away.
- Definitions stay as written, and are never replaced. A new construction comes with a lemma that links it to each original.
- A change is accepted only if everything that depends on the file still builds.

### 9.4 General forms

There are two kinds (project owner, 2026-12-26):

- **Definitions.** Constants become variables, and the old definition is the new one at those constants.
- **Lemmas.** Start from an existing proof. Constants become variables, and the properties of the constants that the proof uses become new hypotheses. This avoids false statements, because the proof shows which constants can change.

The rules of §9.2 apply: the general form is added next to the original, the original keeps its statement, and a link gives it back. What follows holds for general forms that a tool writes and for those written by hand.

**What is kept** (project owner, 2026-12-26). Being correct is not enough. A general form is kept only if it follows these rules:

- **A general definition covers two or more definitions**, and at least one useful lemma can be proved once for it and then applies to all of them. `Preserves` covers `Monotone`, `StrictMono` and `Antitone`, and `Preserves.comp` holds for all three. `Function.Injective` and `Function.Surjective` have a common form too, but no lemma was found that is about both, so it is not kept.
- **A general lemma has no new hypothesis that is nearly the theorem itself**, and none that is only a step copied from the proof.
- **A general lemma may cover a single original** if it needs no new hypotheses, such as a fact about `ℝ` that holds in any ordered ring.

The [generalizer](docs/generalize.md) and [join](docs/join.md) refuse a result that breaks a rule. They judge "nearly the theorem", "a step" and "useful" with simple tests, so a person still reads what goes into the library.

### 9.5 Versions

paclib uses semantic versioning. Removing or changing a published declaration is a major version, and adding one is a minor version. Each release pins a Lean version and a Mathlib commit, so people who build on paclib don't see definitions shift.

### 9.6 How mathematics comes in

The process has two steps (project owner, 2026-12-27):

1. **New mathematics.** Lemmas from the repositories in [docs/corpora.md](docs/corpora.md) are put into H-form and come in by pull request. The most basic definitions and lemmas of all of them come first.
2. **Improvements.** The abstraction and generalization tools work on paclib itself, and what they find comes in by pull request too.

There is one pull request at a time (project owner, 2026-12-28). When this happens is in §8.

**Before a pull request, each lemma is sorted** (proposed as a fixed step). This is what the batches so far have done ([crypto-notes](docs/crypto-notes.md), [A5-library](docs/A5-library.md)):

1. Put the statement in general form (§9.1).
2. If it is a case of one Mathlib theorem, leave it out and record the theorem (§9.1).
3. If paclib already covers it, leave it out.
4. Name it, place it (§9.1), and credit its source in the docstring.
5. Put its proof into H-form (§6).

**The review check.** `python3 scripts/review/run.py` compares the library with the version that the branch started from, and looks at every theorem that is new or whose statement changed. It works for both steps. Run it before opening the pull request, and put its report at the top of the description. CI runs it again. What it stops and what it lists is in [docs/review-check.md](docs/review-check.md).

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
- **Repeats into lemmas:** of the repeats found, the share that is factored out, with a reason for each one that isn't. Also the number of new lemmas and of places that use them. This was proposed for the antiunifier, and A3 was reported this way **(open)**. Since the step that writes lemmas exists, the share of new lemmas that are worth having is measured too, by reading a sample ([factor](docs/factor.md) §6).
- **The other tools** are measured as their pages say.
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

- **Finding what to generalize in a lemma.** For lemmas, the tools still generalize what they are told to. [generalize](docs/generalize.md) has an idea for finding candidates.
- **A browser interface** that brings the Lean, the graph and the English together, once the tools are done (project owner, 2026-12-29).
- **A statement inventor.** A separate tool that proposes statements no file contains. This is where DreamCoder's wake and dreaming phases could come back.
- **Repeated sub-graphs.** Look for groups of steps, with their dependencies, that appear more than once, and factor out the whole group (project owner, 2026-12-16).
- **Bennett's abstracted logical depth (BALD).** The owner's measure of how much work a theorem's proof does. Each lemma's depth is computed once and reused, which avoids the exponential blow-up of unfolding everything. It can describe the library, but it should not be used to throw out shallow lemmas (§2). Details are in v0.7 §5.10.
- **Sharing across projects.** A web that links big theorems should eventually reach across files and projects. A1 looked across files and found nothing worth sharing, in files that are mostly one problem or chapter each. A4 matched across 13 chapter files of one book and found 22 groups that span files ([antiunifier](docs/antiunifier.md)). Across projects, A5 found that two proofs of one theorem share almost no statements, because each has its own definitions ([docs/A5.md](docs/A5.md) §8). So definitions have to be linked first (§9.4).
- **A linter.** An opt-in report that points at repeated proof text. It would be right about 2 times in 5 at best ([docs/C1.md](docs/C1.md) §9).

### What remains of DreamCoder

DreamCoder learns by alternating three phases: solve problems (wake), compress the solutions into a library (abstraction), and practice on made-up problems (dreaming). paclib keeps the idea that a library grows out of what its proofs share. It no longer scores a library by the size it saves, and it does not run the loop.

---

## 12. Practicalities

- **Languages.** The tools are Lean 4 metaprograms, with Python scripts to run them and keep score. Stitch (Rust) is used only by the old compression pipeline.
- **Versions.** Lean v4.36.0 and Mathlib v4.36.0. Bump both together.
- **Licence.** Apache 2.0, matching Mathlib.
- **Compute.** CPU only. Nothing planned needs a GPU. Runs have used cloud sessions and the owner's machines ([docs/compute.md](docs/compute.md)).
- **CI** builds the tools, the library and the case studies on every pull request, checks H-form (§6.5), runs the examples of each tool, and runs the review check (§9.6). The committed results of M1b to C1 are checked only when a file that they depend on changes. The H-form and antiunifier results on other people's files are checked by their scripts, not by CI.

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
3. **How do we judge the antiunifier?** §10.2 proposes the share of groups that are factored out. The blind "would you keep this lemma?" review was left out for it, because it judges each lemma's quality. The step that turns repeats into lemmas has been judged both ways ([factor](docs/factor.md)).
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
