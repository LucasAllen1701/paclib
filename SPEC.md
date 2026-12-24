# paclib: Specification (DRAFT v0.7)

> **Patterns - Abstractions - Constructions**
>
> Status: draft for review by Lucas. Nothing here is final. Open questions are collected in §10.

---

## 1. Summary

paclib is a tool and a Lean 4 library. The tool reads a Lean 4 project and rewrites it so that recurring structure is factored out. The library is what gets factored out: a curated collection of reusable proof **patterns**, lemma-level **abstractions**, and type-level **constructions**.

The tool works at three levels of a Lean project:

| Level | Unit | What is factored out | Output |
|---|---|---|---|
| Proof | one proof term | repeated sub-proofs, common proof skeletons | `have` steps, new lemmas, new patterns |
| File | definitions, theorems, structures, classes, inductives | common theorem shapes, common type structure | generalized theorems, new definitions and constructions that the old ones are built on |
| Folder | a set of files | shared abstractions across files | a new shared file, or merged files when that is shorter |

The method is taken from **DreamCoder** (Ellis et al., 2021, arXiv:2006.08381), and we keep its whole loop: **wake** (search for solutions), **abstraction sleep** (compress solutions into a library), and **dream sleep** (train a recognition model on replays and fantasies). Compression alone can only rewrite proofs that already exist. Keeping wake and dreaming lets the system find *new, shorter* proofs using the abstractions it has learned, and so discover patterns, abstractions and constructions that no existing proof states directly.

---

## Philosophy

*(Project owner, 2026-12-24. Parts of this spec were written before this section and may not match it yet.)*

**The theorems of paclib are like fascia.** Fascia is the web of connective tissue that links muscles together. In the same way, paclib is meant to be a library of lots of little connective facts: a web of theorems that link bigger, more interesting, human-level theorems together.

What follows from this:

- **A small lemma is not a poor lemma.** A lemma does not have to be deep, or interesting on its own, and a one-line proof is not a reason to leave it out. It earns its place by being a link that proofs share. Not worrying about whether each lemma is impressive is part of the philosophy.
- **paclib does not compete with other libraries**, such as Mathlib or Tau Ceti. They hold the muscles, and paclib is the tissue between them.
- **The analogy only goes so far.** Theorems that are interesting to humans are not ruled out, and are welcome in paclib when they turn up.

---

## 2. Vocabulary

These three terms are the slogan, and the rest of the spec uses them precisely.

- **Pattern.** The logical or constructor skeleton of a proof step: *how* a goal is broken up, independent of *which facts* fill it in. Examples: `And.intro _ _`, `fun h => _` (implication / ∀ introduction), `Or.elim _ (fun h => _) (fun h => _)`, `⟨_, _⟩` for `∃`, `Nat.rec _ (fun n ih => _)`, `Eq.trans _ _`, `le_antisymm _ _`, a `calc` chain. A pattern has typed holes.
  *DreamCoder analogue:* the primitives of the DSL, i.e. the grammar the generative model is built on. Learned patterns are higher-order library entries whose arguments are proofs.

- **Abstraction.** A fact that can be plugged into a hole: an existing lemma, a hypothesis, an earlier `have`, or a *new lemma* extracted by paclib.
  *DreamCoder analogue:* the learned library. Every abstraction learned by compression is a closed, typed lambda term, which in Lean is exactly a theorem whose statement is its inferred type.

- **Construction.** A new definition, `structure`, `class`, or `inductive` that existing declarations can be rebuilt on (for example a common parent structure, or a class that several theorems are really about).
  *DreamCoder analogue:* none directly; this is the file-level extension. Constructions are to types what abstractions are to proofs.

Note that the boundary between pattern and abstraction moves as the library grows. A frequently used combination such as `fun x => ⟨f x, g x⟩` is learned once and then used like a single pattern. The library therefore has two kinds of learned entries, **learned patterns** (higher-order, with proof-valued arguments) and **learned abstractions** (first-order lemmas), and both are produced by the same compression step.

---

### 2.1 Two views of abstraction

paclib keeps two complementary views of what gets abstracted at each level. Both are served by the same engine (MDL-scored compression plus Lean typechecking); they differ only in what the engine compresses.

**View A: abstraction over terms (proofs), bottom-up.** Repeated subterms are promoted one level at a time:

| Repeated subterm found in… | …is promoted to | Scope |
|---|---|---|
| one proof | a `have` | proof |
| the `have`s of several proofs in a file | a lemma | file |
| the lemmas/theorems of several files | a lemma in a new shared file | folder |

Promoting a `have` to a lemma means **lambda-lifting** it: the local hypotheses and variables it depends on become explicit arguments of the new lemma, and its statement becomes a ∀ over them. Promoting a lemma to a new file is then a move plus an import change. This view is the natural reading of DreamCoder's compression step applied at growing scopes.

**View B: abstraction over types (statements and constructions).** Instead of proof bodies, compare the *types*: theorem statements are anti-unified into general theorems, and the shapes of `structure`/`class`/`inductive` declarations are compared to extract new constructions (§5.7). Files and folders are then reorganized around the shared abstractions (§5.8).

View A is the main driver of the proof milestones (M1 to M3). View B is the main driver of the file and folder milestones (M4, M5). Where both apply, the MDL score decides.

## 3. Goals and non-goals

### Goals

1. **G1. Proof shape (target).** The shape that abstraction aims for, not a rule the normal form enforces (see §5.3):

   ```lean
   theorem foo (args) : Goal := by
     have h₁ : T₁ := P₁ a₁₁ a₁₂ …     -- pattern applied to abstractions
     have h₂ : T₂ := P₂ a₂₁ h₁ …
     …
     show Goal from Pₙ hᵢ hⱼ …
   ```

   where each `have` is proved by a single (possibly learned) pattern applied to abstractions (lemmas, hypotheses, earlier `have`s). The normal form (§5.3) only guarantees that sub-proofs used more than once become a single `have`; the one-pattern-per-step shape is expected to emerge as abstractions are learned, because each nested sub-proof gets replaced by a lemma application.
2. **G2. Shorter proofs.** Minimize the total description length of the project: the size of the library plus the size of every proof written against it (MDL, §5.1).
3. **G3. Discovery.** Use wake search and dreaming to find proofs that are shorter than any refactoring of the original proof, and so discover patterns and abstractions not visible in the corpus.
4. **G4. Correctness by construction.** Every output is checked by the Lean kernel. Nothing unchecked is ever written back.
5. **G5. Readable output.** Readability matters, but in v1 it is judged from real output, not enforced by filters. The working hypothesis is that good abstraction improves readability by itself. Learned entries get sensible names.
6. **G6. Lift to files and folders.** Generalize theorem statements, extract constructions, and reorganize files, using the same MDL objective.
7. **G7. Publish paclib.** Ship the most broadly useful patterns, abstractions and constructions as a Lean 4 library.

### Non-goals

- **Not a competitor to existing libraries** such as Mathlib. paclib's purpose is to find and record the common patterns, abstractions and constructions *across* existing libraries, and to use them to build theory.
- **Not a competitive theorem prover.** Wake search is a means to compression, not an attempt to beat LLM provers on miniF2F or similar benchmarks.
- **No upstream changes to Mathlib** as part of this project. We read Mathlib; we don't open PRs against it.
- **No source-formatting fidelity.** Rewritten files are re-printed; comments and layout inside rewritten proofs are not preserved in v1.
- **No changes to definitional content in the proof milestone.** Proof-level rewrites touch only proofs of `Prop`s. Because of proof irrelevance, any rewrite that typechecks is safe for downstream code. Rewriting definitions (file level) is a separate, more careful milestone.
- **No Lean 3 / Mathlib 3 support.**
- **No general tactic-script linting or style advice** beyond what falls out of compression.

---

## 4. Background: the DreamCoder loop, mapped to Lean

DreamCoder learns a library *L* and a recognition model *Q* by alternating three phases over a set of tasks.

| DreamCoder | paclib |
|---|---|
| **Task** (input/output examples) | A theorem statement (goal type) from the corpus. |
| **Program** | A proof term in normal form (§3, G1). |
| **Task check** (does program fit examples?) | Lean elaboration + kernel check of the proof against the statement. Exact, no likelihood needed. |
| **DSL / base primitives** | Base patterns (§2), plus the project's existing lemmas and the hypotheses in scope. |
| **Library *L*** | Base patterns + learned patterns + learned abstractions, each with a weight. Together they form a typed probabilistic grammar over proofs. |
| **Wake** | Type-directed search for proofs of each goal, most probable first under *Q(goal)*, checked by Lean. |
| **Abstraction sleep** | Compress the best proofs found so far into new library entries (Stitch-style, §5.4). |
| **Dream sleep** | Train *Q* on replays (corpus goals with their best proofs) and fantasies (proofs sampled from *L*, whose inferred types become synthetic goals). |

One important difference from DreamCoder: we **start with a solved corpus**. Every theorem already has a proof, so the first abstraction sleep can run before any wake phase, and wake's job is to beat the incumbent proof, not to find any proof at all. Dreaming is unusually cheap and sound here, because any well-typed sampled proof term *is* a valid theorem of its own inferred type.

**Two directions.** The loop both *compacts* and *builds* mathematical theory. Wake and replay compact it: shorter, flatter proofs against the current library. Abstraction sleep and fantasies build it: new abstractions, patterns and constructions. §5.10 makes this precise with a depth measure.

> **Future work (not in current milestones).** Dreaming could eventually do more than train the recognition model: fantasies whose inferred types are general, non-trivial and reusable could be proposed as *new theorems* in their own right, not only abstractions extracted from existing proofs. We'll revisit this once the basic loop works.

---

## 5. Design

### 5.1 Objective

For library *L* and corpus of theorems *T*:

```
cost(L, T) = Σ_{e ∈ L} size(e) + Σ_{t ∈ T} min_{p proves t} size_L(p)
```

where `size_L(p)` is the size of proof *p* written with library *L*, and `size(e)` is the size of a library entry (its statement and its proof). Probabilistically this is `−log P(L) − Σ log P(p_t | L)` as in DreamCoder; in practice we start with node counts and switch to grammar log-probabilities once the grammar is fit.

We report two size measures:
- **IR size:** node count in the paclib IR (§5.2). Used for search and compression.
- **Source size:** characters / tokens of the pretty-printed Lean output. This is what a human sees, and it is the headline metric.

Readability (G5): **no hard restrictions in v1.** We log arity, statement size and use count for every learned entry, review real output, and only add filters if the output shows they're needed. The one exception is trivial: an abstraction whose only effect is to rename a single existing lemma is dropped, since it never lowers MDL.

### 5.2 Representation: the paclib IR

Fully elaborated `Expr`s are too large to compress usefully (implicit arguments, instances, universe levels, `OfNat` literals, auxiliary `match` and recursor terms). paclib works on a stripped IR:

- Constants by name, de Bruijn-indexed binders, applications, lambdas, `let`/`have`.
- Implicit and instance-implicit arguments **erased**; universe levels erased.
- Tactic leaves for proof fragments produced by automation (`simp`, `grind`, `omega`, `decide`, `norm_num`, `ring`, `linarith`, `aesop`). These are recorded as `tac⟨simp [l₁, l₂]⟩` atoms, not expanded into their (huge) generated terms. They are opaque to *term* compression but not to compression in general; see §5.2.1.
- Each node carries its elaborated type, for type-directed search and for typing abstractions.

**Output style (decided):** term mode, with `by` only for tactic leaves. Prefer proof terms wherever realistic. `simp` and `grind` are allowed case by case; the ideal, if feasible, is to allow `grind` as the only tactic.

**Round trip:** IR → Lean syntax (term mode, with `by tac` for opaque leaves) → elaborate → kernel check. An IR term is only trusted after a successful round trip. The round-trip rate is itself a tracked metric (§6).

**Tactic proofs:** most Mathlib proofs are tactic scripts. v1 extracts the final proof term, and uses the elaboration `InfoTree` to find which subterms came from which tactic, so that decision-procedure calls become opaque leaves and structural tactics (`intro`, `constructor`, `cases`, `induction`, `refine`, `exact`, `rw`) become patterns. `rw` is treated as the pattern `Eq.mpr (congrArg …) _` at IR level but printed back as `rw`.

### 5.2.1 Abstraction over `simp` and `grind`

Automation is handled in stages:

1. **Trace level (in scope, from M1).** Record the lemma set each call actually used (from `simp?` / `simp only` and the `grind` trace) and treat it as a pattern argument: `tac⟨simp, {l₁, …, lₙ}⟩`. Compression then learns recurring *lemma bundles*, which can be emitted as simp sets or as named lemma lists, and shortens `simp only [...]` calls across the corpus.
2. **Attribute learning (M1b onward).** A learned abstraction may be tagged `@[simp]` and/or `@[grind]`, but only after an empirical check: with the tag added, other proofs must get shorter (e.g. `simp only` lists shrink, or a `simp` call replaces a manual step), with no loops, no measurable slowdown, and no `simpNF` linter failures. For `@[grind]`, the E-matching patterns Lean selects must be sensible (not too general, no matching-loop blowup). This is library learning over tactic configuration, not only over terms, and the MDL score counts the shortened calls.
3. **Raw generated terms (later experiment).** Compressing the proof terms that `simp`/`grind` actually produce is possible in principle, but they are dominated by `Eq.mpr`, `congrArg` and cast noise. We try it only after M3, with a normalization pass first.

### 5.3 Proof normal form and the `have`/`show` rewrite

Given an IR proof, normal form is computed by:

1. **Hoist** every subterm whose type is a `Prop` and that does not depend on locally bound variables of a smaller scope than its use site.
2. **Share** syntactically equal (up to α-equivalence) hoisted subterms; this is CSE, and the MDL score decides whether a shared subterm becomes a `have` (it does when `uses × size > size + cost(have)`).
3. **Order** `have`s topologically; the final step becomes `show Goal from …`.

**Default: CSE only.** A `have` is introduced only for a sub-proof used more than once, when `uses × size > size + cost(have)`. Output stays close to the original and as small as possible, which keeps the size-based compression search in M1b unbiased.

**Optional: `--flatten`.** Every nested proof argument that isn't a hypothesis, lemma instance, projection or tactic leaf becomes its own `have`, giving the full G1 shape directly. This is a presentation choice only; it doesn't change the terms abstraction runs on. M1a reports round-trip rate and total source size for both modes.

This step alone, with no learned library, is Milestone 1a and is a useful tool on its own.

### 5.4 Abstraction sleep (compression)

- **Engine:** Stitch (Bowers et al., POPL 2023, "Top-Down Synthesis for Library Learning"), which does DreamCoder's refactoring job orders of magnitude faster. babble (Cao et al., POPL 2023; e-graphs + anti-unification) is the fallback if we need compression modulo equations, e.g. treating `a + b` and `b + a` as the same.
- **Input:** the current best IR proof of every theorem.
- **Output candidates:** λ-abstractions `λ x₁ … xₙ. body`. Each candidate is
  - **typed** by elaborating it in Lean with its argument types generalized by anti-unification over its use sites;
  - classified as a **learned pattern** if some argument is itself a proof of a non-closed proposition (a hole), else a **learned abstraction** (a plain lemma);
  - **kept** only if it typechecks, passes the (currently minimal) checks in §5.1, and every rewritten use site round-trips.
- **Emission:** learned abstractions become `theorem`s; learned patterns become `theorem`s with `Prop`-valued and proof-valued arguments, and optionally a companion tactic macro so they can be used in tactic mode.
- **Naming:** v1 uses a name built from the head constants of the statement (e.g. `and_of_le_of_lt_aux`). Optional: LLM-suggested names and docstrings, as in LILO's AutoDoc (Grand et al., 2023).

### 5.5 Wake (search)

- **Goal:** for each theorem, find a normal-form proof under the current library that is shorter than the incumbent.
- **Search space:** sequences of `have hᵢ : Tᵢ := pattern(abstractions…)` ending in `show Goal from …`.
- **Where `have` types come from.** Inventing intermediate claims is the hard part of proof search. v1 restricts `Tᵢ` to types produced by the search itself: the holes a pattern leaves when applied to the goal (backward), and the types of patterns applied to facts in scope (forward). Free-form conjecture of intermediate claims is out of scope for v1 (see risk R4).
- **Algorithm:** best-first enumeration in order of decreasing probability under *Q(goal)*, as in DreamCoder, with Lean `MetaM` unification to fill holes and prune ill-typed branches early. Opaque decision-procedure leaves are allowed as a fallback at a fixed (high) cost, so `by simp` remains reachable.
- **Budget:** a fixed timeout per theorem (start at 10 s), parallel across theorems.
- **Acceptance:** a found proof replaces the incumbent only if it is kernel-checked and strictly smaller in IR size.

### 5.6 Dream sleep (recognition model)

- **Principle:** use the best tool for each job; there is no obligation to match DreamCoder's own stack. The design below is a starting point.
- **Model *Q*:** maps a goal (plus local context) to a distribution over library entries. One option is DreamCoder's design: a "bigram" grammar (probability of each entry given its parent and argument position), conditioned on goal features.
- **Goal encoder:** v1 uses hand-built features (head symbols, constants occurring in the goal, type class instances present). v2 replaces them with a small learned encoder over the goal's IR tree. Embeddings from an existing premise-selection model are an option, not a dependency.
- **Training data:**
  - *Replays:* (goal, best proof) pairs from the corpus.
  - *Fantasies:* sample a proof term from the library grammar, elaborate it, and use its inferred type as the goal. Discard terms that fail to elaborate or whose type is trivial.
- **Use:** *Q* orders wake search (§5.5), which is where it saves time; it never affects correctness.

### 5.7 File level: generalized theorems and constructions

- **Theorem statements:** anti-unify statements across a file to find families (e.g. the same statement for `Nat`, `Int`, `ℚ`). A family becomes one general theorem, possibly over a new class assumption, and the instances become one-line corollaries or are deleted in favour of the general one.
- **Constructions: structures and classes.** Fields that recur across several structures (or operations plus laws that recur across several classes) are factored into a common parent, and the originals are linked to it with `extends`. Repeated field blocks *inside* one structure can become a sub-structure.
- **Constructions: inductives.** We do **not** restructure multi-constructor inductive types: Lean has no inheritance for them, and embedding constructors such as `| base : Base → T` change the type in unnatural ways. Instead we abstract the code *around* inductives: functions and theorems that follow the same recursion scheme over different inductives become one shared eliminator or recursion combinator, and inductives that differ only in a type (`ListNat`, `ListInt`) become one inductive parameterized by that type, when the MDL score favours it.
- **Design decision: classes vs inductives (Mathlib's rule).** Classes are for *interfaces*: bundles of operations plus laws that many types can satisfy. Inductives and structures are for *concrete data*. paclib extracts a `class` only when it finds a shared interface, and an `inductive`/`structure` only when it finds shared concrete data. It never turns a concrete inductive into a class.
- **Diamonds.** Abstraction cannot repair an existing diamond whose two paths are not definitionally equal; that is a data-design problem. It must not *create* one: when two parents would both provide the same field, the shared field is factored into a single common ancestor, and every candidate hierarchy is checked with a defeq test (`with_reducible_and_instances rfl`) between the two paths to each shared field. Candidates that fail are rejected.

### 5.7.1 Downstream safety and versioning

Unlike proofs, definitions are not irrelevant: changing how a definition unfolds can break `rfl`, `simp` and instance search in code that imports it. paclib therefore never removes or redefines anything in place.

1. **File level is additive.** New abstractions and constructions are added next to the originals.
   - *Theorems* may be re-proved from the new abstractions right away (proof irrelevance makes this safe).
   - *Definitions and constructions* stay exactly as written. paclib adds the abstraction plus a bridging lemma (e.g. `orig_eq : orig = abstr args`) or an equivalence, so new code can use either form.
2. **Replacement happens only at folder level**, where the whole dependency cone is visible. An original is redefined as a thin wrapper over its abstraction, marked `@[deprecated abstr (since := "<date>")]` as Mathlib does, and deleted only after a deprecation window.
3. **Hard filter:** every refactor is accepted only if every downstream file still builds, with no change in which instances are found.
4. **Versioning for paclib itself:** semantic versioning with tight version control. Removing or redefining a published declaration is a major version bump; adding one is a minor bump. Releases pin a Lean toolchain and Mathlib commit, so anyone building on paclib sees no shifting definitions within a major version.

### 5.8 Folder level

- Build a bipartite graph between files and the abstractions/constructions they use.
- Cluster files by shared abstractions. For each cluster, compare two options by MDL: (a) a new shared file holding the common abstractions, imported by the members; (b) merging the member files. Pick the cheaper one, subject to not creating import cycles.

### 5.9 Implementation stack

| Component | Language / tool | Notes |
|---|---|---|
| Extraction, IR, round trip, kernel check | Lean 4 metaprogramming (`lake exe paclib …`) | Runs as a Lake package against a pinned Mathlib. |
| Compression | Stitch (Rust) | Called via its CLI/JSON interface on IR programs. |
| Wake search | Lean 4 (`MetaM`) | Needs unification, so it lives in Lean. |
| Recognition model | Python (PyTorch) | Communicates with Lean over JSON. |
| Orchestration, metrics | Python | Runs the loop, stores all artifacts per iteration. |

Exact versions get pinned in M0: the **latest stable Lean release** and the **matching Mathlib commit**, plus a Stitch release.

**Licence:** Apache 2.0, matching Mathlib.

**Compute (CPU-first; both machines have Claude Code set up):**

| Machine | Specs | Role |
|---|---|---|
| Desktop (2011) | Intel i7-3xxx, 32 GB DDR3, 2 TB storage, Nvidia GTX 670 (2 GB, Kepler) | Main box: Mathlib (via `lake exe cache get`, not a full build), extraction and re-elaboration, kernel checks, artifact storage. |
| Laptop (2019, HP) | 8 GB RAM, Nvidia MX130 (about 2–4 GB, Maxwell), about 1.55× faster than the desktop | Development, Stitch runs, toy corpus, recognition-model training. 8 GB is too little to elaborate Mathlib files comfortably. |

**GPUs:** current PyTorch/CUDA builds very likely no longer support Kepler (GTX 670), and Maxwell (MX130) support is marginal and being phased out. The plan is therefore CPU-first; M0 checks whether the MX130 works with a current PyTorch, and if so it is an optional accelerator for the recognition model.

Consequences for the design: corpora stay slice-sized (a few Mathlib directories, not all of Mathlib); the recognition model stays small and CPU-trainable, as DreamCoder's was; wake budgets are tuned to these machines. Cloud compute remains an option later if a milestone needs it.

### 5.10 Bennett's abstracted logical depth

*Bennett's abstracted logical depth* (BALD) is technically a different measure from Bennett's logical depth, but closely related: it measures depth relative to a library of abstractions instead of from scratch. **Its whole point is to avoid the exponential blowup** of fully unfolding every lemma a proof depends on: each lemma's depth is computed once and reused, so the measure stays tractable on a corpus the size of Mathlib. Lucas's proposal: a theorem is *deep* if its proof does a lot of computation when fully normalized, i.e. how much β-reduction (more precisely, cut elimination) is needed to normalize its proof term with every lemma it uses unfolded. This is a computable proxy for Bennett's logical depth: a short description (the proof with lemmas) that takes a long time to "run" (the cut-free proof).

- **Definition (proxy).** `depth(t) = local(t) ⊕ combine({depth(l) | l used in t})`, where `local(t)` counts reduction steps in *t*'s own proof term with used lemmas treated as opaque constants, and `combine` aggregates the depth of the lemmas it uses (sum weighted by number of uses, or max; to be decided by experiment).
- **No exponential blowup.** Depth is memoized per declaration and computed in dependency order, treating lemmas as opaque, as Lean's kernel already does. Each declaration is normalized once. Abstraction is exactly what makes this possible.
- **Caveats.** It is an approximation, not the exact depth: substituting a lemma's body can create new redexes the compositional sum misses, and axioms (`propext`, `Quot.sound`, `Classical.choice`) and well-founded recursion block reduction entirely, so they count as opaque leaves.
- **Relation to MDL.** It is the mirror image of MDL: MDL rewards short descriptions, and depth rewards descriptions that are short but do a lot of work. A good abstraction is short to state and deep to prove.
- **Compacting vs building theory.** The phases of the loop pull in two directions, and paclib wants both. **Wake and replay compact the theory**: they find proofs that use the library more directly, so the local depth of each proof goes down and the theory is "flattened". **Abstraction and fantasy build the theory**: they add new lemmas, patterns and (later) theorems that carry depth on behalf of the proofs that use them. BALD lets us measure both directions.
- **Uses in paclib.** (a) A tie-breaker and ranking signal for abstraction candidates in sleep, preferring deep ones over shallow abbreviations; (b) later, a score for theorems proposed by dreaming (§4, future work); (c) a reported metric in evaluation.

### 5.11 Output artifacts

For each run: the rewritten source files, the learned library as a Lean file (`Paclib/Learned/*.lean`), a JSON report with all metrics (§6), and a diff per theorem showing before/after.

---

## 6. Evaluation

### Corpora
1. **Toy corpus:** a hand-written set of ~100 basic `Nat`/`List`/logic lemmas with deliberately repetitive proofs. Used for development and sanity checks.
2. **Candidate source corpora** (licensing and format to be checked for each): Mathlib; Tau Ceti; and the Lean code recently released by frontier AI labs. The first real runs use a Mathlib slice.
3. **Mathlib slice:** a few self-contained directories, for example `Mathlib/Logic/Basic`, `Mathlib/Order/Lattice`, `Mathlib/Algebra/Group/Basic`. Split by **file** into train and held-out sets.

### Metrics
| Metric | What it shows |
|---|---|
| **Round-trip rate** | Fraction of proofs that survive extraction → IR → re-elaboration unchanged. Gate for everything else. Target ≥ 95%. |
| **Re-typecheck rate** | Fraction of rewritten proofs that kernel-check. Must be 100% in output (failures are dropped), but the pre-filter rate shows how good candidate generation is. |
| **Compression** | Total source size and IR size of (library + proofs), before vs after, overall and per theorem. |
| **Library quality** | Number of learned entries, uses per entry, arity, statement size. |
| **Held-out reuse** | Fraction of held-out theorems whose proofs use at least one abstraction learned on train files. DreamCoder's key generalization measure. |
| **Wake improvement** | Fraction of theorems for which wake found a proof shorter than the best refactoring of the original. This is the direct test of G3. |
| **Solve rate vs budget** | On held-out goals with their proofs hidden, fraction solved within the time budget, across iterations of the loop. This is the DreamCoder learning curve. |
| **Readability** | Blind human rating of a sample of before/after pairs (Lucas plus anyone willing). |
| **Depth** | Distribution of Bennett's abstracted logical depth (§5.10) for learned abstractions vs original lemmas. |
| **Cost** | Wall-clock time per phase per iteration. |

### Ablations
- Compression only (no wake, no dreaming).
- Wake + compression, no recognition model.
- Full loop without fantasies (replays only).
- Stitch vs babble for compression.

---

## 7. Risks

| # | Risk | Mitigation |
|---|---|---|
| R1 | **Expr size.** Elaborated terms are large, and stripped IR may not re-elaborate. | Erase only what the elaborator can reinsert; track round-trip rate from M0; keep opaque leaves. |
| R2 | **Tactic proofs.** Terms generated by `simp`/`grind` etc. swamp any compression. | Compress at the trace level (lemma sets), not raw terms (§5.2.1); use InfoTree to map terms to tactics. |
| R2b | **Learned `@[simp]`/`@[grind]` tags** cause loops, slowdowns or brittle proofs. | Tag only after an empirical check, including the `simpNF` linter and timing (§5.2.1). |
| R3 | **Typecheck cost.** Every candidate needs Lean elaboration, which is slow. | Cheap filters first (Stitch utility, arity, uses); cache elaboration results; parallelize per file. |
| R4 | **Search explosion.** Inventing intermediate `have` types is open-ended. | v1 only uses types produced by patterns (§5.5); recognition model to prioritize; strict budgets. |
| R5 | **Unreadable abstractions.** MDL happily invents opaque helper lemmas. | Review real output first (no filters in v1); add filters only if needed; naming step. |
| R6 | **Dependent types break anti-unification.** Generalizing one subterm can make others ill-typed. | Generalize only what elaborates; fall back to first-order anti-unification; reject otherwise. |
| R7 | **Construction rewrites change downstream behaviour** (defeq, instance resolution, new diamonds). | File level is additive only; replacement only at folder level behind deprecation; full downstream build; defeq check on diamond paths (§5.7.1). |
| R8 | **Mathlib is already well factored**, so gains may be small. | Measure on the toy corpus and on less-curated code too (e.g. a student project or competition solutions). A small gain on Mathlib is still a result. |
| R9 | **Tooling drift** across Lean and Mathlib versions. | Pin versions; keep the Lean-side API surface small. |

---

## 8. Milestones

Each milestone has an exit criterion. Proof level comes first, then files, then folders, as agreed.

### M0. Infrastructure
- Lake package `paclib` with a pinned toolchain and Mathlib.
- Extract every theorem's proof term and InfoTree from a set of files.
- Define the IR; implement IR ↔ Lean syntax and the round-trip check.
- Build the toy corpus.
- **Exit:** ≥ 95% round-trip on the toy corpus and ≥ 90% on the Mathlib slice.

### M1. Proof level: compression only
- **Status: CLOSED (2026-12-12).** M1b, M1c, M4a and M1d answered the question: learned abstractions save at most 1.5% net on about 13,000 theorems in five corpora, and what recurs across files is plumbing. Learned abstractions as a compression objective are done. See [docs/M1-summary.md](docs/M1-summary.md).
- **M1a.** `have`/`show` normal form via hoisting and CSE within a single proof (§5.3), with `--flatten` as an option; results reported for both modes. No library learning yet.
- **M1b.** Abstraction sleep with Stitch across the corpus (§5.4): learned abstractions and learned patterns emitted as Lean theorems; proofs rewritten to use them.
- **M1d. Corpus study** (risk R8): rerun M1c (tactic-level compression with the compile check, and its optimistic bound) and the M4a Stage A census, unchanged, on less curated corpora: Tao's *Analysis I* companion (`teorth/analysis`), Mathlib's `Archive/` and `Counterexamples/`, optionally `compfiles`, and the Euclid–Euler original proof (reported separately, not counted). Each corpus is pinned by repository URL and commit and fetched by the scripts; only our edits and results are committed. Theorems whose proof contains `sorry` or depends on a sorried declaration are excluded. Same metric as M1c.
  - **Decision bar for M1d** (fixed 2026-12-12, before the first run):
    - *Gate:* every kept abstraction and every rewritten proof compiles, also in CI.
    - *CORPUS IS THE LIMIT (pass)* if, on at least one non-Mathlib corpus with 500 or more proved theorems: (1) M1c net saving of at least 3%; (2) at least 5 kept abstractions used in 2 or more files; (3) at least 5 of the top 10 judged real mathematics or a real proof technique rather than plumbing.
    - *METHOD IS THE LIMIT (fail)* if every corpus's M1c net saving is under 1%.
    - *INCONCLUSIVE* otherwise. A corpus with fewer than 500 proved theorems is reported but is too small to decide on its own.
    - M4a Stage B runs on a corpus only if the median proof length of its family members is at least 100 characters.
- **Exit:** measurable source-size reduction on both corpora, 100% of output kernel-checked, and a readable sample of learned entries.

### C1. Lemma-suggester test (clean-up assistant)
- **What it tests.** Whether the Euclid–Euler clean-up (42%: two parts of a proof compute the same fact, so state that fact as a lemma) can be done systematically. A script (`scripts/c1/flag.py`, reusing existing code only) **flags** groups of repeated proof structure: (a) M4a Stage A census families; (b) M1c sequence candidates with 2 or more occurrences in one file, including two in one proof, each at least 80 characters of tactic text. Files are scored by the proof characters (M1c metric) in their flagged groups. Claude Code then **suggests**, by a fixed protocol, one lemma per group, states and proves it, and re-proves the group's members from it; Lean checks everything. Building an automatic tool is not part of C1; C1 decides whether it is worth building.
- **Sample** (fixed by rule before any suggestion, committed as `scripts/c1/files.txt`): the 8 highest-scoring files of each of *Analysis I*, Archive + Counterexamples and compfiles (24 files; M1d's pinned commits), skipping files whose flagged text is under 500 characters. Plus `CaseStudies/EuclidEuler/Original.lean` as a calibration file, reported separately and not counted.
- **Protocol per file.** Work only on flagged groups; one lemma (statement + proof) per group; every member re-proved actually uses it. Every original theorem keeps its name and exact statement (checked with a Check file: `example : <old statement> := New.name`), and the file compiles. No other golfing; no stronger automation (`grind`, `aesop`, `nlinarith` hint lists) except inside the new lemma's own proof. At most 3 attempts per group and 45 minutes per file; a failed group is reverted and recorded with its reason. Only patches against the pinned commits are committed.
- **Metric** (SPEC §5.1): per file, proof characters of all its theorems before, and after including the new lemmas' full declarations (statement and proof). Shrink = (before − after) / before. Also groups flagged, groups with a compiling suggestion, and a verdict per new lemma: mathematics / proof technique / plumbing.
- **Decision bar for C1** (fixed 2026-12-12, before the run):
  - *Gate:* every changed file compiles with all original statements unchanged, also in CI.
  - *PASS* (worth building the tool) if: at least 8 of the 24 files shrink by 10% or more; at least half of all flagged groups get a compiling suggestion; and at least half of the kept lemmas are judged mathematics or a proof technique.
  - *FAIL* (stop paclib) if fewer than 4 of the 24 files shrink by 5% or more, or fewer than a quarter of the groups get a compiling suggestion.
  - *INCONCLUSIVE* otherwise.
  - *Amendment* (2026-12-12, after flagging and before any suggestion; decided by the project owner): the sample has 372 flagged groups and up to 62 in one file, far more than 45 minutes per file allows. Groups are therefore attempted in a fixed order (largest flagged text first) until the file's time runs out. The two group criteria are computed over the **attempted** groups; the share over all flagged groups is reported alongside. Two protocol details fixed at the same time: a compiling suggestion is *kept* only if it does not make its file longer (otherwise it is reverted and recorded as "compiles, does not pay"); and "groups with a compiling suggestion" counts every group whose lemma and re-proved members compiled, kept or not.
- **Result** (2026-12-12, [docs/C1.md](docs/C1.md)): **FAIL.** 78 of the 372 attempted groups (21.0%) got a compiling suggestion; 4 of the 24 files shrink by 10% or more (5 by 5% or more; median 0.43%); 30 of the 53 kept lemmas (57%) are mathematics or a proof technique. Gate met (16 patches, checked in CI). Recommendation: do not build the lemma-suggester tool.
- **Review** (2026-12-13, [docs/reviews/C1-review.md](docs/reviews/C1-review.md)): every number recomputes and the gate holds in CI. "Not PASS" is robust: the file criterion (4 of 24 files ≥ 10%, one of them plumbing) fails on any reading. The FAIL itself is close to the line: about a third of the flagged groups have members that are already one-line proofs or corollaries of each other (flagger noise); leaving those out gives 31%, INCONCLUSIVE. The protocol forbade restructuring a proof around its new lemma, so the shrinks are a lower bound for "state a lemma, then rewrite" (Euclid–Euler: 2.9% under C1 against 42% by hand).
- **Status: CLOSED (2026-12-13).** Decision by the project owner: C1 closes the **lemma-suggester line** (flag repeated structure, suggest one lemma per group) and the tool is not built. It does **not** close paclib, although the bar's FAIL branch reads "stop paclib". The project continues with a new direction, automating the `have`/`show` style of factoring that the Euclid–Euler clean-up used; it will get its own milestone and bar when specified. A copy-paste report built on the flagger remains possible (see [docs/C1.md](docs/C1.md) §9).

### E1. Have-factoring (the `have`/`show` style, automated)
- **What it tests.** Whether the factoring style of the Euclid–Euler clean-up can be done by a mechanical tool (no LLM in the rewrite loop): every proof becomes a flat chain of steps ending in a `show`, and facts that repeat across a file become lemmas found by anti-unification. Feasibility review: [docs/reviews/have-factoring-feasibility.md](docs/reviews/have-factoring-feasibility.md). Unlike M1–C1, **source size is not an objective**: a longer file in the target shape counts as a success (decided by the project owner, 2026-12-13).
- **Target shape (H-form).** A proof is a sequence of *steps*, each `have h : T := …` or `obtain ⟨…⟩ : T := …` (also `set`/`let` for definitions), followed by one final `show T by …` or `exact …`. Rules:
  - **Obtains outside haves** (project owner, 2026-12-15): every `obtain` sits in the main chain, never inside a step's proof, so a proof reads as a series of `have`/`obtain` steps followed by a `show`. An `obtain` that unpacks something built from an `intro` inside a step makes that step a lemma taking the unpacked parts as hypotheses. This is a target, not a hard rule: if it causes problems they are reported.
  - **No nested steps:** no step's proof contains a `have`, `obtain`, `suffices` or `calc` block of its own. A nested step is hoisted into the main chain when it uses nothing the outer proof introduced; hoisted under a `∀` over those variables when it does; otherwise the outer step becomes a lemma (whose own proof is again in H-form).
  - **`intro` is allowed** (`intro`, `rintro`) at the start of a step's proof and of the final `show`.
  - **Each step is closed by one call:** after its optional `intro`, a single automation call with an optional lemma list (`grind`, `simp`/`simp only`/`simp_all`, `omega`, `ring`/`ring_nf`, `linarith`/`nlinarith`, `positivity`, `norm_num`, `decide`, `rw`, `aesop`), or a proof term of at most 100 characters (`exact t` or `:= t`). Where no single call closes a step, it is split at the original proof's intermediate goals.
  - **Lemmas:** a step is lifted to a top-level lemma when its closure (the variables and hypotheses its proof actually uses) is at most 4 entries and it is used at least twice, or when it cannot be split into closable steps; otherwise it stays a step or is inlined. A shallow single-use step (closed by one automation call with no lemma list, from the context alone) is inlined.
  - **Why inline shallow steps** (project owner, 2026-12-15): a proof is read as a dependency graph, with lemmas and steps as nodes and their uses as edges, like a blueprint graph radiating out from the main theorem; a step's own proof is a small graph whose leaves are lemmas and, ultimately, the axioms. The aim is proofs that humans can read and that machines can informalize. A node should be close enough to the nodes it uses that a reader can bridge the gap unaided, so steps that only signpost (closed by a lemma-free call) are inlined rather than kept, and a shorter proof is preferred.
  - **Final line** (project owner, 2026-12-16): the final call is written `show T; <call>` on one line, with `T` the goal at that point, so the end of a proof stands out from its steps (`show T by …`, `show T from …` and `show T := …` do not parse as tactics in this Lean version).
  - **Intro steps become lemmas** (project owner, 2026-12-16; narrowed the same day to steps that begin with an intro): a step whose proof starts with `intro`/`rintro` becomes a top-level lemma over the variables and hypotheses its proof uses, when they are few (at most 4) and the statement makes sense on its own; when an existing (Mathlib) lemma proves it directly, that lemma's name is used instead of a new one. Not every such step: a step whose closure is large stays a step.
  - *Amendment* (project owner, 2026-12-16): criterion (5) of the bar (at most 50% of extracted lemmas used once) is not applied to lemmas lifted from intro steps, for the time being; it still applies to shared lemmas. To revisit: some lifted lemmas are poor, e.g. Euclid–Euler's `e1_6 : (2 ^ (k + 1) - 1) * x + (2 ^ (k + 1) - 1) * m = (2 ^ (k + 1) - 1) * σ 1 x → (2 ^ (k + 1) - 1) * σ 1 x = (2 ^ (k + 1) - 1) * (x + m)`, a one-line rewrite with nothing general about it.
  - *Amendment* (project owner, 2026-12-16): a case split (`cases`/`rcases`/`induction`/`match`/`interval_cases`/`fin_cases`) whose every arm is closed by one call counts as one call, whether written with `| c => call` arms or as `split <;> call`. Arms longer than one call become steps, one per constructor, stated for that constructor (its arguments as ∀ variables, hypotheses about the split variable as premises), and the final line becomes `cases x <;> call [steps]`.
  - *Amendment* (project owner, 2026-12-16, evening; replaces the per-constructor steps above): a proof by `cases` or `induction` has no separate final line. It ends with the `cases x with` / `induction n with` block itself, and each arm is one `refine` (or other one-call) term, so the block reads as several final lines, one per constructor:
    ```lean
    induction n with
    | zero => refine …
    | succ n ih => refine …
    ```
    The reason is motives: steps stated for each constructor ahead of the split, closed by `cases x <;> call [steps]`, run into motive problems. Steps that use `ih` or a constructor's arguments go inside their arm (approved with the proposals below, 2026-12-16).
  - *Decisions on the batch-1 blocks* (project owner, 2026-12-16, on sections 1 and 2 of the blocks write-up). The final line is a `refine`/`exact` term that uses the proof-term forms of the splitting tactics, with `(by …)` sub-terms where needed:
    1. A single call that is long or spans lines counts as one call, for now.
    2. `constructor` with bullets: each bullet becomes a `have` above it, and the `constructor` folds into the final term as an anonymous constructor `⟨h₁, h₂⟩`.
    3. `ext` then `constructor` with bullets: the same, with `ext` folded in as its proof-term form (`funext`, `Set.ext`, `Finset.ext`, …): `refine Set.ext fun x => ⟨h₁ x, h₂ x⟩`. The `ext` lemma is looked up per type from the elaborated proof.
    4. `ext` then one `simp`: one `refine` with a `(by simp […])` sub-term, e.g. `refine funext fun x => by simp […]`.
    5. `simp_rw [f]` then `split_ifs <;> … <;> …`: counts as a miss for now.
    6. A rewrite chain `rw […]` counts as one automation call; a chain in the main chain becomes a `have` proved by it.
    7. `use w₁, w₂` folds into the final term as `⟨w₁, w₂, …⟩`, the remaining goals becoming `have`s above it.
    - For `use` and `constructor` bullets whose goals depend on a witness or on variables introduced inside the bullet, the `have` is stated as `∀ vars, hypotheses → conclusion`.
  - *Decisions on the batch-1 blocks, sections 3 to 6* (project owner, 2026-12-16):
    1. A calc inside a step's proof becomes haves in the usual way, and the nested haves are then hoisted in the usual way.
    2. An intro step with its own haves should be lifted as a lemma over its variables (`∀ a b …`); the cap is raised (see *Approved proposals*).
    3. Haves under other openers (`suffices`, `let`, `by_contra`, `cases`) move above the opener, with `∀`/premises added for what the opener introduced, and the opener folds into the final `refine`.
    4. A single call that spans lines counts as one call (as in the sections 1–2 decisions).
    5. A calc the calc pass could not split: read its relations from the syntax tree (or the elaborated type) instead of the text.
    6. `t <;> u <;> v` chains are a miss for now, like `simp_rw` + `split_ifs` (see *Before shipping*).
    7. `rw […] <;> · tac`: the bullet becomes a `have` above the `rw`, which then uses it.
    8. Lemmas used once are fine for now; see how the new rules change this.
    9. `(by grind)` inside a statement is acceptable for now; where possible, lift it to a `have` above.
    10. Run time is not a concern unless it becomes prohibitive or expensive.
  - *Approved proposals* (project owner, 2026-12-16):
    - Lifted lemmas may close over up to about 8 variables and hypotheses (was 4); type variables become implicit binders.
    - A step's statement is taken from the source text whenever the source has one. Otherwise it is printed with coercions explicit, and each printed statement is checked to compile before it is used.
    - A `(by grind)` sub-term in a statement is lifted to a `have` above when its proof needs no variables bound inside the statement; otherwise `(by grind)` stays.
  - *Have proofs and obtains* (project owner, 2026-12-17):
    - **A step's proof has the same shape as the final line**: a `refine`/`exact` term using the proof-term forms of the splitting tactics (`fun` for `intro`, `⟨…⟩` for `constructor`/`use`, `funext`/`Set.ext` for `ext`, `h.elim` for `obtain`), with `(by …)` sub-terms of one call each. A short intro step stays a `have` (`fun x hx => by grind`); a long one is lifted as a lemma.
    - **No `obtain` in the chain** (replaces *Obtains outside haves* above): after `obtain ⟨x, hx⟩ := h`, every later step that uses `x` is stated `∀ x, P x → …`, and the `obtain` moves into the final term as `h.elim fun x hx => …`. Equivalently, the part of the proof after the `obtain` is one lemma over `x` and `hx`, closed by `exact h.elim (lemma …)`. An `obtain` with alternatives (`h | h`) becomes `Or.elim`, under the cases rule.
    - **`<;>` chains** (project owner, 2026-12-17): `t <;> u` means `t` followed by one bullet per goal of `t`, each running `u`. When the left side is a case split, it stays a split (one call when the tail is one call), and the tail is merged into one call where possible (`norm_num […] <;> decide` → one call). Only when that fails, or when the left side is not a split, is the chain expanded into bullets and handled by the bullet rules (`constructor <;> simp` → `⟨by simp, by simp⟩`).
    - **`simp_rw [f]` + `split_ifs`** (project owner, 2026-12-17), cheapest first: (1) one call that does its own `if` splitting (`grind [f, …]`); (2) treat `split_ifs` as a case split and merge the leaf calls into one; (3) give the definition one lemma per piece (`f_zero`, `f_of_lt`, …, as Mathlib does for definitions by cases) and prove the goal from those with a split on the input.
  - *Decisions on the run-3 blocks* (project owner, 2026-12-18; examples in the blocks write-up, section "Run 3"; numbered as in the owner's messages; 4, 5, 9 and the open parts of 13 were proposed by Claude and agreed by the owner the same day):
    - (1) A single `rwa` or `simpa` (or any other single call) that spans lines counts as one call, as decided on 2026-12-16; the census is to accept it.
    - (2) A `<;>` chain written over several lines (Imo2016P2 `row_block_count`: `interval_cases … <;> fin_cases c <;>` / `norm_num […] <;> decide`) is expanded into nested bullets, and the bullet rules take it from there. The proof may get much longer; the aim is an H-form and a method that works.
    - (3) `rw […] <;> · tac` where the bullets close the rewrite's side goals: each bullet becomes a `have` above the `rw`, which then uses it. A variable or hypothesis that the bullet's proof uses but that is not available above the `rw` is added to the `have`'s statement under a `∀` (or as a premise).
    - (4) A `calc` the calc pass could not split (Imo2016P2 `desc_block_count`, `desc_block_count'`, `balanced_of_fibers`): the pass split each calc line by searching the text for a relation with a space on each side, so it missed an `=` at the end of a line and split at the `∈` of `∑ x ∈ keys, …`. The left side, relation and right side are to be read from Lean's syntax tree, keeping their source text (as decided 2026-12-16, sections 3–6, item 5).
    - (5) A rewrite of the goal before the work (steps follow it), as in the *Openers* rule:
      - `unfold f`, or `simp_rw`/`rw` with only definitions: deleted, since the unfolded goal is the same goal up to definitions (`intro` sees through them); the final `show` line states the goal as it reads at that point.
      - `rw [L₁, L₂]` with lemmas: first merge the lemmas into the final call (`simp [L₁, L₂, …]`); else the rest of the proof becomes a step `have h : G'` (`G'` the rewritten goal) and the final line is `show G; rwa [L₁, L₂]`. A `simp only [L]` rewrite is closed the same way by `simpa only [L] using h`. Cost: `G'` has to be printed and can be long.
    - (6) `apply f` followed by long bullets: each bullet becomes a `have` above the `apply`, and the `apply` becomes `refine f …` (or `exact`) using them when it proves the goal.
    - (7) `rcases` followed by bullets: each bullet becomes a `have` above the `rcases`, with `∀`s and implications added for what the `rcases` introduced, and the split closes with one call per arm.
    - (8) `use w` and `ext x` followed by more openers: turn them into `refine` (`refine ⟨w, ?_⟩`, `refine funext fun x => ?_`, or the type's own ext lemma) and handle what follows with the other rules; this covers openers after openers.
    - (9) The rest of the non-step tactics:
      - `induction x` followed by `case c => …` arms is rewritten as `induction x with | c => …`, and the cases/induction rule applies.
      - `by_cases h : p` joins the case splits; its long arms are handled by (7).
      - `refine' f _ _` is read as `refine f ?_ ?_` and handled by (6).
      - `obtain h | h := …` followed by bullets is handled by (7).
      - `convert! L` followed by calls: first try one call, `simpa using L`; else the goals `convert` leaves become `have`s above it, as with `apply`.
    - (10) A step whose proof is `ext`, `rw`, `simp` and so on: the step's own proof is put in H-form, and its `have`s are moved out above the step, under `∀`s for the variables and hypotheses that exist only inside the outer step (the nested-step rule).
    - (11) A step closed by one call that spans lines is left as it is (as in (1)).
    - (12) `refine`/`convert!` followed by a rewrite: the rewrite becomes a `have` whose proof is the rewrite, moved above the `refine`, with variables and hypotheses added where needed.
    - (13) One-of-a-kind steps:
      - `intro`, `refine ⟨…, ?_⟩`, `intro`, `exact`: one `refine fun … => ⟨…, fun … => ?_⟩` (or `exact` with the last term in place).
      - `apply Finset.sum_congr rfl`, `intro`, then `apply` with bullets: the `intro` folds into the term as `fun … =>`, and (6) handles the bullets.
      - `ext j`, `simp only […]`, `constructor` with bullets: one `refine` with the proof-term forms of `ext` and `constructor`, with the `simp only` as a `(by simp only […])` sub-term.
      - `simp only […]`, `intro …`, `simp […]`: as in (5), the rest becomes `have h : G'` proved by `fun … => by simp […]`, and the step closes with `simpa only […] using h`.
      - A two-call `(by simp only [L]; exact t)` sub-term becomes the one call `(by simpa only [L] using t)`; if that fails, the sub-term becomes a `have` above.
      - `match n with` arms: left as they are in the final line, like `cases` and `induction`.
      - A `haveI h : … := by rw […]; exact …` inside a term proof is treated as a normal `have` step.
  - *Pipeline fixes after run 3* (project owner, 2026-12-18; questions 14 to 16 on the run-3 blocks):
    1. The calc pass also handles a `calc` inside a step's proof or inside a case/induction arm (not only main-chain calcs), reading each line's left side, relation and right side from the syntax tree. The resulting `have`s are then hoisted by the usual rules, or stay in their arm when they use the arm's variables.
    2. Unnamed hypotheses are named before hoisting (`by_contra!` → `by_contra! h`, `have := …` → `have h := …`), so the hoist pass no longer skips them ("anonymous `have` would be shadowed"). A nested `have` under `by_contra!`, `suffices`, `let` or `cases` is then hoisted with what the opener introduced as a premise, e.g. `have hx0 : (∀ n, x n ≤ 0) → x = 0` out of `by_contra!` in Notation `upward_continuous`.
    3. The hoist pass runs again after each pass of the pipeline, so nested steps created by later passes are hoisted too.
    4. **`let`s first** (project owner, 2026-12-18): a proof reads `let`/`set` definitions, then `have` steps, then the final `show`/`refine`. A `let` that uses only the theorem's variables (or earlier `let`s) moves to the top of the proof; one built from something the proof creates (a variable from an `obtain`) moves to the top of the part where that exists, which under *No `obtain` in the chain* is the top of the lemma over the obtained variables. A lifted lemma that uses a `let`/`set` local takes its definition as a hypothesis (`(hc : c = fun i => …)`), since the lemma sits outside the proof and cannot see the `let` (this is why run 3's lifts of Section_1_3_1 `RealSimpleFunction.pos` and `weightedMeasureSum_eq_of_eq` failed to compile). Turning such `let`s into top-level `def`s is left for later, with constructions. When a change is undone because the file stops compiling, the pass records the error.
  - **The procedure is recursive** (project owner, 2026-12-18): a step's proof is a proof of its own goal in its own context, so it is put in H-form by the same procedure as a theorem's proof. For one proof: (1) prepare this level (name unnamed hypotheses, `let`s first, `use`/`ext` to `refine`, `refine'` to `refine`, `case` arms to `with |`); (2) reshape this level into steps and a final line (calcs, `<;>` chains, goal-splitting openers, goal rewrites), which can create new `have`s; (3) recurse into each step's proof; (4) flatten: hoist each step's own `have`s above it under `∀`s for what exists only inside it, or lift the step as a lemma; (5) close each step with one call and inline shallow steps; (6) write the final line. Reshaping is top-down and finishing is bottom-up; the recursion ends because each call works on a strictly smaller proof. Shared lemmas (anti-unification) run once over the whole file after every proof is in H-form. Every rule is written once, for "a proof", and applies at every depth (run 3's passes mostly looked at the main chain only). The procedure, step by step, is written up in the Claude Doc "E1: the procedure for putting a Lean proof in H-form".
  - *Constructions* (project owner, 2026-12-17; future work, with the gold set): when a set of steps, lemmas or theorems share a subset of variables and hypotheses, that subset becomes a `structure` (a `class` only where instance search should find it), and the statements take it as one argument. In the terms of "patterns – abstractions – constructions": the final `refine` terms are the patterns, the statements are the abstractions, and the bundles of variables and hypotheses are the constructions. Batch-1 examples written by hand: Imo2019Q2's `Imo2019q2Cfg`, Usa2020P2's `Supp S`; Section_1_3_1's repeated `k, c, E, hmes` is one waiting to be named. Found by the same anti-unification as the gold set, applied to binder lists.
  - *Gold set*: the gold lemmas generalise 2 or 3 sibling theorems, so finding them needs anti-unification of sibling statements and proofs, plus the hypotheses the shared proof uses. A separate piece of work, after the reshaping rules.
  - *Before shipping* (project owner, 2026-12-16; none of these block E1's batches, all must be settled before anything ships):
    - **Names.** Extracted lemmas are named `e1_N`, and hidden proof names (`zPart._proof_2`) can appear in statements. Find a method to give lemmas Mathlib-style names derived from their statements.
    - **Long printed statements.** Statements that Lean prints can be much longer than what an author writes (erdos_613's `….toLeft.toLeft.toLeft.toLeft.card`). Break them up into smaller `have`s, and prefer the source text where there is one.
    - **`<;>` chains.** `interval_cases … <;> fin_cases … <;> norm_num … <;> decide` and `simp_rw […]` + `split_ifs <;> … <;> …`: handling agreed 2026-12-17 (above); check the result before shipping.
    - **`sorry` proofs.** Left out of the counts for now. A proof with `sorry` can be put in H-form too, with each `sorry` carried as a step's proof.
    8. An opener before a step's call folds into the term as a `(by <opener>)` sub-term.
    9. (Question, not a rule) A step proved by a case split with longer arms should become a lemma (Usa2020P2 `n_le_of_mem_nonZ`, step `step`).
    10. `refine … ?_ …` followed by `rw`/`norm_num`: the `?_` goal becomes a `have` above the `refine` (preferred), its bound variables as ∀ binders, or the calls go into the term as a `(by …)` sub-term.
  - **Calc blocks become steps** (project owner, 2026-12-16): every `calc` block, the final one included, becomes a series of `have` steps (one per line of the chain), then the final call combines them, even though some readers prefer `calc`.
  - **Sets for long repeated terms** (project owner, 2026-12-16): a long expression that recurs in a proof (such as a witness given to `use`) is named once at the start with `set x := e with hx`.
  - **Openers** (2026-12-16): a tactic that only reshapes the goal (`unfold`, `rw`, `simp`, `change`) moves into the final call; its effect on a hypothesis (`at h`) becomes a step. A tactic that splits the goal (`use`, `refine ⟨…⟩`, `constructor`, `apply f`, a case split, `ext`) turns each subgoal into a step and the final call assembles them (`exact ⟨…⟩`, `exact f h₁ h₂`, `exact h.elim b₁ b₂`, `exact funext h`).
  - **Shared lemmas:** step and theorem statements within a file are anti-unified pairwise; holes of `Prop` type become hypotheses of the lemma. A generalization is *non-trivial* if it has at least 2 instances at different positions and its instances' proofs use at least 2 distinct lemma constants (so it is not one existing lemma, instantiated). Its proof is found by, in order: (a) abstracting one instance's proof term and re-checking it, (b) one automation call with the union of the instances' lemma constants, (c) re-running one instance's tactic script with the holes generalized. Which route worked is recorded.
- **Corpus.** The 24 C1 files (`scripts/c1/files.txt`, M1d's pinned commits) and `CaseStudies/EuclidEuler/Original.lean` as calibration. **Gold set:** the 30 C1 lemmas kept with verdict *mathematics* or *proof technique* (`data/c1/*.json`).
- **Stage A: census** (one working session; no rewriting). For each file: candidate propositions (theorem statements, `have`/`obtain` types, `calc` steps and compositions of up to 3 adjacent `calc` steps); pairwise anti-unification within the file; the non-trivial generalizations, with whether route (a) or (b) proves them; the nested steps and how each would be resolved (hoist, hoist under `∀`, lift); and, for every existing step and `calc` step, whether one automation call (`grind [L]`, then `simp [L]`, with `L` the lemma constants of its original proof, 400,000 heartbeats) closes it in its original context.
  - **Stop rule** (E1 is reported as FAIL after Stage A) if any of: (1) on Euclid–Euler, no non-trivial generalization covers the σ step of both `Euclid` and `Euler` (`σ (2 ^ k * y)` in terms of `σ y`, under any sufficient hypothesis); (2) fewer than 6 of the 24 files have a non-trivial generalization proved by route (a) or (b); (3) fewer than 25% of existing steps are closed by one automation call.
- **Stage B: prototype** (three working sessions), only if Stage A passes: flatten to H-form, lift and extract lemmas by the rules above, rewrite the call sites, inline shallow steps.
- **Decision bar for E1** (fixed 2026-12-13, before any census code was written):
  - *Gate:* every rewritten file compiles with every original statement unchanged (a Check file, as in C1), also in CI.
  - *PASS* if all hold: (1) at least 90% of the theorems in the rewritten files are in H-form; (2) on Euclid–Euler, the tool produces `σ (2 ^ k) = mersenne (k + 1)` and `σ (2 ^ k * y) = mersenne (k + 1) * σ y` (any sufficient hypothesis); (3) it rediscovers at least 50% of the gold set (equivalent statements up to the form of the hypotheses, or a generalization of them); (4) in the project owner's blind review of the extracted lemmas (all of them, or a random 40), at least 50% are "would keep"; (5) at most 50% of extracted lemmas are used only once.
  - *FAIL* if the Stage A stop rule triggers, or (2) fails, or the gold-set recall or the "would keep" share is under 25%.
  - *INCONCLUSIVE* otherwise.
  - Reported, not judged: file size before and after, characters per step, how many steps needed a split, which proof route each lemma used.
  - *Amendment* (2026-12-13, during the Stage A run; decided by the project owner): `Analysis.MeasureTheory.Section_1_2_1`, the largest file, was left out after its census had run for over an hour; the stop rule is applied to the other 23 files.
- **Stage A result** (2026-12-13, [docs/E1.md](docs/E1.md)): **stop rule not triggered; continue to Stage B.** (1) The σ step is found and proved on Euclid–Euler (`(2 ^ k).Coprime y → σ 1 (2 ^ k * y) = (2 ^ (k + 1) - 1) * σ 1 y`, by lifting `Euclid`'s proof); (2) 15 of 23 files have a proved, covered non-trivial generalization (14 counting only those a lemma-free `grind`/`simp` cannot prove); (3) 55.8% of 3,675 existing steps close with one `grind [L]`/`simp [L]` call. Risk for Stage B: only 6 of 22 C1 gold lemmas are touched by the census's generalizations, against a recall bar of 50%.
  - *Correction* (2026-12-15): the first census over-counted nested steps (a `have`'s info node can span the rest of its block); rerun with the fix, numbers above unchanged in substance (docs/E1.md §3, item 8).
- **Stage B** is done in pieces at the project owner's request (2026-12-15), checking usage after each: (1) hoisting nested steps; (2) one call per step; (3) shared lemmas; (4) the full run on the 23 files against the bar; (5) the owner's blind review and the write-up. Piece 1 done on Euclid–Euler (nested steps 20 → 0, statements unchanged; docs/E1.md §6). Piece 2 done on Euclid–Euler (H-form 2 → 5 of 8 proofs, statements unchanged; docs/E1.md §7). Piece 3 done on Euclid–Euler (one shared lemma, `σ (2 ^ k * y)` under coprimality, used by `Euclid` and `Euler`; `σ (2 ^ k) = mersenne (k + 1)` not produced; docs/E1.md §8). Piece 4 done (2026-12-15): the full run on the 23 files passes the gate (every file compiles, statements unchanged) but **fails the bar**: H-form 17.9% → 35.4% of 1,383 theorems (bar 90%); `σ (2 ^ k) = mersenne (k + 1)` not produced (criterion 2); gold-set recall 0 of 22 (FAIL floor 25%); 6 shared lemmas, none used once (docs/E1.md §9). **E1 verdict: FAIL** under the fixed bar; the blind review (piece 5) cannot change it. 
- **E1 continued** (project owner, 2026-12-16): after the FAIL, the algorithm is developed further on the 23 files in three batches, mixed across the three corpora, with a pause after each piece to check usage. Batch 3 is held out: it is not looked at until the algorithm is frozen, and the bar is judged on it as well as on all 23 files. Batch 1 (development): Analysis.Misc.erdos_613, Analysis.MeasureTheory.Section_1_3_1, Analysis.MeasureTheory.Notation, Archive.Imo.Imo2019Q2, Archive.Imo.Imo2024Q5, Archive.Wiedijk100Theorems.BallotProblem, Compfiles.Imo2016P2, Compfiles.Usa2020P2. Batch 2 (check): Analysis.Section_11_8, Analysis.MeasureTheory.Section_1_3_5, Analysis.MeasureTheory.Section_1_1_1, Archive.Imo.Imo2001Q5, Counterexamples.Phillips, Counterexamples.AharoniKorman, Compfiles.Imo1990P5, Compfiles.Usa2018P6. Batch 3 (held out): Analysis.MeasureTheory.Section_1_3_2, Archive.Imo.Imo2024Q3, Counterexamples.GrothendieckPower, Compfiles.Imo2023P2, Compfiles.Imo2009P6, Compfiles.Usa2014P4, Compfiles.Imo2025P6. The bar itself is unchanged.
- **H-form redefined** (project owner, 2026-12-20; replaces *Target shape (H-form)* and the
  one-call rules above, which are kept as the **strict level**). H-form is now defined by the
  procedure that produces it, applied until the proof no longer changes:
  1. Recursively put the proof of every existing `have` into H-form.
  2. Turn each bullet into a step `have s : [the bullet's goal] := [its proof]`. The arms of a
     split (`cases`, `induction`, `rcases`/`obtain` with `|`, `match`, `by_cases`) are treated like
     bullets: each arm becomes a step closed over its case variables and hypotheses, and the split
     itself stays in the proof of the goal, each arm using its step.
  3. A tactic that changes a hypothesis becomes a step `have s : [the changed hypothesis] := …`,
     which adds a new hypothesis and leaves the old one. A tactic that changes hypotheses and the
     goal together is split into one step per hypothesis and one tactic on the goal when it can be
     (`simp at h ⊢`, `rw [R] at h ⊢`). When it cannot (`subst`, `cases h`, `simp_all`), it moves into
     the proof of the goal.
  4. Every tactic that can be written as `refine` with a proof term is (`intro`, `apply`, `exact`,
     `ext`, `use`, `constructor`, `by_contra`, `obtain`, …). The goals it leaves are handled as
     bullets.
  5. Write `show [goal]` after the steps, and move the tactics that change the goal below the steps
     into its proof, which may be any tactic proof. (Steps 4 and 5 are in this order to avoid
     cycles.)
  6. Hoist nested steps, adding to their statements the variables and hypotheses they need, so
     that no step contains steps of its own.
  7. Remove the steps that neither the proof of the goal nor another step uses.
  8. Repeat until nothing changes.

  The result reads: steps, then `show T` and a proof of `T`. A step's proof and the proof of the
  goal are *leaf proofs*: tactics on the goal with no steps of their own, no tactic that rewrites a
  hypothesis and leaves the goal open, and each arm or bullet a single tactic (after any `intro`s, which
  are part of its `refine fun … =>` term).
  - **Steps:** `have`, `obtain`, `let`, `set`, `intro`, and `rcases`/`rintro` without `|`. `choose`,
    `generalize` and `lift` are to be decided one at a time. For now `choose` counts as a step, and
    `generalize` and `lift` count as tactics on the goal.
  - *Rules for steps 2, 3 and 6* (project owner, 2026-12-20):
    - **Step 2, bullets that share a witness.** When bullets share a metavariable for a witness
      (`refine ⟨?x, ?_, ?_⟩` or `use` with a `?_` witness, proving `∃ x, P x ∧ Q x`), each bullet that
      uses the witness is generalized over it. The `Q` bullet becomes `have s : ∀ x, P x → Q x`, with
      the goals of the other bullets about `x` as its hypotheses. The `P` bullet becomes its own
      step. The witness `v` is filled in after the `show`, as `⟨v, hp, s v hp⟩`. When no other bullet
      constrains `x`, the step is `∀ x, Q x`. When the generalized statement is false, the bullet
      stays in the proof of the goal.
    - **Step 3, rewrites of a hypothesis.** The new step is `h'`, and `h` is renamed to `h'` in
      everything that follows. A rewrite that turns a hypothesis into `False` becomes
      `have s : False := …`, and the proof of the goal uses `s.elim`. `at *` becomes one step per
      hypothesis it rewrites.
    - **Order of steps.** After hoisting, the steps are in dependency order, and a step's proof may
      cite earlier steps by name. Step 7 removes the steps that nothing cites.
    - **Step 6, `let` and `set`.** A `let` or `set` moves up to the highest point where everything
      in its value is in scope. Its value is substituted for the variable only when the `let`
      cannot be moved above a use.
    - **Implicit uses (proposed 2026-12-20, in use until the owner says otherwise).** When the rest
      of a proof uses a renamed hypothesis or a hoisted step without naming it (`lia`, `grind`,
      `linarith`, `simp_all`), or names it where a tactic needs a local hypothesis (`at h`,
      `subst h`, `fin_cases h`), the rest becomes a step `s : ∀ Δ, G` whose Δ holds the fact as a
      hypothesis, and the proof ends `exact s … (h' x hx)`.
  - **Printing statements back:** a step's statement is taken from the source text when there is
    one. Otherwise it is printed, checked to elaborate back to the same statement, and printed
    again with coercions, binder types and numerals explicit if it does not. Proofs whose statements
    still do not print back are skipped and listed.
  - **Scoring** (`scripts/e1/score.py`): both levels are reported. The scorer checks the shape
    from the syntax. It does not require the `show` line, which the rewriter writes, and it does
    not check step 7 (unused steps), which needs the elaborated proof.
- **Status: H-formalizer done for now (2026-12-21).** The metaprogram alone puts 85–88% of the theorems of each batch's original files in H-form, held-out batch 3 included (docs/E1.md §32); the project owner judged 80–90% enough for now, with the `lean-h-form` skill for the rest. Shared lemmas (criteria (2)–(5) of the bar) move to A1.

### A1. The antiunifier: abstractions
- **What it tests.** Whether anti-unification over H-form proofs recovers the lemmas a careful person would extract. It is the second main tool beside the H-formalizer. Design: the Claude Doc "Antiunifier: design and plan" (2026-12-21), approved by the project owner the same day with all six recommendations; written up in docs/A1.md.
- **Units.** A *closed step* is an H-form step `have s : T := p` lambda-lifted over its closure Γ (the variables and hypotheses its proof uses): the statement `∀ Γ, T` with its proof. Theorems (with their proofs) and final `show` lines are units too.
- **Method.** Candidate pairs come from a `DiscrTree` over the units' conclusions. Each pair's statements and proofs are anti-unified together (the `Paclib/ProofAU.lean` algorithm): a difference becomes a hole, the same pair of values is the same hole, a difference under binders becomes a higher-order pattern hole, and a hole of `Prop` type becomes a hypothesis. When a leaf proof's elaborated term is too large to compare, the closed statements are anti-unified and the result is proved by re-running the leaf tactic. Each generalization is the least general one that covers its instances. It is tidied (beta, eta, unused parameters, hypotheses it can be proved without), proved in source by (a) an instance's leaf tactic, (b) one call with the instances' lemma constants, (c) the first instance's proof with its values replaced by parameters, or (d) the generalized proof term, and the route is recorded. Each instance step becomes `exact L v₁ … (by call) …` (`by grind [L]` as a fallback). A lemma is kept only if the file compiles, every original statement is unchanged, at least two instances use it, and its proof chains at least two lemma constants (not a rename of one existing lemma).
- **Decisions** (project owner, 2026-12-21): (1) abstractions first, then a patterns census, then constructions, each with its own bar; (2) A1 is judged by E1's criteria (2)–(5), unchanged; (3) the input is the H-formalizer's output from the **original** files, not the hand-edited ones; (4) of overlapping candidates, keep the one with the most instances, then fewer hypotheses, then the shorter statement, with BALD depth (§5.10) as a tie-breaker once computed; (5) instances use a lemma as `exact L …` with explicit arguments; (6) lemmas get Mathlib-style names from their statements' head constants, from piece 2 on.
- **Scopes.** Steps across proofs of one file (C1 "sequences"), sibling theorems (C1 "families"), then steps and lemmas across files (a shared file, §5.8).
- **Corpus.** The 23 E1 files and Euclid–Euler, in E1's batches: batch 1 for development, batch 2 for checking, batch 3 held out (the antiunifier has not seen it). **Gold set:** the 22 distinct C1 lemmas kept with verdict *mathematics* or *proof technique* in those files (`data/c1/*.json`).
- **Pieces**, with a pause after each: (1) units, pairing and the core on Euclid–Euler and Usa2020P2; (2) from candidate to lemma in the file, on batch 1; (3) n-ary clusters, sibling theorems and ranking, on batches 1 and 2; (4) across files; (5) the full run against the bar, batch 3 included, the blind review and the write-up.
- **Decision bar for A1** (fixed 2026-12-21, before any antiunifier code was written):
  - *Gate:* every rewritten file compiles with every original statement unchanged (a Check file, as in C1), also in CI, and no theorem leaves H-form.
  - *PASS* if all hold: (2) on Euclid–Euler, the tool produces `σ (2 ^ k) = mersenne (k + 1)` and `σ (2 ^ k * y) = mersenne (k + 1) * σ y` (any sufficient hypothesis); (3) it rediscovers at least 50% of the gold set (equivalent statements up to the form of the hypotheses, or a generalization of them); (4) in the project owner's blind review of the extracted lemmas (all of them, or a random 40), at least 50% are "would keep"; (5) at most 50% of extracted lemmas are used only once.
  - *FAIL* if (2) fails, or the gold-set recall or the "would keep" share is under 25%.
  - *INCONCLUSIVE* otherwise.
  - Reported, not judged: lemmas per file, instances per lemma, arity and statement length, the proof route of each lemma, pairs tried and proved, run time; gold-set recall per batch, and separately over the gold lemmas that are anti-unification instances at all (not mirror images or look-alikes).
- **Status: FAIL (2026-12-22).** Bar fixed. Piece 1 done (units, pairing, two routes; both checks pass, see docs/A1.md §1). Piece 2 done (lemmas inserted and used in the file; criterion (2) passes on Euclid–Euler; on batch 1 one lemma kept and gold-set recall 1 of 11, because the gold lemmas there are sibling families needing multi-call proofs; docs/A1.md §2). Piece 3 done (2026-12-22): route (c) replays the first instance's proof on the generalised statement; on batches 1 and 2 the gate holds on all 17 files, criterion (2) still passes, 13 lemmas kept (8 by route (c)), 2 used once, gold-set recall 2 of 11 on batch 1 and 0 of 3 on batch 2, because most gold lemmas are not generalisations of two siblings in one file (docs/A1.md §3). Piece 4 done (2026-12-22): the cross-file pass (one process per file, portable units handed on as JSON, each lemma in its own shared module) works end to end on a test pair; on batches 1 and 2 all 423 cross-file pairs were tried and gave no lemma, so the bar's numbers are piece 3's (docs/A1.md §4). Piece 5 done (2026-12-22): the full run, batch 3 included. The gate holds on all 23 files and Euclid–Euler; criterion (2) passes; 13 lemmas kept (none on batch 3, none across files), 2 used once (criterion (5) passes); gold-set recall 1 of 22 (5%), under the 25% floor. **A1 verdict: FAIL** under the fixed bar; in the owner's blind review 12 of 13 lemmas are "would keep" (92%, criterion (4) passes; one undecided), the most common request being to state variables and hypotheses before the colon (docs/A1.md §5).

### M2. Proof level: wake
- **Status: DROPPED (2026-12-12).** M2 presupposed a learned library of reusable entries, and no corpus produced one ([docs/M1-summary.md](docs/M1-summary.md)). M3 depends on M2 and is dropped with it.
- Library as a typed grammar; best-first type-directed search (§5.5) without a recognition model.
- Run the wake → sleep loop for several iterations.
- **Exit:** wake finds strictly shorter proofs than M1 for a nonzero fraction of theorems, and the held-out solve rate rises across iterations.

### M3. Proof level: dreaming
- Recognition model, replays and fantasies (§5.6).
- **Exit:** with the same budget, the full loop solves more held-out goals and/or finds shorter proofs than M2. Ablations in §6 are run and reported.

### M4. File level
- **M4a.** Statement anti-unification → generalized theorems.
  - **Pass/fail bar for M4a** (fixed 2026-12-11, before the first run; measured on the M1c corpus, `scripts/m1c/corpus.txt`, with the M1c metric: characters of proof text after `:=`, comments removed, whitespace collapsed, plus the size of the new library):
    - *Gate:* 100% of kept general theorems and rewritten proofs compile, also in CI.
    - *Stage A stop rule:* if fewer than 5% of written theorems are in statement families of size 3 or more, stop after the census and report M4a as a fail.
    - *PASS* if all hold: (1) net saving of at least 2%; (2) at least 10 kept general theorems, each used by 3 or more members; (3) at least 3 of them used in 2 or more files; (4) in an honest review of the top 10, at least 5 are real mathematics rather than Lean plumbing (whether or not Mathlib already has them, which is reported separately).
    - *FAIL* if the net saving is under 1%, or fewer than 5 general theorems are kept, or the Stage A stop rule triggers.
    - *INCONCLUSIVE* otherwise; then the Stage A census is run on a less curated corpus next.
- **M4b.** Constructions: parent structures, classes, parameterized definitions, with downstream re-check.
- **Exit:** compression gains on the Mathlib slice with zero downstream breakage.

### M5. Folder level
- File clustering, new shared files vs merges, import-graph checks.
- **Exit:** a reorganized slice that builds, with lower total size than M4.

### M6. paclib library
- Select the most reused patterns, abstractions and constructions across all runs; name, document and test them; publish as a Lean 4 package.
- Semantic versioning with a deprecation policy (§5.7.1).
- **Exit:** a tagged release that builds against a current Mathlib.

---

## 9. References

- Ellis et al. *DreamCoder: Growing generalizable, interpretable knowledge with wake-sleep Bayesian program learning.* PLDI 2021. arXiv:2006.08381.
- Bowers et al. *Top-Down Synthesis for Library Learning* (Stitch). POPL 2023.
- Cao et al. *babble: Learning Better Abstractions with E-Graphs and Anti-Unification.* POPL 2023.
- Grand et al. *LILO: Learning Interpretable Libraries by Compressing and Documenting Code.* 2023.
- Lean 4 metaprogramming book; Mathlib4.

---

## 10. Open questions for review

1. ~~Target corpus~~ **Answered:** Mathlib, Tau Ceti and recent lab-released Lean code are the candidates (§6); start with a Mathlib slice. Licensing and format still need checking.
2. ~~Tactic vs term output~~ **Answered:** term mode with `by` only for tactic leaves; prefer proof terms; `simp`/`grind` case by case, ideally `grind` only (§5.2).
3. ~~Decision procedures~~ **Answered:** staged plan in §5.2.1 (trace-level abstraction and learned `@[simp]`/`@[grind]` tags first, raw terms later).
4. ~~Readability thresholds~~ **Answered:** no restrictions for now; judge from real output (§5.1).
5. ~~Recognition model ambition~~ **Answered:** best tool for the job, not bound to DreamCoder's design (§5.6).
6. ~~Inductive types as type classes~~ **Decided: no.** Follow Mathlib's rule (see §5.7).
7. ~~Where the code lives~~ **Answered:** Lucas creates the GitHub repository; this spec moves into it.

### Setup decisions

8. ~~Pinned versions~~ **Decided:** latest stable Lean and matching Mathlib (§5.9).
9. ~~Compute budget~~ **Decided:** CPU-first on two machines, MX130 GPU optional if it works (§5.9); cloud later if needed.
10. ~~Licence~~ **Decided:** Apache 2.0. Licences of the candidate corpora (§6) still need checking.
