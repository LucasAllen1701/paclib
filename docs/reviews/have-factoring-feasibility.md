# Can the Euclid–Euler clean-up be automated? A feasibility check

*Assessment of Lucas's proposal (2026-12-13): proofs as a flat chain of `have`s ending in `show … by …`, no nested `have`s, `have`s that need an `intro` become lemmas, a logical-depth (BALD) rule for which subterms become `have`s, and anti-unification of `have` propositions and proofs to extract shared lemmas. Nothing was built or run; the evidence is the case study (`case-studies/euclid-euler.md`, `EuclidEuler-Clean.lean`), M1a, M4a, C1, and the literature below.*


> **Note (2026-12-13).** The project owner adjusted the proposal after reading this: file size is no longer a criterion, `intro` is allowed in step proofs, and steps are tactic proofs, ideally one automation call each (`grind [lemmas]`). The bar that applies is the one in SPEC §8 (E1); §6 below is the earlier draft.

## 1. Verdict

* **Buildable: yes.** Every piece is a known technique with Lean infrastructure behind it: goal states from the `InfoTree` (which M0 already reads), lambda lifting of a `have` into a lemma (Lean's `abstractNestedProofs`, Mathlib's `extract_goal`, AXLE's `have2lemma`), and anti-unification, which is a linear-time algorithm.
* **Worth testing: yes, but as a narrower claim than "automate the clean-up".**
  * The rules would have produced the lemma half of the Euclid–Euler clean-up: `sigma_two_pow` and `sigma_two_pow_mul`.
  * By my rough count, that half is about a quarter to a third of the 42% saved. The σ blocks were about 925 characters in the original and became 273 characters of lemmas plus short calls.
  * The rest was golfing and Mathlib knowledge: `positivity`, `omega` and `nlinarith` in place of hand arithmetic, `map_mul_of_coprime` in place of unfolding `IsMultiplicative`, `set` in place of `obtain`, and the `c₂…c₆` chain collapsed into one `rcases`.
  * No rule set captures that second half. It is what ImProver, ProofOptimizer and Proof-Refactor use LLMs for.
* **The testable claim:** *a mechanical have-normal form, plus lifting by closure size, plus anti-unification of `have` statements, recovers the lemmas a careful person would extract.* C1 gives a free gold set to measure that against (§6).
* **Two of the rules need changing before they're tested** (§2): the intro rule, and the size-ratio version of BALD.
* **The biggest risk is the base rate, not the engineering.** Repeated facts are rare in curated code: C1 found real ones in only 4 of 24 files. So the best corpus is uncurated proofs, especially AI-generated ones, where repetition and bloat are known to be high.

## 2. The rules, one at a time

### 2.1 Flat `have` chain ending in `show … by …`

This is M1a's normal form (SPEC §5.3), which already round-trips 99.6–99.7% of the Mathlib slice. The catch is where it runs. M1a works on elaborated terms, and those blow up: `Euclid` is 94,750 characters in normal form against 1,032 written, because `ring_nf` and `simp` print their certificates. **The new pipeline has to work at tactic level.**

* The candidate `have`s are the propositions a reader sees: existing `have`s, `calc` steps, results of `rw … at`, and intermediate goal states.
* Automation calls stay as opaque leaves, as the IR already intends (SPEC §5.2).

### 2.2 "No nested `have`s implies no `intro`s": not true

**Counterexamples from the cleaned file itself:**

```lean
have hk : k ≠ 0 := by
  intro hk
  rw [hk, pow_zero, one_mul] at hN
  exact Nat.not_even_iff_odd.mpr (hN ▸ hodd) h

have hmx : m ≠ x := by
  rintro rfl
  nlinarith [Nat.pos_of_ne_zero hx]
```

Neither proof has a nested `have`, and both need `intro`. The same goes for `intro s hs` inside `hdiv`.

**Why the claim fails.** Any goal of the form `¬P`, `a ≠ b`, `P → Q` or `∀ x, …` is a function type, so its proof is a `fun`, whichever tactic builds it. At term level, `have h : P := v; b` elaborates to `fun h => b` applied to `v` straight away, and `intro` builds a `fun` that is never applied. Forbidding the first says nothing about the second.

**The converse fails as well.** Binders hide inside `grind`, `omega`, `simp`, `rcases`, `obtain`, `induction` and term-mode `fun`. So "this proof needs an `intro`" has to be defined at one level, and the tactic-text and term levels give very different answers.

**What is true, and I think what you're reaching for:** the two rules together give a two-level shape. Binders live only at lemma level, and `have`s are binder-free steps in one fixed context. In compiler terms, that is **A-normal form plus lambda lifting** (Johnsson 1985). That's good news, because lambda lifting is mechanical and well understood.

**The bad news is also from compilers.** Lifting adds a parameter for every free variable, so lifting everything produces many lemmas, each used once, each carrying the proof's local hypotheses. Under your rule, `hk` becomes:

```lean
lemma hk_aux {N k x : ℕ} (hN : N = 2 ^ k * x) (hodd : Odd x) (h : Even N) : k ≠ 0
```

That is a single-use lemma about this proof, not about mathematics. Compilers learned to lift selectively for exactly this reason (Graf & Peyton Jones, *Selective lambda lifting*, 2019). It is also the failure Berlot-Attwell et al. found in LLM-built "libraries" (§5).

**Suggested replacement rule:** lift a `have` to a lemma when its *closure* is small and it pays. Concretely, after pruning the context to what the proof actually uses, the lifted statement mentions at most a few variables and hypotheses, and either it is used at least twice or it is deep (§2.3). Otherwise keep it as a `have`, with `intro` allowed for negations, or inline it.

`sigma_two_pow_mul` passes this test: its closure is `k`, `x` and `Odd x`, and it is used twice. `hk` fails it.

### 2.3 BALD as the rule for which subterms become `have`s

**"The type is much shorter than its proof" is a compression ratio, not logical depth.** It is closer to MDL. SPEC §5.10 defines BALD differently, as normalization work. Either is computable, but each breaks on one kind of step:

* **Measured on elaborated terms,** every `ring`, `simp` or `omega` step looks deep (the 94,750-character `Euclid`). Every arithmetic step would become a `have`.
* **Measured on tactic text,** `by grind` is 7 characters. The steps that are hardest to re-derive look the shallowest.

**A proxy I'd try instead: re-derivation cost.** Can `grind`, `omega` or `simp` close the proposition from the current context within a small budget?

* If yes, the step is shallow, so inline it, unless it is used several times.
* If no, it is worth naming.

This is close to Bennett's own intuition (time to regenerate from a short description), and it's cheap to measure.

**Use count still matters.** `hx : x ≠ 0 := hodd.pos.ne'` is shallow but used four times, and M1a's sharing rule already handles that.

### 2.4 Anti-unification of `have`s and their proofs

**The algorithms are cheap and mature.**

* First-order anti-unification goes back to Plotkin and Reynolds (1970).
* Higher-order pattern anti-unification runs in linear time (Baumgartner, Kutsia, Levy, Villaret, JAR 2017).
* Survey: Cerna & Kutsia, IJCAI 2023.
* babble (already in SPEC's references) does anti-unification over e-graphs.

**One detail makes your idea work better than "constants become lambdas":** when two proofs differ in a *subproof*, that hole becomes a **hypothesis** of the lemma. Worked on the original Euclid–Euler proof:

* `Euclid`'s σ step is `t r`, with `r : Coprime (2 ^ k) (mersenne (k + 1))`.
* `Euler`'s is `t (Coprime.pow_left k (… coprime_dvd_padicValNat …))`.
* Anti-unifying the propositions gives `σ (2 ^ k * ?y) = σ (2 ^ k) * σ ?y`, and anti-unifying the proofs gives `t ?h` with `?h : Coprime (2 ^ k) ?y`.
* The lemma is therefore `∀ y, Coprime (2 ^ k) y → σ (2 ^ k * y) = σ (2 ^ k) * σ y`. That's correct, and it's the core of `sigma_two_pow_mul`. My hand version used `Odd x`, which is a nicer hypothesis, but that's a choice of taste.

**Three problems, all visible in this one example:**

1. **Trivial generalizations.** The lemma above is just `isMultiplicative_sigma.map_mul_of_coprime` applied once. Anti-unifying one-step proofs rediscovers the lemma they applied. So a generalization is kept only if its proof chains at least two steps, and only if `exact?` can't close it with one existing lemma. `sigma_two_pow_mul` passes because it fuses multiplicativity with the geometric sum.
2. **Granularity.** That composite fact appears in neither original proof as a single proposition. It is two *adjacent* `calc` steps, in both `Euclid` and `Euler`. So candidates must include compositions of consecutive `calc`/`rw` steps over short windows. That is bounded, but it multiplies the number of candidates.
3. **Proofs of the same fact rarely line up.** The two copies of the σ step differ in tactic text, and the Archive proof proves the same steps with different lemmas.
   * M4a found that statement families are mostly look-alikes with different proofs.
   * C1's failures include about 54 groups of "different facts that look alike" and about 25 mirror images (left/right, row/column). Mirror images are not anti-unification instances at all.
   * So anti-unify the *statements*, then get the proof three ways, in order: (a) anti-unify the term proofs when that works; (b) generalize one instance's tactic script and re-run it; (c) automation. Record which way worked.

## 3. What the rules capture of the hand clean-up

| Part of the clean-up | Covered by the rules? |
|---|---|
| `sigma_two_pow` (identical block in both proofs; sharing plus lifting `k`) | yes |
| `sigma_two_pow_mul` (two adjacent steps, anti-unified, with a hypothesis) | yes, with the window and hypothesis-hole extensions in §2.4 |
| `sigma_mersenne_prime` (used once; named because it reads better) | only via the depth rule, uncertain |
| `positivity`, `omega`, `nlinarith` in place of hand arithmetic | no (golfing) |
| `map_mul_of_coprime` in place of unfolding `IsMultiplicative` | no (needs Mathlib search, e.g. `exact?`) |
| collapsing `c₂…c₆`, `set` in place of `obtain` | no (judgment) |

**The cleaned file would not itself pass the proposed rules.**

* `Euclid` is a `rw` chain with one `have`.
* `Euler` has a nested `have` (`h1` inside `hm1`) and three `have`s that use `intro`.

So the rules describe a *different* style from the one you liked. That's fine, but it's worth being clear-eyed: much of what made the result good was judgment and library knowledge.

## 4. Risks

1. **Base rate.** In curated code there is little to extract: M4a kept 0 general theorems on Mathlib, and C1 found real repeated facts in 4 of 24 files. Mitigation: aim at uncurated proofs, especially AI-generated ones. ProofOptimizer shrinks RL-prover outputs on miniF2F by 87%, so the bloat is there.
2. **Characters are the wrong objective.** The case study showed that MDL ranks the conceptual step below a plumbing block. Readability needs either a gold standard or a human judge. The C1 thread's lesson applies too: the metric must credit rewriting call sites around a new lemma.
3. **Lemma bloat.** Lifting creates single-use, context-heavy lemmas unless the closure rule (§2.2) is strict.
4. **Trivial or rediscovered lemmas** (§2.4, problem 1).
5. **Engineering cost at tactic level.** Rewriting tactic scripts around a new lemma, rather than terms, is the fragile part. Restating `rw` chains at the call sites may need automation to close small gaps, and that shades into golfing.

## 5. Prior art

**Closest to this idea:**

* **REFACTOR** (Zhou, Wu, Li, Grosse, ICLR 2024), [arXiv:2402.17032](https://arxiv.org/pdf/2402.17032). A graph neural network learns which subtrees of Metamath proofs to extract as theorems. It recovers the human-chosen theorem in 19.6% of unseen proofs and finds 1,923 new theorems. That's learned extraction rather than a rule, and it doesn't anti-unify.
* **Proof-Refactor** (Fu et al., 2026), [arXiv:2606.03743](https://arxiv.org/html/2606.03743). A Lean 4 agent built on Claude Code that extracts proof fragments into "scaffold" theorems, designs helper lemmas and repairs the proof. On PutnamBench its rubric score rises from 3.75 to 4.19 out of 5, but the gain turns negative (−0.55) without external model help.
* **AXLE** (Xin et al., June 2026), [arXiv:2606.26442](https://arxiv.org/html/2606.26442). Lean 4 utilities including `have2lemma` (lift a `have` into a top-level lemma), `simplify_theorems` (drop unused `have`s) and `merge`. That's the lifting step, off the shelf.
* **Lemmatization for stronger reasoning in large theories** (Kaliszyk, Urban, Vyskočil, FroCoS 2015). Extracts lemmas from HOL Light proof traces.

**LLM refactoring and golfing (the other half of the clean-up):**

* **ImProver** (Ahuja, Avigad, Tetali, Welleck, ICLR 2025), [arXiv:2410.04753](https://arxiv.org/html/2410.04753v1). Rewrites Mathlib proofs for length and readability, including a declarative style.
* **ProofOptimizer** (Gu et al., 2025), [arXiv:2510.15700](https://arxiv.org/abs/2510.15700). Shrinks proofs by 87% on miniF2F, 57% on PutnamBench and 49% on Seed-Prover's IMO 2025 proofs.
* **Verified Proof Refactoring with Codex and Qwen** (Milikic, Đurić, Kunčak, 2026), [arXiv:2611.31762](https://arxiv.org/html/2611.31762). Placed first in the open-source track of the Lean Refactor Arena.

**Anti-unification and generalization:**

* Plotkin and Reynolds (1970).
* Baumgartner, Kutsia, Levy, Villaret, *Higher-order pattern anti-unification in linear time* (JAR 2017).
* Cerna & Kutsia, *Anti-unification and generalization: a survey* (IJCAI 2023).
* babble (Cao et al., POPL 2023).
* Zhang, Blaauwbroek, Kaliszyk, Urban, *Learning proof transformations* (FroCoS 2023), [paper](https://ckaliszyk.github.io/d/23/lzlbckju-frocos23.pdf). Learns proof transformations in Coq from before/after pairs.
* TacMiner, [arXiv:2503.24036](https://arxiv.org/pdf/2503.24036). Discovers tactic libraries in Coq.

**Lemma discovery (conjecturing, not refactoring):**

* Hipster and the Chalmers line ([survey, CICM 2019](https://www.cse.chalmers.se/~jomoa/papers/LemmaSurveyCICM2019.pdf)).
* Lemmanaid (2025), [arXiv:2504.04942](https://arxiv.org/html/2504.04942v5).
* MathlibLemma (2026), [arXiv:2602.02561](https://arxiv.org/abs/2602.02561). Mines "folklore" lemmas for Mathlib, with 1,506 checked proofs.
* lfind (OOPSLA 2022), [paper](https://cseweb.ucsd.edu/~lerner/papers/lfind-oopsla2022.pdf).

**Warnings:**

* Berlot-Attwell, Rudzicz, Si, *Library Learning Doesn't: The Curious Case of the Single-Use "Library"* (2024), [arXiv:2410.20274](https://arxiv.org/html/2410.20274v1).
* *LLM Library Learning Fails: A LEGO-Prover Case Study* (2025), [arXiv:2504.03048](https://arxiv.org/html/2504.03048v1).
* Both find that the lemma libraries LLM provers learn are almost never reused.

**Proof refactoring, classic:** Whiteside, Aspinall, Dixon, Grov, *Towards formal proof script refactoring* (CICM 2011).

**What's new here.** I found no system that combines a tactic-level `have` normal form, closure-based lifting and statement anti-unification with hypothesis holes, and measures whether it recovers human-chosen lemmas. That combination is the contribution if it works.

## 6. Proposed experiment: E1, have-factoring

**The bar would be written into SPEC §8 and committed before anything runs, as for M4a and C1.** The rewriting would be purely mechanical: a Lean metaprogram plus scripts, with no LLM in the rewrite loop, so that it tests the mechanism and not Claude's golfing.

**Corpus:**

* the original Euclid–Euler proof;
* the 24 C1 files;
* optionally, 10 AI-generated proofs from a public prover output set, as an uncurated control.

### Stage A: census, time-boxed to one working session

For each file:

1. Collect candidate propositions from the `InfoTree`: existing `have`s, `calc` steps, compositions of up to 3 adjacent `calc`/`rw` steps, and `rw … at` results.
2. Anti-unify them pairwise within the file, with Prop-typed holes becoming hypotheses.
3. Count the non-trivial generalizations: at least 2 instances, a proof of at least 2 steps, and not closed by `exact?` with one existing lemma.
4. Separately, count the `have`s the intro rule would lift, and the closure size of each.

**Stop rule:** stop if the census misses the σ lemma on Euclid–Euler, or if it finds a non-trivial candidate in fewer than 6 of the 24 C1 files.

### Stage B: prototype, time-boxed to three working sessions

The pipeline:

1. Flatten to the `have`/`show` shape.
2. Lift `have`s by the closure rule (§2.2).
3. Extract the anti-unified lemmas, and prove each one by the three routes in §2.4, recording which route worked.
4. Rewrite the call sites.
5. Inline shallow, single-use `have`s using the re-derivation test (§2.3).

### Bar

* **Gate:** 100% of rewritten files compile, also in CI, and every original statement is unchanged (checked by `rfl`, as in `Check.lean`).
* **Recovery (required for PASS):** on Euclid–Euler, the pipeline produces `σ (2 ^ k) = mersenne (k + 1)`. It also produces `σ (2 ^ k * y) = mersenne (k + 1) * σ y`, under any sufficient hypothesis.
* **Recall against C1:** the pipeline rediscovers at least 50% of the C1 lemmas classed as real mathematics, counting equivalence up to the form of the hypotheses. Under 25% is a FAIL.
* **Precision:** in a blind review by Lucas, at least 50% of extracted lemmas are "would keep". Under 25% is a FAIL.
* **Single use:** at most 50% of extracted lemmas are used only once.
* **Size guard:** no file grows by more than 5%. Size is not a pass criterion.
* **Outcome:** PASS if all of the above hold. FAIL if recovery fails, or if recall or precision is under 25%. Otherwise INCONCLUSIVE.

**If E1 passes,** the natural next step is a hybrid: the mechanical core proposes lemmas and the file's shape, and an LLM does the golfing around them. That gets at the other half of the clean-up. It should be compared against an LLM-only baseline such as ImProver or Proof-Refactor on the same files.

**Practical note:** this container has no Lean toolchain installed. Stage A needs `elan` and `lake exe cache get`, and both hosts are on the network allowlist.
