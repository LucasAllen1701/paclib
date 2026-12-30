# Lean into English

`scripts/english/run.py` turns the statements and proofs of paclib into English (project owner, 2026-12-28). The same Lean always gives the same
English: Lean reads the file, and a list of phrases says what each definition is called. No language model has a part in it.

The style is the project owner's. On 2026-12-29 the owner rewrote three proofs by hand, and since 2026-12-30 the tool writes that way (section 3). A definition without a
phrase stays in Lean.

```sh
lake build Lemmas paclib
python3 scripts/english/run.py --out /tmp/card.md Paclib/Data/Finset/Card.lean      # a file or a folder
python3 scripts/english/run.py --out /tmp/one.md Nat.clog_two                       # one result
python3 scripts/english/run.py --statements --out /tmp/all.md                       # every statement of paclib, in a few seconds
```

With the proofs, all of paclib takes about two minutes with `--jobs 9`. Below each proof there is a list of what its lemmas say. The [graph](graph.md) can show the
English of a result when you pick it.

## 1. Examples

These are as the tool wrote them. The first three are the ones that the project owner rewrote by hand.

### `Finset.card_filter_not_le_card_filter`

```lean
theorem Finset.card_filter_not_le_card_filter {α : Type*} {s : Finset α} {f : α → α} {p : α → Prop} [DecidablePred p]
    (hf : ∀ x ∈ s, f (f x) = x) (hfs : ∀ x ∈ s, f x ∈ s) (hp : ∀ x ∈ s, p x ∨ p (f x)) :
    #{x ∈ s | ¬p x} ≤ #{x ∈ s | p x} := by
  have h_mapsTo : Set.MapsTo f {x ∈ s | ¬p x} {x ∈ s | p x} := by grind [Set.MapsTo]
  have h_injOn : Set.InjOn f {x ∈ s | ¬p x} := by grind [Set.InjOn]
  show #{x ∈ s | ¬p x} ≤ #{x ∈ s | p x}
  exact card_le_card_of_injOn f (by simpa using h_mapsTo) (by simpa using h_injOn)
```

Let <i>α</i> be a set, let <i>s</i> be a finite subset of <i>α</i>, let <i>f</i> be a function from <i>α</i> to <i>α</i>, and let <i>p</i> be a property of elements of <i>α</i>. Suppose that for every <i>x</i> ∈ <i>s</i>, <i>f</i>(<i>f</i>(<i>x</i>)) = <i>x</i>, for every <i>x</i> ∈ <i>s</i>, <i>f</i>(<i>x</i>) ∈ <i>s</i>, for every <i>x</i> ∈ <i>s</i>, <i>p</i>(<i>x</i>) or <i>p</i>(<i>f</i>(<i>x</i>)). Then \|{<i>x</i> ∈ <i>s</i> \| not <i>p</i>(<i>x</i>)}\| ≤ \|{<i>x</i> ∈ <i>s</i> \| <i>p</i>(<i>x</i>)}\|.

**Proof.**

Since for all <i>x</i> ∈ <i>s</i>, we have <i>p</i>(<i>x</i>) or <i>p</i>(<i>f</i>(<i>x</i>)), and <i>f</i>(<i>x</i>) ∈ <i>s</i>, we have <i>f</i> maps {<i>x</i> ∈ <i>s</i> \| not <i>p</i>(<i>x</i>)} into {<i>x</i> ∈ <i>s</i> \| <i>p</i>(<i>x</i>)}.

Since for all <i>x</i> ∈ <i>s</i>, we have <i>f</i>(<i>f</i>(<i>x</i>)) = <i>x</i>, we have <i>f</i> is injective on {<i>x</i> ∈ <i>s</i> \| not <i>p</i>(<i>x</i>)}.

It remains to show that \|{<i>x</i> ∈ <i>s</i> \| not <i>p</i>(<i>x</i>)}\| ≤ \|{<i>x</i> ∈ <i>s</i> \| <i>p</i>(<i>x</i>)}\|, but this follows from theorem `Finset.card_le_card_of_injOn`, since <i>f</i> maps {<i>x</i> ∈ <i>s</i> \| not <i>p</i>(<i>x</i>)} into {<i>x</i> ∈ <i>s</i> \| <i>p</i>(<i>x</i>)} and <i>f</i> is injective on {<i>x</i> ∈ <i>s</i> \| not <i>p</i>(<i>x</i>)}.

### `Nat.add_one_pow_le_pow_self_mul_two_pow`

```lean
theorem Nat.add_one_pow_le_pow_self_mul_two_pow (n k : ℕ) :
    (n + 1) ^ k ≤ k ^ k * 2 ^ n := by
  have h_add_one_pow_zero_le : (n + 1) ^ 0 ≤ 0 ^ 0 * 2 ^ n := by
    simpa using Nat.one_le_two_pow
  show (n + 1) ^ k ≤ k ^ k * 2 ^ n
  obtain rfl | pos := k.eq_zero_or_pos
  · exact h_add_one_pow_zero_le
  calc (n + 1) ^ k ≤ (k * (n / k + 1)) ^ k := Nat.pow_le_pow_left (Nat.lt_mul_div_succ n pos) k
    _ ≤ (k * 2 ^ (n / k)) ^ k := by
      gcongr
      exact Nat.lt_two_pow_self
    _ = k ^ k * 2 ^ (n / k * k) := by ring
    _ ≤ k ^ k * 2 ^ n :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right two_pos (n.div_mul_le_self k))
```

Let <i>n</i> and <i>k</i> be natural numbers. Then (<i>n</i> + 1)<sup><i>k</i></sup> ≤ <i>k</i><sup><i>k</i></sup> · 2<sup><i>n</i></sup>.

**Proof.**

If <i>k</i> = 0, then since 1 ≤ 2<sup><i>n</i></sup> (theorem `Nat.one_le_two_pow`), we have (<i>n</i> + 1)<sup>0</sup> ≤ 0<sup>0</sup> · 2<sup><i>n</i></sup>.

If <i>k</i> &gt; 0, then we have

```text
(n + 1)^k ≤ (k · (⌊n/k⌋ + 1))^k              (since n + 1 ≤ k · (⌊n/k⌋ + 1))
          ≤ (k · 2^⌊n/k⌋)^k                      (since ⌊n/k⌋ + 1 ≤ 2^⌊n/k⌋)
          = k^k · 2^(⌊n/k⌋ · k)
          ≤ k^k · 2^n.                                 (since ⌊n/k⌋ · k ≤ n)
```

### `isLocalRing_iff_exists_isMaximal`

```lean
theorem isLocalRing_iff_exists_isMaximal {R : Type*} [CommSemiring R] :
    IsLocalRing R ↔ ∃ m : Ideal R, m.IsMaximal ∧ ∀ x ∉ m, IsUnit x := by
  have h_exists (_ : IsLocalRing R) : ∃ m : Ideal R, m.IsMaximal ∧ ∀ x ∉ m, IsUnit x :=
    ⟨IsLocalRing.maximalIdeal R, inferInstance, fun _ => IsLocalRing.notMem_maximalIdeal.1⟩
  have h_mem (m : Ideal R) (h : ∀ x ∉ m, IsUnit x) (x : R) (hx : x ∈ nonunits R) : x ∈ m :=
    not_not.1 (mt (h x) hx)
  have h_nonunits (m : Ideal R) (hm : m.IsMaximal) (h : ∀ x ∉ m, IsUnit x) (a b : R) (ha : a ∈ nonunits R) (hb : b ∈ nonunits R) :
      a + b ∈ nonunits R := fun hu =>
    hm.ne_top (m.eq_top_of_isUnit_mem (m.add_mem (h_mem m h a ha) (h_mem m h b hb)) hu)
  have h_isLocalRing (m : Ideal R) (hm : m.IsMaximal) (h : ∀ x ∉ m, IsUnit x) : IsLocalRing R :=
    @IsLocalRing.of_nonunits_add R _ (Ideal.IsMaximal.nontrivial hm) (h_nonunits m hm h)
  show IsLocalRing R ↔ ∃ m : Ideal R, m.IsMaximal ∧ ∀ x ∉ m, IsUnit x
  exact ⟨h_exists, fun ⟨m, hm, h⟩ => h_isLocalRing m hm h⟩
```

Let <i>R</i> be a commutative semiring. Then <i>R</i> is local if and only if there is an ideal <i>m</i> of <i>R</i> such that <i>m</i> is maximal and for every <i>x</i> ∉ <i>m</i>, <i>x</i> is invertible.

**Proof.**

If <i>R</i> is local, then there is an ideal <i>m</i> of <i>R</i> such that <i>m</i> is maximal and for all <i>x</i> ∉ <i>m</i>, <i>x</i> is invertible. Take the maximal ideal of <i>R</i>. By theorem `IsLocalRing.notMem_maximalIdeal`, this has the required properties.

For the other direction, let <i>m</i> be a maximal ideal of <i>R</i> such that for all <i>x</i> ∉ <i>m</i>, <i>x</i> is invertible. Since for all <i>x</i> ∉ <i>m</i>, we have <i>x</i> is invertible, for all <i>x</i> ∈ <i>R</i> such that <i>x</i> is not invertible, we have <i>x</i> ∈ <i>m</i>.

Therefore, since <i>m</i> is maximal, by theorems `Ideal.IsMaximal.ne_top`, `Ideal.eq_top_of_isUnit_mem` and `Ideal.add_mem`, for all <i>a</i>, <i>b</i> ∈ <i>R</i> such that <i>a</i> and <i>b</i> are not invertible, we have <i>a</i> + <i>b</i> is not invertible.

Therefore, since <i>m</i> is maximal, by theorems `IsLocalRing.of_nonunits_add` and `Ideal.IsMaximal.nontrivial`, we have <i>R</i> is local, as required.

### `exists_isCompl_finset_sup_of_isAtom`

```lean
theorem exists_isCompl_finset_sup_of_isAtom {α : Type*} [Lattice α] [BoundedOrder α] [IsModularLattice α] {ι : Type*} {s : Finset ι} {N : ι → α}
    (hN : ∀ i ∈ s, IsAtom (N i)) (htop : s.sup N = ⊤) (x : α) :
    ∃ t ⊆ s, IsCompl x (t.sup N) := by
  classical
  have h_disjoint_insert {t : Finset ι} {j : ι} (hj : j ∈ s) (ht : Disjoint x (t.sup N)) (hjt : ¬N j ≤ x ⊔ t.sup N) :
      Disjoint x ((insert j t).sup N) := by
    rw [Finset.sup_insert, sup_comm]
    exact ht.disjoint_sup_right_of_disjoint_sup_left ((hN j hj).not_le_iff_disjoint.1 hjt).symm
  have h_card_lt {t : Finset ι} {j : ι} (hj : ¬N j ≤ x ⊔ t.sup N) : t.card < (insert j t).card :=
    Finset.card_lt_card (Finset.ssubset_insert fun h => hj (le_sup_of_le_right (Finset.le_sup h)))
  have h_le {t : Finset ι} (hts : t ⊆ s) (ht : Disjoint x (t.sup N)) (hmax : ∀ u ⊆ s, Disjoint x (u.sup N) → u.card ≤ t.card)
      (j : ι) (hj : j ∈ s) : N j ≤ x ⊔ t.sup N := by
    by_contra hjt
    exact (h_card_lt hjt).not_ge (hmax _ (Finset.insert_subset hj hts) (h_disjoint_insert hj ht hjt))
  have h_isCompl {t : Finset ι} (hts : t ⊆ s) (ht : Disjoint x (t.sup N)) (hmax : ∀ u ⊆ s, Disjoint x (u.sup N) → u.card ≤ t.card) :
      IsCompl x (t.sup N) :=
    ⟨ht, codisjoint_iff.2 (top_le_iff.1 (htop.ge.trans (Finset.sup_le (h_le hts ht hmax))))⟩
  have h_exists_max : ∃ t ⊆ s, Disjoint x (t.sup N) ∧ ∀ u ⊆ s, Disjoint x (u.sup N) → u.card ≤ t.card := by
    simpa [and_assoc] using (s.powerset.filter fun t : Finset ι => Disjoint x (t.sup N)).exists_max_image Finset.card ⟨∅, by simp⟩
  show ∃ t ⊆ s, IsCompl x (t.sup N)
  obtain ⟨t, hts, ht, hmax⟩ := h_exists_max
  exact ⟨t, hts, h_isCompl hts ht hmax⟩
```

Let <i>α</i> be a modular lattice that has a least and a greatest element, let <i>ι</i> be a set, let <i>s</i> be a finite subset of <i>ι</i>, let <i>N</i> be a function from <i>ι</i> to <i>α</i>, and let <i>x</i> ∈ <i>α</i>. Suppose that max<sub><i>i</i> ∈ <i>s</i></sub> <i>N</i>(<i>i</i>) = ⊤, and for every <i>i</i> ∈ <i>s</i>, <i>N</i>(<i>i</i>) is an atom. Then there is a finite subset <i>t</i> ⊆ <i>s</i> of <i>ι</i> such that <i>x</i> and max<sub><i>i</i> ∈ <i>t</i></sub> <i>N</i>(<i>i</i>) are complements of each other.

**Proof.**

By theorem `Finset.exists_max_image`, there is a finite subset <i>t</i> ⊆ <i>s</i> of <i>ι</i> such that <i>x</i> and max<sub><i>i</i> ∈ <i>t</i></sub> <i>N</i>(<i>i</i>) are disjoint and for every finite subset <i>u</i> ⊆ <i>s</i> of <i>ι</i> such that <i>x</i> and max<sub><i>i</i> ∈ <i>u</i></sub> <i>N</i>(<i>i</i>) are disjoint, \|<i>u</i>\| ≤ \|<i>t</i>\| (1).

We show that for all <i>j</i> ∈ <i>s</i> with <i>N</i>(<i>j</i>) ≰ <i>x</i> ⊔ max<sub><i>i</i> ∈ <i>t</i></sub> <i>N</i>(<i>i</i>), <i>x</i> and max<sub><i>i</i> ∈ {<i>j</i>} ∪ <i>t</i></sub> <i>N</i>(<i>i</i>) are disjoint (2). By theorems `Finset.sup_insert` and `sup_comm`, it is enough to show that <i>x</i> and max<sub><i>i</i> ∈ <i>t</i></sub> <i>N</i>(<i>i</i>) ⊔ <i>N</i>(<i>j</i>) are disjoint, which follows from theorems `Disjoint.disjoint_sup_right_of_disjoint_sup_left`, `Disjoint.symm` and `IsAtom.not_le_iff_disjoint`, since <i>x</i> and max<sub><i>i</i> ∈ <i>t</i></sub> <i>N</i>(<i>i</i>) are disjoint, <i>j</i> ∈ <i>s</i>, <i>N</i>(<i>j</i>) ≰ <i>x</i> ⊔ max<sub><i>i</i> ∈ <i>t</i></sub> <i>N</i>(<i>i</i>), and for all <i>i</i> ∈ <i>s</i>, we have <i>N</i>(<i>i</i>) is an atom.

By theorems `Finset.ssubset_insert`, `le_sup_of_le_right` and `Finset.le_sup`, for all <i>j</i> ∈ <i>ι</i> with <i>N</i>(<i>j</i>) ≰ <i>x</i> ⊔ max<sub><i>i</i> ∈ <i>t</i></sub> <i>N</i>(<i>i</i>), we have \|<i>t</i>\| &lt; \|{<i>j</i>} ∪ <i>t</i>\| (3).

We show that for all <i>j</i> ∈ <i>s</i>, <i>N</i>(<i>j</i>) ≤ <i>x</i> ⊔ max<sub><i>i</i> ∈ <i>t</i></sub> <i>N</i>(<i>i</i>). Suppose, to get a contradiction, that <i>N</i>(<i>j</i>) ≰ <i>x</i> ⊔ max<sub><i>i</i> ∈ <i>t</i></sub> <i>N</i>(<i>i</i>). Then since <i>j</i> ∈ <i>s</i> and <i>t</i> ⊆ <i>s</i>, by (3), (1), (2) and theorems `not_le_of_gt` and `Finset.insert_subset`, there is a contradiction.

Since <i>x</i> and max<sub><i>i</i> ∈ <i>t</i></sub> <i>N</i>(<i>i</i>) are disjoint, max<sub><i>i</i> ∈ <i>s</i></sub> <i>N</i>(<i>i</i>) = ⊤, and for all <i>j</i> ∈ <i>s</i>, we have <i>N</i>(<i>j</i>) ≤ <i>x</i> ⊔ max<sub><i>i</i> ∈ <i>t</i></sub> <i>N</i>(<i>i</i>), by theorems `codisjoint_iff`, `top_le_iff`, `ge_of_eq` and `Finset.sup_le`, we have <i>x</i> and max<sub><i>i</i> ∈ <i>t</i></sub> <i>N</i>(<i>i</i>) are complements of each other.

Take <i>t</i>. Since <i>t</i> ⊆ <i>s</i> and <i>x</i> and max<sub><i>i</i> ∈ <i>t</i></sub> <i>N</i>(<i>i</i>) are complements of each other, this has the required properties.

## 2. How much of paclib it covers (2026-12-30)

| | |
|---|---|
| Definitions and results with a statement in English | 1,249 of 1,249 |
| Theorems with a proof in English | 1,210 of 1,210 |
| Calculations with the relations below each other | 24 |
| Definitions with a phrase | about 1,425, most of them from Mathlib |
| Definitions that come up in paclib and have no phrase | 63 |
| Places in proofs that stay in Lean | 2 (`choose!` and `by_cases!`) |

That the tool wrote something does not mean that it reads well. Claude read about 60 proofs next to their Lean for this version and corrected what was wrong. Nobody has
read all of them.

## 3. The style

From the project owner's three rewrites:

- **Statements.** One sentence has all variables, "Let … , and let …", and one has all hypotheses, "Suppose that …". Hypotheses have no names. Equations and inequalities stay
  symbols, unless one side is made of words.
- **The reason comes first**: "Since *a* < *b*, by theorem `foo`, we have *a* ≤ *c*." If the last sentence said the reason, it is "Therefore, we have …".
- **No steps and no tactics.** The text does not say "step 2", "by simplification" or "by an automatic search".
- **Facts are said again.** Only a long one gets a number, where it first comes up, and is "(1)" after that.
- **A step is said where it is used.** If only one case uses it, it is in that case. If a proof ends with `exact h_step a b`, the proof of `h_step` is the end of the proof, and
  its variables have the names that they have there. The variables of a step that always stand for the same thing are not introduced again.
- **Cases** start with "If *k* = 0, then …". The second direction of an "if and only if" starts with "For the other direction" and ends with "as required".
- **Calculations** have their relations below each other. The notes, "(since *a* ≤ *b*)" and "(by theorem `foo`)", are at the right side of the page. If one of them would come close to
  the formulas, all of them go into the sentence above the calculation. A line has 76 characters for this.
- **Division** of natural numbers is ⌊*n*/*k*⌋.
- **A rule of monotonicity** such as `Nat.pow_le_pow_left` is not named. The fact that it is used for is said: "since *n* + 1 ≤ *k* · (⌊*n*/*k*⌋ + 1)".
- **What is left out**: conditions that say nothing about the mathematics, such as `DecidableEq α`, and lemmas that only put facts together, such as `And.left` and `le_trans`.
- **A type is called a set**, as in most mathematics. "Let *α* be a set" is `α : Type*`.

For tactics that look for facts themselves, such as `omega` and `grind`, the facts in the text are those that the finished proof uses.

### What needs judgement

The tool cannot do these, and they are for a later skill that writes proofs. That skill can start from the text of the tool, which has every step.

- Leave out a step that is obvious to the reader, or join several into one. In `isLocalRing_iff_exists_isMaximal` the owner left out that every *x* that is not invertible is in *m*.
- Prove a general fact for the elements at hand: "if *a* and *b* are not invertible, then they lie in *m*", in place of "for all *a* and *b* …".
- Say the main idea first, and which steps are the important ones.
- Choose which facts are worth saying, and which theorems are worth their name.
- Say what an object is for when it is introduced, and choose better names for variables.
- Put a long formula with words in it another way, or give it a name.

## 4. How it works

| | |
|---|---|
| `Paclib/Tactic/English/phrases.txt` | What each definition is called: `Finset.card s := $\|{s}\|$`. `Phrases.lean` next to it explains the format |
| `Paclib/Tactic/English/Render.lean` | Objects, types and propositions |
| `Paclib/Tactic/English/Statement.lean` | Statements of theorems, definitions, structures and inductive types |
| `Paclib/Tactic/English/Sentence.lean` | The sentences of a proof: "Since …, by theorem …, we have …", cases and calculations |
| `Paclib/Tactic/English/Reason.lean` | What a term or a tactic is based on |
| `Paclib/Tactic/English/Place.lean` | What is new at a place of a proof, and which case a step belongs to |
| `Paclib/Tactic/English/Proof.lean` | Goes through a proof and puts it together |
| `scripts/english/run.py`, `scripts/english/text.py` | What to translate, and the result as Markdown or HTML |

It does not read the text of a statement but the expression that Lean made from it, so it knows the type of everything. For a proof it follows the tactics, and looks up in
Lean what is known and what is left to show before and after each one. It goes through each proof three times: first to see which steps the tactics found themselves, then to see
which long facts come up again and need a number, and then to write it.

**A new phrase.** `run.py` ends with the definitions that have none. Add a line for each to `phrases.txt`, and run `python3 scripts/english/run.py --check-phrases`,
which looks for names and arguments that Lean does not know.

**Checked.** `python3 scripts/english/test.py` compares small examples with `scripts/english/expected.md`, and CI runs both. `run.py` also
lists the proofs that refer to a number that no fact has, or that two facts have, and paclib has none (2026-12-30).

## 5. Limits

- **A phrase can be wrong**, and nothing checks that but a reader. The Lean statement is the one that counts.
- A long formula with words in it is hard to read: "(the function that equals *f* at each *x* with *x* < *i*, and is 0 elsewhere)(*j*)".
- "The claim follows directly" is all that it says where a tactic such as `simp` finished without a lemma or a fact.
- ⌊*a*/*b*⌋ for integers is only right for *b* > 0. For a negative *b*, Lean rounds so that the remainder is not negative.
- A calculation is written line by line where it is a tactic or the whole proof of a step. Where it is part of a longer term, only what it uses is said.
- `t <;> s` with a longer `s` is written as "In each case", and the text does not say which part is for which case (`iSupIndep.sumElim`).
- The tool knows H-form best. Proofs in another style work, but some tactics that paclib does not use have no words yet, and stay in Lean.
