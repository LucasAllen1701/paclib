# Lean into English

`scripts/english/run.py` turns the statements and proofs of paclib into English (project owner, 2026-12-28). The same Lean always gives the same
English: Lean reads the file, and a list of phrases says what each definition is called. No language model has a part in it.

The style is the project owner's. On 2026-12-29 and 2026-12-30 the owner rewrote five proofs by hand, and the tool writes that way (section 3). A definition without a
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

These are as the tool wrote them. They are the ones that the project owner rewrote by hand.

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

Let <i>α</i> be a set, let <i>s</i> be a finite subset of <i>α</i>, let <i>f</i> be a function from <i>α</i> to <i>α</i>, and let <i>p</i> be a property of elements of <i>α</i>. Suppose that for every <i>x</i> ∈ <i>s</i>, <i>f</i>(<i>f</i>(<i>x</i>)) = <i>x</i>, for every <i>x</i> ∈ <i>s</i>, <i>f</i>(<i>x</i>) ∈ <i>s</i>, and for every <i>x</i> ∈ <i>s</i>, <i>p</i>(<i>x</i>) or <i>p</i>(<i>f</i>(<i>x</i>)). Then \|{<i>x</i> ∈ <i>s</i> \| not <i>p</i>(<i>x</i>)}\| ≤ \|{<i>x</i> ∈ <i>s</i> \| <i>p</i>(<i>x</i>)}\|.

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

### `Fin.coe_finRotate_pow`

```lean
theorem Fin.coe_finRotate_pow {n : ℕ} (k : ℕ) (c : Fin n) :
    ((finRotate n ^ k) c : ℕ) = (c + k) % n := by
  have h_zero : ((finRotate n ^ 0) c : ℕ) = (c + 0) % n := by
    simp [Nat.mod_eq_of_lt c.isLt]
  have h_neZero : NeZero n := ⟨Nat.pos_iff_ne_zero.mp c.pos⟩
  have h_succ : ∀ (k : ℕ), ↑((finRotate n ^ k) c) = (↑c + k) % n → ↑((finRotate n ^ (k + 1)) c) = (↑c + (k + 1)) % n := by
    intro k ih
    rw [pow_succ', Equiv.Perm.mul_apply, finRotate_apply, val_add, ih, val_one',
      ← Nat.add_mod, ← add_assoc]
  show ((finRotate n ^ k) c : ℕ) = (c + k) % n
  induction k with
  | zero => exact h_zero
  | succ k ih => exact h_succ k ih
```

Let <i>n</i> and <i>k</i> be natural numbers, and let <i>c</i> be an element of {0, …, <i>n</i> − 1}. Then

> (`finRotate` <i>n</i>)<sup><i>k</i></sup>(<i>c</i>) = (<i>c</i> + <i>k</i>) mod <i>n</i>,

where `finRotate` <i>n</i> is the rotation of {0, …, <i>n</i> − 1} by one place.

**Proof.**

By theorems `Nat.pos_iff_ne_zero` and `Fin.pos`, we have <i>n</i> ≠ 0.

It remains to show that (`finRotate` <i>n</i>)<sup><i>k</i></sup>(<i>c</i>) = (<i>c</i> + <i>k</i>) mod <i>n</i>. We use induction on <i>k</i>.

For the base case, by theorem `Nat.mod_eq_of_lt`, we have

> (`finRotate` <i>n</i>)<sup>0</sup>(<i>c</i>) = (<i>c</i> + 0) mod <i>n</i>.

For the induction step, let <i>k</i> be a natural number such that

> (`finRotate` <i>n</i>)<sup><i>k</i></sup>(<i>c</i>) = (<i>c</i> + <i>k</i>) mod <i>n</i>.

Then we have

```text
(finRotate n)^(k + 1)(c)
  = (finRotate n)((finRotate n)^k(c))              (by Equiv.Perm.mul_apply)
  = ((finRotate n)^k(c) + 1) mod n         (by finRotate_apply, Fin.val_add)
  = ((c + k) mod n + 1) mod n                  (by the induction hypothesis)
  = ((c + k) mod n + 1 mod n) mod n                        (by Fin.val_one')
  = (c + k + 1) mod n                                       (by Nat.add_mod)
  = (c + (k + 1)) mod n,
```

as required.

### `MonoidHom.relIndex_range_norm_ne_zero`

```lean
theorem MonoidHom.relIndex_range_norm_ne_zero [Group.FG M] (hn : n ≠ 0) (hd : ∀ x, d x = σ x / x)
    (hN : ∀ x, N x = ∏ i ∈ Finset.range n, σ^[i] x) : N.range.relIndex d.ker ≠ 0 := by
  have h_eq (x : M) (hx : x ∈ d.ker) : σ x = x := div_eq_one.1 ((hd x).symm.trans hx)
  have h_norm (x : M) (hx : x ∈ d.ker) : N x = x ^ n := by simp [hN, Function.iterate_fixed (h_eq x hx)]
  have h_fg : d.ker.FG := Subgroup.fg_of_commGroup d.ker
  have h_pow_mem (x : M) (hx : x ∈ d.ker) : x ^ n ∈ N.range := ⟨x, h_norm x hx⟩
  show N.range.relIndex d.ker ≠ 0
  exact Subgroup.relIndex_ne_zero_of_pow_mem h_fg hn h_pow_mem
```

Let <i>M</i> be an abelian group that is finitely generated, let <i>σ</i>, <i>d</i> and <i>N</i> be homomorphisms from <i>M</i> to <i>M</i>, and let <i>n</i> be a natural number. Suppose that <i>n</i> ≠ 0, for every <i>x</i> ∈ <i>M</i>, <i>d</i>(<i>x</i>) = <i>σ</i>(<i>x</i>)/<i>x</i>, and for every <i>x</i> ∈ <i>M</i>,

> <i>N</i>(<i>x</i>) = ∏<sub><i>i</i> = 0</sub><sup><i>n</i> − 1</sup> <i>σ</i><sup><i>i</i></sup>(<i>x</i>).

Then im(<i>N</i>) ∩ ker(<i>d</i>) has finite index in ker(<i>d</i>).

**Proof.**

Since for all <i>x</i> ∈ <i>M</i>, we have <i>d</i>(<i>x</i>) = <i>σ</i>(<i>x</i>)/<i>x</i>, by theorem `div_eq_one`, for all <i>x</i> ∈ ker(<i>d</i>), we have <i>σ</i>(<i>x</i>) = <i>x</i>.

Therefore, since for all <i>x</i> ∈ <i>M</i>, we have

> <i>N</i>(<i>x</i>) = ∏<sub><i>i</i> = 0</sub><sup><i>n</i> − 1</sup> <i>σ</i><sup><i>i</i></sup>(<i>x</i>),

by theorem `Function.iterate_fixed`, for all <i>x</i> ∈ ker(<i>d</i>), we have <i>N</i>(<i>x</i>) = <i>x</i><sup><i>n</i></sup>. It follows that for all <i>x</i> ∈ ker(<i>d</i>), we have <i>x</i><sup><i>n</i></sup> ∈ im(<i>N</i>).

It remains to show that im(<i>N</i>) ∩ ker(<i>d</i>) has finite index in ker(<i>d</i>), but this follows from theorem `Subgroup.relIndex_ne_zero_of_pow_mem`, since ker(<i>d</i>) is finitely generated (by theorem `Subgroup.fg_of_commGroup`, since <i>M</i> is finitely generated), <i>n</i> ≠ 0, and for all <i>x</i> ∈ ker(<i>d</i>), we have <i>x</i><sup><i>n</i></sup> ∈ im(<i>N</i>).

## 2. How much of paclib it covers (2026-12-30)

| | |
|---|---|
| Definitions and results with a statement in English | 1,291 of 1,291 |
| Theorems with a proof in English | 1,249 of 1,249 |
| Calculations with the relations below each other | 335 |
| Definitions with a phrase | about 1,470, most of them from Mathlib |
| Definitions that come up in paclib and have no phrase | 66 |
| Places in proofs that stay in Lean | 2 (`choose!` and `by_cases!`) |

That the tool wrote something does not mean that it reads well. Claude has read about 120 proofs next to their Lean and corrected what was wrong. Nobody has
read all of them.

## 3. The style

From the project owner's rewrites:

- **Statements.** One sentence has all variables, "Let … , and let …", and one has all hypotheses, "Suppose that …", with "and" before the
  last. Hypotheses have no names. Equations and inequalities stay symbols, unless one side is made of words.
- **Formulas have only symbols in them.** Where the phrase for a definition would put words inside a formula, its Lean name is there, as in (`finRotate` *n*)<sup>*k*</sup>(*c*), and the
  text says once what it stands for: "where `finRotate` *n* is the rotation of {0, …, *n* − 1} by one place".
- **Long formulas have their own line**: from 30 characters, and from 50 where the text only repeats what is to be shown. `LONG` in `scripts/english/text.py` has the number.
- **The reason comes first**: "Since *a* < *b*, by theorem `foo`, we have *a* ≤ *c*." If the last sentence said the reason, it is "Therefore, by theorem `foo`, we have …", and if that is the only
  reason, "It follows that …" in the same paragraph.
- **No steps and no tactics.** The text does not say "step 2", "by simplification" or "by an automatic search".
- **Facts are said again.** Only a long one gets a number, where it first comes up, and is "(1)" after that.
- **A step is said where it is used.** If only one case uses it, it is in that case. If a proof ends with `exact h_step a b`, the proof of `h_step` is the end of the proof, and
  its variables have the names that they have there. A step that uses the one before it follows it directly, even if the Lean has another step between them. A short step that has
  nothing to do with the others and that only the last sentence uses is said there, with its theorem. The variables of a step that always stand for the same thing are not introduced again.
- **Cases** start with "If *k* = 0, then …". The second direction of an "if and only if" starts with "For the other direction". That direction and the last case
  of an induction end with "as required", which is only said at the end of a proof, a case or a direction.
- **Calculations** have their relations below each other. The notes, "(since *a* ≤ *b*)" and "(by `foo`)", are at the right side of the page. If one of them would come close to
  the formulas, all of them go into the sentence above the calculation. A line has 76 characters for this.
- **A sequence of rewrites is a calculation** with a line for each `rw` rule that changes the formula. What a rule changes on the right side comes at the end, the other way round.
  Rules of algebra such as `add_assoc` have no line of their own unless they come last. The induction hypothesis is "by the induction hypothesis".
- **Zero for infinite.** Lean says that an infinite index is 0, and the same for `Nat.card`, `Set.ncard` and `orderOf`. "`H.index ≠ 0`" is "*H* has finite index", and "`Nat.card α = 0`" is
  "*α* is empty or infinite".
- **What a lemma needs of its objects**, such as that *M* is finitely generated, is said where the lemma has no other facts: "Since *M* is finitely generated, by theorem `foo`, …".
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
- Give a short symbol to a long name that comes up often, and choose whether a formula that is close to the limit has its own line.
- Add a step in between that helps the reader: *σ*<sup>0</sup>(*c*) = *c* = (*c* + 0) mod *n*, where the Lean has one step.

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
Lean what is known and what is left to show before and after each one. It goes through each proof several times: first to see which steps the tactics found themselves, then to see
which long facts come up again and need a number, and which definitions are in formulas by their Lean name, and then to write it.

**Names for other programs.** Each name of a definition or theorem is marked in the output, with its full name, so that a page can show what it says, link to it, or write a
symbol or a number in its place. In HTML it is `<code data-name="List.map">map</code>`. In the JSON it is `map` and then `List.map`, between the characters 2 and 3 and with the character 4 between
them. The field `names` has the definitions in the formulas of a proof and what each stands for. Markdown only has the short name.

**A new phrase.** `run.py` ends with the definitions that have none. Add a line for each to `phrases.txt`, and run `python3 scripts/english/run.py --check-phrases`,
which looks for names and arguments that Lean does not know.

**Checked.** `python3 scripts/english/test.py` compares small examples with `scripts/english/expected.md`, and CI runs both. `run.py` also
lists the proofs that refer to a number that no fact has, or that two facts have, and paclib has none (2026-12-30).

## 5. Limits

- **A phrase can be wrong**, and nothing checks that but a reader. The Lean statement is the one that counts.
- The Lean name in a formula is the last part of the full name, so two definitions can look the same: `Fin.cons` and `Multiset.cons`. The full name is in the HTML.
- Formulas still have the words "if … then … else", "not" and "or" in them.
- "The claim follows directly" is all that it says where a tactic such as `simp` finished without a lemma or a fact.
- ⌊*a*/*b*⌋ for integers is only right for *b* > 0. For a negative *b*, Lean rounds so that the remainder is not negative.
- A sequence of rewrites is not a calculation if a rule changes the whole claim (`sub_eq_zero`), needs a proof of its own, or makes a line that is too long, and neither is `simp`.
- A calculation is written line by line where it is a tactic or the whole proof of a step. Where it is part of a longer term, only what it uses is said.
- `t <;> s` with a longer `s` is written as "In each case", and the text does not say which part is for which case (`iSupIndep.sumElim`).
- The tool knows H-form best. Proofs in another style work, but some tactics that paclib does not use have no words yet, and stay in Lean.
