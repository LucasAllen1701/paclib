# Lean into English

`scripts/english/run.py` turns the statements and proofs of paclib into English (project owner, 2026-12-28). The same Lean always gives the same
English: Lean reads the file, and a list of phrases says what each definition is called. No language model has a part in it.

The style is the project owner's. Between 2026-12-29 and 2027-01-02 the owner rewrote eight proofs by hand, and the tool writes that way (§6). A definition without a
phrase stays in Lean.

## 1. What it should do

- **Say in English exactly what the Lean says**, for every statement and every proof of the library. The Lean is what counts, and the English is for reading.
- **Write as the project owner writes**, by the style in §6.
- **Give the same text each time.** Everything comes from Lean and from a list of phrases, and a language model has no part in it.
- **Leave in Lean what has no phrase**, and list it, so that someone can add one.
- **Mark every name**, so that a page such as the [graph](graph.md) can show what it stands for.

What needs judgement, such as leaving out the obvious or saying the main idea first, is not the work of this tool. It is for a later skill (§5).

## 2. Using it

```sh
lake build Lemmas paclib
python3 scripts/english/run.py --out /tmp/card.md Paclib/Data/Finset/Card.lean      # a file or a folder
python3 scripts/english/run.py --out /tmp/one.md Nat.clog_two                       # one result
python3 scripts/english/run.py --statements --out /tmp/all.md                       # every statement of paclib, in a few seconds
```

With the proofs, all of paclib takes about two minutes with `--jobs 9`. Below each proof there is a list of what its lemmas say. The [graph](graph.md) can show the
English of a result when you pick it.

## 3. How it works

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
symbol or a number in its place. In HTML it is `<code data-name="List.map">map</code>`. A letter for a function has the Lean name too, as in `<i data-name="Submodule.mkQ">π</i>`, so a page can switch back to it. In the JSON it is `map` and then `List.map`, between the characters 2 and 3 and with the character 4 between
them. The field `names` has the definitions in the formulas of a proof and what each stands for. Markdown only has the short name.

**A new phrase.** `run.py` ends with the definitions that have none. Add a line for each to `phrases.txt`, and run `python3 scripts/english/run.py --check-phrases`,
which looks for names and arguments that Lean does not know.

## 4. How it is tested

`python3 scripts/english/test.py` compares small examples with `scripts/english/expected.md`, and CI runs both. `run.py` also
lists the proofs that refer to a number that no fact has, or that two facts have, and paclib has none (2027-01-02).

**How much of paclib it covers** (2027-01-02)

| | |
|---|---|
| Definitions and results with a statement in English | 1,291 of 1,291 |
| Theorems with a proof in English | 1,249 of 1,249 |
| Calculations with the relations below each other | 336 |
| Definitions with a phrase | about 1,500, most of them from Mathlib |
| Definitions that come up in paclib and have no phrase | 66 |
| Places in proofs that stay in Lean | 1 (`choose!`) |

That the tool wrote something does not mean that it reads well. Claude has read about 160 proofs next to their Lean and corrected what was wrong. Nobody has
read all of them.

## 5. What it can't do yet

- **A phrase can be wrong**, and nothing checks that but a reader. The Lean statement is the one that counts.
- The Lean name in a formula is the last part of the full name, so two definitions can look the same: `Fin.cons` and `Multiset.cons`. The full name is in the HTML.
- Formulas still have the words "if … then … else" and "or" in them.
- "The claim follows directly" is all that it says where a tactic such as `simp` finished without a lemma or a fact.
- ⌊*a*/*b*⌋ for integers is only right for *b* > 0. For a negative *b*, Lean rounds so that the remainder is not negative.
- A sequence of rewrites is not a calculation if a rule changes the whole claim (`sub_eq_zero`), needs a proof of its own, or makes a line that is too long, and neither is `simp`.
- A calculation is written line by line where it is a tactic or the whole proof of a step. Where it is part of a longer term, only what it uses is said.
- `t <;> s` with a longer `s` is written as "In each case", and the text does not say which part is for which case (`iSupIndep.sumElim`).
- The tool knows H-form best. Proofs in another style work, but some tactics that paclib does not use have no words yet, and stay in Lean.
- It needs more of the project owner's corrections. Eight proofs are a small part of what the library has.

### What needs judgement

The tool cannot do these, and they are for a later skill that writes proofs. That skill can start from the text of the tool, which has every step.

- Leave out a step that is obvious to the reader, or join several into one. In `isLocalRing_iff_exists_isMaximal` the owner left out that every *x* that is not invertible is in *m*.
- Prove a general fact for the elements at hand: "if *a* and *b* are not invertible, then they lie in *m*", in place of "for all *a* and *b* …".
- Say the main idea first, and which steps are the important ones.
- Choose which facts are worth saying, and which theorems are worth their name.
- Say what an object is for when it is introduced, and choose better names for variables.
- Decide which other functions deserve a letter, and which one. Those without a usual letter keep their Lean name, such as `compLeft` and `mapCotangent`. So do `single` *i* *a*, which is often
  *a* · *e*<sub>*i*</sub>, and objects that are not functions, such as `maximalIdeal` *A* (often 𝔪).
- Give a short symbol to a long name that comes up often, and choose whether a formula that is close to the limit has its own line.
- Give a short name to a condition: "no step of *r* leaves *s*", in place of "for all *i* ∈ *s* and all *j* ∉ *s*, *r*(*i*, *j*) does not hold". With it, the claim in the middle of
  `Relation.forall_reflTransGen_iff` becomes "every *y* that can be reached from some *x* ∈ *s* lies in *s*", and the induction is about the number of steps.
- Choose a letter that says what the set is, such as *R* for what can be reached.
- Add a step in between that helps the reader: *σ*<sup>0</sup>(*c*) = *c* = (*c* + 0) mod *n*, where the Lean has one step.

## 6. The style

From the project owner's rewrites:

- **Statements.** One sentence has all variables, "Let … , and let …", and one has all hypotheses, "Suppose that …", with "and" before the
  last. Hypotheses have no names. Equations and inequalities stay symbols, unless one side is made of words.
- **Formulas have only symbols in them.** Where the phrase for a definition would put words inside a formula, its Lean name is there, as in (`finRotate` *n*)<sup>*k*</sup>(*c*), and the
  text says once what it stands for: "where `finRotate` *n* is the rotation of {0, …, *n* − 1} by one place".
- **A function that would need words gets a letter**, and the text says with an arrow what it is: "Here *π* : *M* → *M* / *K* is the quotient map", and then *π*(*m*). The usual letter is
  taken, or the next one if the proof uses it: *π* for a quotient map, *ι* for an inclusion, *φ* for the map of an algebra, *T*<sub>*t*</sub> for the multiplication by *t*, *L*<sub>*A*</sub> for that by a matrix *A*, and
  *c*<sub>*g*</sub> for the conjugation by *g*. Where a formula says what the function does, that comes first: "Let *T*<sub>*t*</sub> : *M* / *K* → *M* / *K* be the map *x* ↦ *t* · *x*."
- **A polynomial at a linear map** is explained once, because it is not a composition: "Here *p*(*f*) = ∑<sub>*k*</sub> *a*<sub>*k*</sub> · *f*<sup>*k*</sup> for *p* = ∑<sub>*k*</sub> *a*<sub>*k*</sub> · *x*<sup>*k*</sup>, where *f*<sup>*k*</sup> is *f* applied *k* times".
- **Long formulas have their own line**: from 30 characters, and from 50 where the text only repeats what is to be shown. `LONG` in `scripts/english/text.py` has the number.
- **The reason comes first**: "Since *a* < *b*, by theorem `foo`, we have *a* ≤ *c*." If the last sentence said the reason, it is "Therefore, by theorem `foo`, we have …", and if that is the only
  reason, "It follows that …" in the same paragraph.
- **No steps and no tactics.** The text does not say "step 2", "by simplification" or "by an automatic search".
- **"There exists" and "for all".** Several objects are in one sentence, "there exist *i* ∈ *s* and *j* ∉ *s* such that *r*(*i*, *j*)", and a statement without variables is
  "for all *x* ∈ *s*, we have …". There are no brackets around such a part if a comma or "then" says where it ends.
- **Contradictions.** "Suppose, for a contradiction, that …". At the end the text has what was shown and is false: "we have *s* = *α*, a contradiction". If that is
  not the opposite of what the text just supposed, it says what it contradicts: "we have |{*j*} ∪ *t*| ≤ |*t*|, which contradicts (3)".
- **"We have" after a condition.** "For every subset *u* ⊆ *s* such that … are disjoint, we have |*u*| ≤ |*t*|". Without "we have", the formula would look like one more condition.
- **Maximum and join.** "max", "min", "sup" and "inf" are only for a linear order. In another lattice it is ⋁<sub>*i* ∈ *s*</sub> *N*(*i*) and ⋀<sub>*i* ∈ *s*</sub> *N*(*i*), for sets ⋃ and ⋂, and for submodules
  and ideals ∑ and ⋂. A condition is below the sign: ⋁<sub>*i* : *p*(*i*)</sub> *N*(*i*).
- **A subset of *s*** is "a subset *t* ⊆ *s*". The text does not say again that it is finite, if *s* is, or what *s* is a subset of.
- **A claim in the middle of a proof** says what it assumes: "for all *x*, *y* ∈ *α* such that …, we have *y* ∈ *s*". If its proof has cases, "This proves (1)." says where it ends.
- **Induction on a proof**, such as that *y* can be reached from *x*. The base case says what is equal there: "For the base case, *y* = *x*, and we have *x* ∈ *s* by assumption". In the
  induction step the last element is still called *y*.
- **A set of the form {*x* | …} gets a letter** if a numbered fact is used for it, or if it is in the text more than once and is long or has words in it: "Let *T* be the set of all
  *k* ∈ *α* that can be reached from *i* by steps of *r*. Then since *i* ∈ *T* and *j* ∉ *T*, by (2) for *T*, …". The letter is one that the proof does not use, also not as a small letter.
- **Facts are said again, and a long one has a number** if it is used again after the next step. It gets the number where it first comes up, and is "(1)" after that. The next sentence does not
  need one, since it starts with "Therefore" or "Then". The exception is a next sentence that says first what is enough to show, and only then uses the fact.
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

## 7. Examples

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

Let <i>α</i> be a set, let <i>s</i> be a finite subset of <i>α</i>, let <i>f</i> be a function from <i>α</i> to <i>α</i>, and let <i>p</i> be a property of elements of <i>α</i>. Suppose that for every <i>x</i> ∈ <i>s</i>, <i>f</i>(<i>f</i>(<i>x</i>)) = <i>x</i>, for every <i>x</i> ∈ <i>s</i>, <i>f</i>(<i>x</i>) ∈ <i>s</i>, and for every <i>x</i> ∈ <i>s</i>, <i>p</i>(<i>x</i>) or <i>p</i>(<i>f</i>(<i>x</i>)). Then

> \|{<i>x</i> ∈ <i>s</i> \| ¬<i>p</i>(<i>x</i>)}\| ≤ \|{<i>x</i> ∈ <i>s</i> \| <i>p</i>(<i>x</i>)}\|.

**Proof.**

Since for all <i>x</i> ∈ <i>s</i>, we have <i>p</i>(<i>x</i>) or <i>p</i>(<i>f</i>(<i>x</i>)), and <i>f</i>(<i>x</i>) ∈ <i>s</i>, we have that <i>f</i> maps {<i>x</i> ∈ <i>s</i> \| ¬<i>p</i>(<i>x</i>)} into {<i>x</i> ∈ <i>s</i> \| <i>p</i>(<i>x</i>)}.

Since for all <i>x</i> ∈ <i>s</i>, we have <i>f</i>(<i>f</i>(<i>x</i>)) = <i>x</i>, we have that <i>f</i> is injective on {<i>x</i> ∈ <i>s</i> \| ¬<i>p</i>(<i>x</i>)}.

It remains to show that \|{<i>x</i> ∈ <i>s</i> \| ¬<i>p</i>(<i>x</i>)}\| ≤ \|{<i>x</i> ∈ <i>s</i> \| <i>p</i>(<i>x</i>)}\|, but this follows from theorem `Finset.card_le_card_of_injOn`, since <i>f</i> maps {<i>x</i> ∈ <i>s</i> \| ¬<i>p</i>(<i>x</i>)} into {<i>x</i> ∈ <i>s</i> \| <i>p</i>(<i>x</i>)} and <i>f</i> is injective on {<i>x</i> ∈ <i>s</i> \| ¬<i>p</i>(<i>x</i>)}.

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

Let <i>R</i> be a commutative semiring. Then <i>R</i> is local if and only if there exists an ideal <i>m</i> of <i>R</i> such that <i>m</i> is maximal and for every <i>x</i> ∉ <i>m</i>, <i>x</i> is invertible.

**Proof.**

If <i>R</i> is local, then there exists a maximal ideal <i>m</i> of <i>R</i> such that for all <i>x</i> ∉ <i>m</i>, <i>x</i> is invertible. Take the maximal ideal of <i>R</i>. By theorem `IsLocalRing.notMem_maximalIdeal`, this has the required properties.

For the other direction, let <i>m</i> be a maximal ideal of <i>R</i> such that for all <i>x</i> ∉ <i>m</i>, <i>x</i> is invertible. Since for all <i>x</i> ∉ <i>m</i>, we have that <i>x</i> is invertible, for all <i>x</i> ∈ <i>R</i> such that <i>x</i> is not invertible, we have <i>x</i> ∈ <i>m</i>.

Therefore, since <i>m</i> is maximal, by theorems `Ideal.IsMaximal.ne_top`, `Ideal.eq_top_of_isUnit_mem` and `Ideal.add_mem`, for all <i>a</i>, <i>b</i> ∈ <i>R</i> such that <i>a</i> and <i>b</i> are not invertible, we have that <i>a</i> + <i>b</i> is not invertible.

Therefore, since <i>m</i> is maximal, by theorems `IsLocalRing.of_nonunits_add` and `Ideal.IsMaximal.nontrivial`, we have that <i>R</i> is local, as required.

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

### `Relation.forall_reflTransGen_iff`

```lean
theorem Relation.forall_reflTransGen_iff {α : Type*} (r : α → α → Prop) :
    (∀ i j, Relation.ReflTransGen r i j) ↔
      ∀ s : Set α, s.Nonempty → s ≠ Set.univ → ∃ i ∈ s, ∃ j ∉ s, r i j := by
  have h_mem {s : Set α} (hs : ∀ i ∈ s, ∀ j, r i j → j ∈ s) {x y : α} (h : ReflTransGen r x y) (hx : x ∈ s) : y ∈ s := by
    induction h with
    | refl => exact hx
    | tail _ hbc ih => exact hs _ ih _ hbc
  have h_mp (h : ∀ i j, ReflTransGen r i j) (s : Set α) (hs : s.Nonempty) (hs' : s ≠ Set.univ) : ∃ i ∈ s, ∃ j ∉ s, r i j := by
    by_contra! hr
    exact hs' (Set.eq_univ_of_forall fun y =>
      h_mem (fun i hi j hij => by_contra fun hj => hr i hi j hj hij) (h hs.some y) hs.some_mem)
  have h_mpr (h : ∀ s : Set α, s.Nonempty → s ≠ Set.univ → ∃ i ∈ s, ∃ j ∉ s, r i j) (i j : α) : ReflTransGen r i j := by
    by_contra hij
    obtain ⟨a, ha, b, hb, hab⟩ := h {k | ReflTransGen r i k} ⟨i, .refl⟩ ((Set.ne_univ_iff_exists_notMem _).2 ⟨j, hij⟩)
    exact hb (.tail ha hab)
  show (∀ i j, ReflTransGen r i j) ↔ ∀ s : Set α, s.Nonempty → s ≠ Set.univ → ∃ i ∈ s, ∃ j ∉ s, r i j
  exact ⟨h_mp, h_mpr⟩
```

Let <i>α</i> be a set, and let <i>r</i> be a relation on <i>α</i>. Then for all <i>i</i>, <i>j</i> ∈ <i>α</i>, <i>j</i> can be reached from <i>i</i> by steps of <i>r</i>, if and only if for every subset <i>s</i> of <i>α</i> such that <i>s</i> is nonempty and <i>s</i> ≠ <i>α</i>, there exist <i>i</i> ∈ <i>s</i> and <i>j</i> ∉ <i>s</i> such that <i>r</i>(<i>i</i>, <i>j</i>).

**Proof.**

- Let <i>s</i> be a nonempty subset of <i>α</i> with <i>s</i> ≠ <i>α</i>. Suppose that for all <i>i</i>, <i>j</i> ∈ <i>α</i>, <i>j</i> can be reached from <i>i</i> by steps of <i>r</i>. We show that there exist <i>i</i> ∈ <i>s</i> and <i>j</i> ∉ <i>s</i> such that <i>r</i>(<i>i</i>, <i>j</i>). We show that if for all <i>i</i> ∈ <i>s</i> and all <i>j</i> ∈ <i>α</i> with <i>r</i>(<i>i</i>, <i>j</i>), we have <i>j</i> ∈ <i>s</i>, then for all <i>x</i>, <i>y</i> ∈ <i>α</i> such that <i>y</i> can be reached from <i>x</i> by steps of <i>r</i> and <i>x</i> ∈ <i>s</i>, we have <i>y</i> ∈ <i>s</i> (1). We use induction on the proof that <i>y</i> can be reached from <i>x</i> by steps of <i>r</i>.

  - For the base case, <i>y</i> = <i>x</i>, and we have <i>x</i> ∈ <i>s</i> by assumption.

  - For the induction step, let <i>b</i> ∈ <i>α</i> be such that <i>b</i> can be reached from <i>x</i> by steps of <i>r</i>, <i>r</i>(<i>b</i>, <i>y</i>) and <i>b</i> ∈ <i>s</i>. Then since for all <i>i</i> ∈ <i>s</i> and all <i>j</i> ∈ <i>α</i> with <i>r</i>(<i>i</i>, <i>j</i>), we have <i>j</i> ∈ <i>s</i>, we have <i>y</i> ∈ <i>s</i>.

  This proves (1).

Suppose, for a contradiction, that for all <i>i</i> ∈ <i>s</i> and all <i>j</i> ∉ <i>s</i>, <i>r</i>(<i>i</i>, <i>j</i>) does not hold. Then since <i>s</i> is nonempty, and for all <i>i</i>, <i>j</i> ∈ <i>α</i>, we have that <i>j</i> can be reached from <i>i</i> by steps of <i>r</i>, by (1) and theorems `Set.eq_univ_of_forall` and `Set.Nonempty.some_mem`, we have <i>s</i> = <i>α</i>, a contradiction.

For the other direction, let <i>i</i>, <i>j</i> ∈ <i>α</i>. Suppose that for every nonempty subset <i>s</i> of <i>α</i> with <i>s</i> ≠ <i>α</i>, there exist <i>i</i> ∈ <i>s</i> and <i>j</i> ∉ <i>s</i> such that <i>r</i>(<i>i</i>, <i>j</i>) (2). We show that <i>j</i> can be reached from <i>i</i> by steps of <i>r</i>. Suppose, for a contradiction, that <i>j</i> cannot be reached from <i>i</i> by steps of <i>r</i>. Let <i>T</i> be the set of all <i>k</i> ∈ <i>α</i> that can be reached from <i>i</i> by steps of <i>r</i>. Then since <i>i</i> ∈ <i>T</i> and <i>j</i> ∉ <i>T</i>, by (2) for <i>T</i> and theorem `Set.ne_univ_iff_exists_notMem`, there exist <i>a</i> ∈ <i>T</i> and <i>b</i> ∉ <i>T</i> such that <i>r</i>(<i>a</i>, <i>b</i>).

Since <i>a</i> ∈ <i>T</i> and <i>r</i>(<i>a</i>, <i>b</i>), we have <i>b</i> ∈ <i>T</i>, a contradiction.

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

Let <i>α</i> be a modular lattice that has a least and a greatest element, let <i>ι</i> be a set, let <i>s</i> be a finite subset of <i>ι</i>, let <i>N</i> be a function from <i>ι</i> to <i>α</i>, and let <i>x</i> ∈ <i>α</i>. Suppose that ⋁<sub><i>i</i> ∈ <i>s</i></sub> <i>N</i>(<i>i</i>) = ⊤, and for every <i>i</i> ∈ <i>s</i>, <i>N</i>(<i>i</i>) is an atom. Then there exists a subset <i>t</i> ⊆ <i>s</i> such that <i>x</i> and ⋁<sub><i>i</i> ∈ <i>t</i></sub> <i>N</i>(<i>i</i>) are complements of each other.

**Proof.**

By theorem `Finset.exists_max_image`, there exists a subset <i>t</i> ⊆ <i>s</i> such that <i>x</i> and ⋁<sub><i>i</i> ∈ <i>t</i></sub> <i>N</i>(<i>i</i>) are disjoint and for every subset <i>u</i> ⊆ <i>s</i> such that <i>x</i> and ⋁<sub><i>i</i> ∈ <i>u</i></sub> <i>N</i>(<i>i</i>) are disjoint, we have \|<i>u</i>\| ≤ \|<i>t</i>\| (1).

We show that for all <i>j</i> ∈ <i>s</i> with <i>N</i>(<i>j</i>) ≰ <i>x</i> ⊔ ⋁<sub><i>i</i> ∈ <i>t</i></sub> <i>N</i>(<i>i</i>), we have that <i>x</i> and ⋁<sub><i>i</i> ∈ {<i>j</i>} ∪ <i>t</i></sub> <i>N</i>(<i>i</i>) are disjoint (2). By theorems `Finset.sup_insert` and `sup_comm`, it is enough to show that <i>x</i> and ⋁<sub><i>i</i> ∈ <i>t</i></sub> <i>N</i>(<i>i</i>) ⊔ <i>N</i>(<i>j</i>) are disjoint, which follows from theorems `Disjoint.disjoint_sup_right_of_disjoint_sup_left`, `Disjoint.symm` and `IsAtom.not_le_iff_disjoint`, since <i>x</i> and ⋁<sub><i>i</i> ∈ <i>t</i></sub> <i>N</i>(<i>i</i>) are disjoint, <i>j</i> ∈ <i>s</i>, <i>N</i>(<i>j</i>) ≰ <i>x</i> ⊔ ⋁<sub><i>i</i> ∈ <i>t</i></sub> <i>N</i>(<i>i</i>), and for all <i>i</i> ∈ <i>s</i>, we have that <i>N</i>(<i>i</i>) is an atom.

By theorems `Finset.ssubset_insert`, `le_sup_of_le_right` and `Finset.le_sup`, for all <i>j</i> ∈ <i>ι</i> with <i>N</i>(<i>j</i>) ≰ <i>x</i> ⊔ ⋁<sub><i>i</i> ∈ <i>t</i></sub> <i>N</i>(<i>i</i>), we have \|<i>t</i>\| &lt; \|{<i>j</i>} ∪ <i>t</i>\| (3).

We show that for all <i>j</i> ∈ <i>s</i>, <i>N</i>(<i>j</i>) ≤ <i>x</i> ⊔ ⋁<sub><i>i</i> ∈ <i>t</i></sub> <i>N</i>(<i>i</i>). Suppose, for a contradiction, that <i>N</i>(<i>j</i>) ≰ <i>x</i> ⊔ ⋁<sub><i>i</i> ∈ <i>t</i></sub> <i>N</i>(<i>i</i>). Then since <i>j</i> ∈ <i>s</i> and <i>t</i> ⊆ <i>s</i>, by (1), (2) and theorem `Finset.insert_subset`, we have \|{<i>j</i>} ∪ <i>t</i>\| ≤ \|<i>t</i>\|, which contradicts (3).

Since <i>x</i> and ⋁<sub><i>i</i> ∈ <i>t</i></sub> <i>N</i>(<i>i</i>) are disjoint, ⋁<sub><i>i</i> ∈ <i>s</i></sub> <i>N</i>(<i>i</i>) = ⊤, and for all <i>j</i> ∈ <i>s</i>, we have <i>N</i>(<i>j</i>) ≤ <i>x</i> ⊔ ⋁<sub><i>i</i> ∈ <i>t</i></sub> <i>N</i>(<i>i</i>), by theorems `codisjoint_iff`, `top_le_iff`, `ge_of_eq` and `Finset.sup_le`, we have that <i>x</i> and ⋁<sub><i>i</i> ∈ <i>t</i></sub> <i>N</i>(<i>i</i>) are complements of each other.

Take <i>t</i>. Since <i>t</i> ⊆ <i>s</i> and <i>x</i> and ⋁<sub><i>i</i> ∈ <i>t</i></sub> <i>N</i>(<i>i</i>) are complements of each other, this has the required properties.

### `Submodule.exists_mem_forall_smul_mem_of_forall_add_mem`

```lean
theorem Submodule.exists_mem_forall_smul_mem_of_forall_add_mem {S : Submonoid R} (hS : ∀ s ∈ S, ∀ i ∈ I, s + i ∈ S)
    (h : ∀ m : M, ∃ t ∈ S, t • m ∈ I • ⊤ ⊔ K) : ∃ t ∈ S, ∀ m : M, t • m ∈ K := by
  have h_mkQ_mem (t : R) (m : M) (ht : t • m ∈ I • ⊤ ⊔ K) : t • K.mkQ m ∈ (I • ⊤ : Submodule R (M ⧸ K)) := by
    simpa [Submodule.map_sup, Submodule.map_smul'', Submodule.range_mkQ] using Submodule.mem_map_of_mem (f := K.mkQ) ht
  have h_range_le (t : R) (ht : ∀ m : M, t • m ∈ I • ⊤ ⊔ K) :
      LinearMap.range (algebraMap R (Module.End R (M ⧸ K)) t) ≤ I • ⊤ :=
    LinearMap.range_le_iff_comap.2 (eq_top_iff.2 fun q _ => K.mkQ_surjective.forall.2 (fun m => h_mkQ_mem t m (ht m)) q)
  have h_eval_smul_mem (t : R) (p : Polynomial R) (hp : Polynomial.aeval (algebraMap R (Module.End R (M ⧸ K)) t) p = 0) (m : M) :
      p.eval t • m ∈ K := by
    simpa [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] using
      LinearMap.congr_fun ((Polynomial.aeval_algebraMap_apply _ t p).symm.trans hp) (K.mkQ m)
  have h_of_forall (t : R) (htS : t ∈ S) (ht : ∀ m : M, t • m ∈ I • ⊤ ⊔ K) : ∃ t ∈ S, ∀ m : M, t • m ∈ K := by
    obtain ⟨p, hp, -, hpI, hp0⟩ :=
      LinearMap.exists_monic_and_natDegree_eq_and_coeff_mem_pow_and_aeval_eq_zero (R := R) _ I (h_range_le t ht)
    exact ⟨p.eval t, Polynomial.Monic.eval_mem hp hS (fun k hk => Ideal.pow_le_self (by omega) (hpI k)) htS,
      h_eval_smul_mem t p hp0⟩
  show ∃ t ∈ S, ∀ m : M, t • m ∈ K
  obtain ⟨t, htS, ht⟩ := Submodule.exists_mem_forall_smul_mem h
  exact h_of_forall t htS ht
```

Let <i>R</i> be a commutative ring, let <i>M</i> be a finitely generated module over <i>R</i>, let <i>I</i> be an ideal of <i>R</i>, let <i>K</i> be a submodule of <i>M</i>, and let <i>S</i> be a submonoid of <i>R</i>. Suppose that for every <i>s</i> ∈ <i>S</i> and every <i>i</i> ∈ <i>I</i>, <i>s</i> + <i>i</i> ∈ <i>S</i>, and for every <i>m</i> ∈ <i>M</i>, there exists <i>t</i> ∈ <i>S</i> such that <i>t</i> · <i>m</i> ∈ <i>I</i> · <i>M</i> + <i>K</i> (1). Then there exists <i>t</i> ∈ <i>S</i> such that for every <i>m</i> ∈ <i>M</i>, <i>t</i> · <i>m</i> ∈ <i>K</i>.

**Proof.**

By (1) and theorem `Submodule.exists_mem_forall_smul_mem`, there exists <i>t</i> ∈ <i>S</i> such that for all <i>m</i> ∈ <i>M</i>, <i>t</i> · <i>m</i> ∈ <i>I</i> · <i>M</i> + <i>K</i>.

By theorems `Submodule.mem_map_of_mem`, `Submodule.map_sup`, `Submodule.map_smul''` and `Submodule.range_mkQ`, for all <i>m</i> ∈ <i>M</i> with <i>t</i> · <i>m</i> ∈ <i>I</i> · <i>M</i> + <i>K</i>, we have <i>t</i> · <i>π</i>(<i>m</i>) ∈ <i>I</i> · (<i>M</i> / <i>K</i>). Here <i>π</i> : <i>M</i> → <i>M</i> / <i>K</i> is the quotient map.

Let <i>T</i><sub><i>t</i></sub> : <i>M</i> / <i>K</i> → <i>M</i> / <i>K</i> be the map <i>x</i> ↦ <i>t</i> · <i>x</i>. Then since for all <i>m</i> ∈ <i>M</i>, we have <i>t</i> · <i>m</i> ∈ <i>I</i> · <i>M</i> + <i>K</i>, by theorems `LinearMap.range_le_iff_comap`, `eq_top_iff`, `Submodule.mkQ_surjective` and `Function.Surjective.forall`, we have im(<i>T</i><sub><i>t</i></sub>) ⊆ <i>I</i> · (<i>M</i> / <i>K</i>).

By theorems `Polynomial.aeval_algebraMap_apply`, `Submodule.Quotient.mk_smul` and `Submodule.Quotient.mk_eq_zero`, for every polynomial <i>p</i> over <i>R</i> with <i>p</i>(<i>T</i><sub><i>t</i></sub>) = 0, and all <i>m</i> ∈ <i>M</i>, we have <i>p</i>(<i>t</i>) · <i>m</i> ∈ <i>K</i> (2). Here <i>p</i>(<i>T</i><sub><i>t</i></sub>) = ∑<sub><i>k</i></sub> <i>a</i><sub><i>k</i></sub> · <i>T</i><sub><i>t</i></sub><sup><i>k</i></sup> for <i>p</i> = ∑<sub><i>k</i></sub> <i>a</i><sub><i>k</i></sub> · <i>x</i><sup><i>k</i></sup>, where <i>T</i><sub><i>t</i></sub><sup><i>k</i></sup> is <i>T</i><sub><i>t</i></sub> applied <i>k</i> times.

Since im(<i>T</i><sub><i>t</i></sub>) ⊆ <i>I</i> · (<i>M</i> / <i>K</i>), by theorem `LinearMap.exists_monic_and_natDegree_eq_and_coeff_mem_pow_and_aeval_eq_zero`, there exists a monic polynomial <i>p</i> over <i>R</i> such that (for every natural number <i>k</i>, the coefficient of <i>x</i><sup><i>k</i></sup> in <i>p</i> is in <i>I</i><sup>deg(<i>p</i>) − <i>k</i></sup> (3)) and <i>p</i>(<i>T</i><sub><i>t</i></sub>) = 0.

Take <i>p</i>(<i>t</i>). Since <i>p</i> is monic, <i>t</i> ∈ <i>S</i>, <i>p</i>(<i>T</i><sub><i>t</i></sub>) = 0, and for all <i>s</i> ∈ <i>S</i> and all <i>i</i> ∈ <i>I</i>, we have <i>s</i> + <i>i</i> ∈ <i>S</i>, by (2), (3) and theorems `Polynomial.Monic.eval_mem` and `Ideal.pow_le_self`, this has the required properties.
