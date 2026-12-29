# Lean into English

`scripts/english/run.py` turns the statements and proofs of paclib into English (project owner, 2026-12-28). The same Lean always gives the same
English: Lean reads the file, and a list of phrases says what each definition is called. No language model has a part in it.

The proof of a lemma becomes the English of each `have` with its proof, and then the English of the proof of the goal below the `show`. A definition without a
phrase stays in Lean. Both rules were settled with the project owner.

```sh
lake build Lemmas paclib
python3 scripts/english/run.py --out /tmp/card.md Paclib/Data/Finset/Card.lean      # a file or a folder
python3 scripts/english/run.py --out /tmp/one.md Nat.clog_two                       # one result
python3 scripts/english/run.py --statements --out /tmp/all.md                       # every statement of paclib, in a few seconds
```

With the proofs, all of paclib takes about four minutes on four cores. Below each proof there is a list of what its lemmas say. The [graph](graph.md) can show the
English of a result when you pick it.

## 1. Examples

These are as the tool wrote them.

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

Let <i>α</i> be a set. Let <i>s</i> be a finite subset of <i>α</i>. Let <i>f</i> be a function from <i>α</i> to <i>α</i>. Let <i>p</i> be a property of elements of <i>α</i>. Suppose that for every <i>x</i> ∈ <i>s</i>, <i>f</i>(<i>f</i>(<i>x</i>)) = <i>x</i> (<i>hf</i>), that for every <i>x</i> ∈ <i>s</i>, <i>f</i>(<i>x</i>) ∈ <i>s</i>, and that for every <i>x</i> ∈ <i>s</i>, <i>p</i>(<i>x</i>) or <i>p</i>(<i>f</i>(<i>x</i>)) (<i>hp</i>). Then \|{<i>x</i> ∈ <i>s</i> \| not <i>p</i>(<i>x</i>)}\| is at most \|{<i>x</i> ∈ <i>s</i> \| <i>p</i>(<i>x</i>)}\|.

**Proof.**

- **Step 1.** <i>f</i> maps {<i>x</i> \| <i>x</i> ∈ <i>s</i> and not <i>p</i>(<i>x</i>)} into {<i>x</i> \| <i>x</i> ∈ <i>s</i> and <i>p</i>(<i>x</i>)}. *Why:* This follows from the definition of `Set.MapsTo`, <i>hp</i> and the fact that for every <i>x</i> ∈ <i>s</i>, <i>f</i>(<i>x</i>) ∈ <i>s</i>, by an automatic search.

- **Step 2.** <i>f</i> is injective on {<i>x</i> \| <i>x</i> ∈ <i>s</i> and not <i>p</i>(<i>x</i>)}. *Why:* This follows from the definition of `Set.InjOn` and <i>hf</i>, by an automatic search.

It remains to show that \|{<i>x</i> ∈ <i>s</i> \| not <i>p</i>(<i>x</i>)}\| is at most \|{<i>x</i> ∈ <i>s</i> \| <i>p</i>(<i>x</i>)}\|. This follows from `Finset.card_le_card_of_injOn`, step 1 and step 2, by simplification.

### `Finset.card_le_two_mul_card_filter`

```lean
theorem Finset.card_le_two_mul_card_filter {α : Type*} {s : Finset α} {f : α → α} {p : α → Prop} [DecidablePred p]
    (hf : ∀ x ∈ s, f (f x) = x) (hfs : ∀ x ∈ s, f x ∈ s) (hp : ∀ x ∈ s, p x ∨ p (f x)) : #s ≤ 2 * #{x ∈ s | p x} := by
  have h_card_filter_not_le := Finset.card_filter_not_le_card_filter hf hfs hp
  have h_card_filter_add : #{x ∈ s | p x} + #{x ∈ s | ¬p x} = #s := card_filter_add_card_filter_not p
  show #s ≤ 2 * #{x ∈ s | p x}
  omega
```

Let <i>α</i> be a set. Let <i>s</i> be a finite subset of <i>α</i>. Let <i>f</i> be a function from <i>α</i> to <i>α</i>. Let <i>p</i> be a property of elements of <i>α</i>. Suppose that for every <i>x</i> ∈ <i>s</i>, <i>f</i>(<i>f</i>(<i>x</i>)) = <i>x</i> (<i>hf</i>), that for every <i>x</i> ∈ <i>s</i>, <i>f</i>(<i>x</i>) ∈ <i>s</i>, and that for every <i>x</i> ∈ <i>s</i>, <i>p</i>(<i>x</i>) or <i>p</i>(<i>f</i>(<i>x</i>)) (<i>hp</i>). Then \|<i>s</i>\| ≤ 2 · \|{<i>x</i> ∈ <i>s</i> \| <i>p</i>(<i>x</i>)}\|.

**Proof.**

- **Step 1.** \|{<i>x</i> ∈ <i>s</i> \| not <i>p</i>(<i>x</i>)}\| is at most \|{<i>x</i> ∈ <i>s</i> \| <i>p</i>(<i>x</i>)}\|. *Why:* This follows from `Finset.card_filter_not_le_card_filter`, <i>hf</i>, <i>hp</i> and the fact that for every <i>x</i> ∈ <i>s</i>, <i>f</i>(<i>x</i>) ∈ <i>s</i>.

- **Step 2.** \|{<i>x</i> ∈ <i>s</i> \| <i>p</i>(<i>x</i>)}\| + \|{<i>x</i> ∈ <i>s</i> \| not <i>p</i>(<i>x</i>)}\| equals \|<i>s</i>\|. *Why:* This follows from `Finset.card_filter_add_card_filter_not`.

It remains to show that \|<i>s</i>\| ≤ 2 · \|{<i>x</i> ∈ <i>s</i> \| <i>p</i>(<i>x</i>)}\|. This follows from step 1 and step 2, by linear arithmetic.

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

- **Step 1.** (<i>n</i> + 1)<sup>0</sup> ≤ 0<sup>0</sup> · 2<sup><i>n</i></sup>. *Why:* This follows from `Nat.one_le_two_pow`, by simplification.

It remains to show that (<i>n</i> + 1)<sup><i>k</i></sup> ≤ <i>k</i><sup><i>k</i></sup> · 2<sup><i>n</i></sup>. By `Nat.eq_zero_or_pos`, there are two cases.

- Here <i>k</i> = 0. We show that (<i>n</i> + 1)<sup>0</sup> ≤ 0<sup>0</sup> · 2<sup><i>n</i></sup>. This follows from step 1.

- Suppose that <i>k</i> &gt; 0. We go from one side to the other:

  - (<i>n</i> + 1)<sup><i>k</i></sup> ≤ (<i>k</i> · (<i>n</i> / <i>k</i> + 1))<sup><i>k</i></sup>, which follows from `Nat.pow_le_pow_left`, `Nat.lt_mul_div_succ` and <i>k</i> &gt; 0.

  - ≤ (<i>k</i> · 2<sup><i>n</i> / <i>k</i></sup>)<sup><i>k</i></sup>, which follows from `Nat.lt_two_pow_self`, by comparing the two sides part by part.

  - = <i>k</i><sup><i>k</i></sup> · 2<sup><i>n</i> / <i>k</i> · <i>k</i></sup>, which follows by algebra.

  - ≤ <i>k</i><sup><i>k</i></sup> · 2<sup><i>n</i></sup>, which follows from `Nat.mul_le_mul_left`, `Nat.pow_le_pow_right`, `zero_lt_two` and `Nat.div_mul_le_self`.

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

- **Step 1.** If <i>R</i> is local, then there is an ideal <i>m</i> of <i>R</i> such that <i>m</i> is maximal and for every <i>x</i> ∉ <i>m</i>, <i>x</i> is invertible. *Why:* We use the maximal ideal of <i>R</i>. This has the required properties, which follows from `IsLocalRing.notMem_maximalIdeal`.

- **Step 2.** For every ideal <i>m</i> of <i>R</i> such that (for every <i>x</i> ∉ <i>m</i>, <i>x</i> is invertible (<i>h</i>)), and every <i>x</i> ∈ <i>R</i> such that <i>x</i> is in the set of elements of <i>R</i> that are not invertible (<i>hx</i>), <i>x</i> ∈ <i>m</i>. *Why:* This follows from <i>h</i> and <i>hx</i>.

- **Step 3.** For every ideal <i>m</i> of <i>R</i> such that <i>m</i> is maximal and (for every <i>x</i> ∉ <i>m</i>, <i>x</i> is invertible (<i>h</i>)), and all <i>a</i>, <i>b</i> ∈ <i>R</i> such that <i>a</i> is in the set of elements of <i>R</i> that are not invertible (<i>ha</i>) and <i>b</i> is in the set of elements of <i>R</i> that are not invertible (<i>hb</i>), <i>a</i> + <i>b</i> is in the set of elements of <i>R</i> that are not invertible. *Why:* This follows from `Ideal.IsMaximal.ne_top`, `Ideal.eq_top_of_isUnit_mem`, `Ideal.add_mem`, step 2, <i>h</i>, <i>ha</i>, <i>hb</i> and the fact that <i>m</i> is maximal.

- **Step 4.** For every ideal <i>m</i> of <i>R</i> such that <i>m</i> is maximal and (for every <i>x</i> ∉ <i>m</i>, <i>x</i> is invertible (<i>h</i>)), <i>R</i> is local. *Why:* This follows from `IsLocalRing.of_nonunits_add`, `Ideal.IsMaximal.nontrivial`, step 3, <i>h</i> and the fact that <i>m</i> is maximal.

It remains to show that <i>R</i> is local if and only if there is an ideal <i>m</i> of <i>R</i> such that <i>m</i> is maximal and for every <i>x</i> ∉ <i>m</i>, <i>x</i> is invertible. This follows from step 1 and step 4.

## 2. How much of paclib it covers (2026-12-29)

| | |
|---|---|
| Definitions and results with a statement in English | 1,194 of 1,194 |
| Theorems with a proof in English | 1,155 of 1,155 |
| Numbered steps in them | 1,439 |
| Definitions with a phrase | about 1,390, most of them from Mathlib |
| Definitions that come up in paclib and have no phrase | 51 |
| Places in proofs that stay in Lean | 2 (`choose!` and `by_cases!`) |

That the tool wrote something does not mean that it reads well. Claude read about 40 proofs next to their Lean while making it and corrected what was wrong. Nobody has
read all of them.

## 3. How to read it

- **"This follows from `foo`, step 1 and x &lt; y, by simplification."** These are the lemmas, steps and facts that the proof names, and how Lean finished. It does not say how they fit
  together. For tactics that look for facts themselves, such as `omega` and `grind`, these are the facts that the finished proof uses.
- **(*h*)** after a long hypothesis is its name. The proof uses the name, and says short facts again in full.
- **"Here *n* = 0."** Lean has replaced *n* by 0 from there on.
- **Conditions** that say nothing about the mathematics, such as `DecidableEq α`, are left out. So are lemmas that only put facts together, such as `And.left` and `le_trans`.
- **A type is called a set**, as in most mathematics. "Let *α* be a set" is `α : Type*`.

## 4. How it works

| | |
|---|---|
| `Paclib/Tactic/English/phrases.txt` | What each definition is called: `Finset.card s := $\|{s}\|$`. `Phrases.lean` next to it explains the format |
| `Paclib/Tactic/English/Render.lean` | Objects, types and propositions |
| `Paclib/Tactic/English/Statement.lean` | Statements of theorems, definitions, structures and inductive types |
| `Paclib/Tactic/English/Proof.lean` | Proofs |
| `scripts/english/run.py`, `scripts/english/text.py` | What to translate, and the result as Markdown or HTML |

It does not read the text of a statement but the expression that Lean made from it, so it knows the type of everything. For a proof it follows the tactics, and looks up in
Lean what is known and what is left to show before and after each one.

**A new phrase.** `run.py` ends with the definitions that have none. Add a line for each to `phrases.txt`, and run `python3 scripts/english/run.py --check-phrases`,
which looks for names and arguments that Lean does not know.

**Checked.** `python3 scripts/english/test.py` compares small examples with `scripts/english/expected.md`, and CI runs both. `run.py` also
lists the proofs that call a hypothesis by a name that the text did not give, and paclib has none (2026-12-29).

## 5. Limits

- **A phrase can be wrong**, and nothing checks that but a reader. The Lean statement is the one that counts.
- A long formula with words in it is hard to read: "(the function that equals *f* at each *x* with *x* &lt; *i*, and is 0 elsewhere)(*j*)".
- "By simplification" and "by an automatic search" do not say what the tactic did.
- A calculation (`calc`) is written line by line where it is a tactic or the whole proof of a step. Where it is part of a longer term, only what it uses is listed.
- The tool knows H-form best. Proofs in another style work, but some tactics that paclib does not use have no words yet, and stay in Lean.
