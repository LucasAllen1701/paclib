## twice

Let <i>n</i> be a natural number. We define `twice`(<i>n</i>), a natural number, to be <i>n</i> + <i>n</i>.

## tri

Let <i>a</i> be a natural number. We define `tri`(<i>a</i>), a natural number, by:

- `tri`(0) equals 0
- `tri`(<i>n</i> + 1) equals `tri`(<i>n</i>) + (<i>n</i> + 1)

## Box

An element of `Box` consists of:

- a natural number <i>size</i>
- 0 &lt; <i>size</i>

## Small

Let <i>a</i> be a natural number. The statement that `Small` holds for <i>a</i> is defined by these rules, and holds only if they give it:

- `Small` holds for 0
- `Small` holds for 1

## for_all

Let <i>f</i> be a function from ℕ to ℕ. Suppose that for every natural number <i>n</i>, <i>f</i>(<i>n</i>) ≤ <i>n</i> (<i>hf</i>). Let <i>m</i> be a natural number. Then <i>f</i>(<i>m</i>) ≤ <i>m</i>.

**Proof.**

This follows from <i>hf</i>.

## exists_gt

Let <i>n</i> be a natural number. Then there is a natural number <i>m</i> such that <i>n</i> &lt; <i>m</i>.

**Proof.**

We use <i>n</i> + 1. This has the required properties, which follows from `Nat.lt_succ_self`.

**What the lemmas say.**

- `Nat.lt_succ_self`: Let <i>n</i> be a natural number. Then <i>n</i> &lt; <i>n</i> + 1.

## not_both

Let <i>p</i> and <i>q</i> be statements. Suppose that <i>p</i> and <i>q</i> are not both true, and that <i>p</i>. Then not <i>q</i>.

**Proof.**

This follows from <i>p</i> and the fact that <i>p</i> and <i>q</i> are not both true.

## order

Let <i>a</i> and <i>b</i> be natural numbers. Suppose that <i>a</i> &lt; <i>b</i> and <i>b</i> ≠ 5. Then <i>b</i> ≰ <i>a</i> and 5 ≠ <i>b</i>.

**Proof.**

This follows from `Nat.not_le_of_lt`, <i>a</i> &lt; <i>b</i> and <i>b</i> ≠ 5.

**What the lemmas say.**

- `Nat.not_le_of_lt`: Let <i>a</i> and <i>b</i> be natural numbers. Suppose that <i>a</i> &lt; <i>b</i>. Then <i>b</i> ≰ <i>a</i>.

## composed

Let <i>α</i> and <i>β</i> be sets, and let <i>f</i> be a function from <i>α</i> to <i>β</i>. Suppose that <i>f</i> is injective. Let <i>g</i> be a function from <i>β</i> to <i>α</i>. Suppose that <i>g</i> is injective. Then <i>g</i> ∘ <i>f</i> is injective.

**Proof.**

This follows from the fact that <i>f</i> is injective and the fact that <i>g</i> is injective.

## unknown

Let <i>n</i> be a natural number. Then `twice`(<i>n</i>) equals 2 · <i>n</i>.

**Proof.**

By the definition, it is enough to show that <i>n</i> + <i>n</i> = 2 · <i>n</i>. This follows by linear arithmetic.

## steps

Let <i>a</i>, <i>b</i> and <i>c</i> be natural numbers. Suppose that <i>a</i> ≤ <i>b</i> and <i>b</i> ≤ <i>c</i>. Then <i>a</i> ≤ <i>c</i> and 0 ≤ <i>a</i>.

**Proof.**

- **Step 1.** <i>a</i> ≤ <i>c</i>. *Why:* This follows from `Nat.le_trans`, <i>a</i> ≤ <i>b</i> and <i>b</i> ≤ <i>c</i>.

- **Step 2.** For every natural number <i>n</i>, 0 ≤ <i>n</i>. *Why:* This follows from `Nat.zero_le`.

It remains to show that <i>a</i> ≤ <i>c</i> and 0 ≤ <i>a</i>. This follows from step 1 and step 2.

**What the lemmas say.**

- `Nat.le_trans`: Let <i>n</i>, <i>m</i> and <i>k</i> be natural numbers. Suppose that <i>n</i> ≤ <i>m</i> and <i>m</i> ≤ <i>k</i>. Then <i>n</i> ≤ <i>k</i>.
- `Nat.zero_le`: Let <i>n</i> be a natural number. Then 0 ≤ <i>n</i>.

## cases_or

Let <i>p</i>, <i>q</i> and <i>r</i> be statements. Suppose that <i>p</i> or <i>q</i>, that if <i>p</i>, then <i>r</i>, and that if <i>q</i>, then <i>r</i>. Then <i>r</i>.

**Proof.**

By the fact that <i>p</i> or <i>q</i>, there are two cases.

- Suppose that <i>p</i>. This follows from <i>p</i> and the fact that if <i>p</i>, then <i>r</i>.

- Suppose that <i>q</i>. This follows from <i>q</i> and the fact that if <i>q</i>, then <i>r</i>.

## witness

Suppose that there is a natural number <i>n</i> such that 5 &lt; <i>n</i> and <i>n</i> &lt; 7 (<i>h</i>). Then there is a natural number <i>n</i> &lt; 7.

**Proof.**

By <i>h</i>, we get a natural number <i>m</i> with 5 &lt; <i>m</i> and <i>m</i> &lt; 7.

We use <i>m</i>. This has the required properties, which follows from <i>m</i> &lt; 7.

## by_induction

Let <i>n</i> be a natural number. Then 0 + <i>n</i> = <i>n</i>.

**Proof.**

We use induction on <i>n</i>.

- The case `zero`. We show that 0 + 0 = 0. This follows from the definitions.

- The case `succ`. Let <i>k</i> be a natural number. Suppose that 0 + <i>k</i> = <i>k</i>. We show that 0 + (<i>k</i> + 1) = <i>k</i> + 1. This follows from `Nat.add_assoc` and 0 + <i>k</i> = <i>k</i>, by rewriting.

**What the lemmas say.**

- `Nat.add_assoc`: Let <i>n</i>, <i>m</i> and <i>k</i> be natural numbers. Then <i>n</i> + <i>m</i> + <i>k</i> = <i>n</i> + (<i>m</i> + <i>k</i>).

## Tree

An element of `Tree` is one of these:

- `leaf`
- `node`, with elements <i>a</i> and <i>a'</i> of `Tree`

## Tree.size

Let <i>a</i> be an element of `Tree`. We define `Tree.size`(<i>a</i>), a natural number, by:

- `Tree.size`(`Tree.leaf`) equals 1
- `Tree.size`(`Tree.node`(<i>a</i>, <i>b</i>)) equals `Tree.size`(<i>a</i>) + `Tree.size`(<i>b</i>)

## same_names

Let <i>t</i> be an element of `Tree`. Then 0 is less than `Tree.size`(<i>t</i>).

**Proof.**

We use induction on <i>t</i>.

- The case `leaf`. We show that 0 is less than `Tree.size`(`Tree.leaf`). This follows from `Nat.one_pos`.

- The case `node`. Let <i>a</i> and <i>a'</i> be elements of `Tree`. Suppose that 0 is less than `Tree.size`(<i>a</i>) (<i>h</i>). We show that 0 is less than `Tree.size`(`Tree.node`(<i>a</i>, <i>a'</i>)). This follows from `Nat.add_pos_left` and <i>h</i>.

**What the lemmas say.**

- `Nat.one_pos`: 0 &lt; 1.
- `Nat.add_pos_left`: Let <i>m</i> be a natural number. Suppose that 0 &lt; <i>m</i>. Let <i>n</i> be a natural number. Then 0 &lt; <i>m</i> + <i>n</i>.

## chain

Let <i>a</i>, <i>b</i> and <i>c</i> be natural numbers. Suppose that <i>a</i> = <i>b</i> and <i>b</i> &lt; <i>c</i>. Then <i>a</i> &lt; <i>c</i>.

**Proof.**

We go from one side to the other:

- <i>a</i> = <i>b</i>, as we know.

- &lt; <i>c</i>, as we know.

## contradiction

Let <i>n</i> be a natural number. Suppose that 0 ≮ <i>n</i>. Then <i>n</i> = 0.

**Proof.**

Suppose that <i>n</i> ≠ 0. We show that there is a contradiction. This follows from <i>n</i> ≠ 0, `Nat.eq_zero_of_not_pos` and 0 ≮ <i>n</i>.

**What the lemmas say.**

- `Nat.eq_zero_of_not_pos`: Let <i>n</i> be a natural number. Suppose that 0 ≮ <i>n</i>. Then <i>n</i> = 0.

## both_ways

Let <i>a</i> and <i>b</i> be natural numbers. Then <i>a</i> = <i>b</i> if and only if <i>b</i> = <i>a</i>.

**Proof.**

There are two parts.

- If <i>a</i> = <i>b</i>, then <i>b</i> = <i>a</i>. Suppose that <i>a</i> = <i>b</i>. This follows from <i>a</i> = <i>b</i>.

- If <i>b</i> = <i>a</i>, then <i>a</i> = <i>b</i>. Suppose that <i>b</i> = <i>a</i>. This follows from <i>b</i> = <i>a</i>.

## finds

Let <i>a</i>, <i>b</i>, <i>c</i> and <i>d</i> be natural numbers. Suppose that <i>a</i> ≤ <i>b</i> and <i>c</i> ≤ <i>d</i>. Then <i>a</i> &lt; <i>b</i> + 2 and <i>c</i> ≤ <i>d</i>.

**Proof.**

- **Step 1.** <i>a</i> &lt; <i>b</i> + 1. *Why:* This follows from <i>a</i> ≤ <i>b</i>, by linear arithmetic.

- **Step 2.** <i>a</i> &lt; <i>b</i> + 2. *Why:* This follows from <i>a</i> ≤ <i>b</i>, by linear arithmetic.

It remains to show that <i>a</i> &lt; <i>b</i> + 2 and <i>c</i> ≤ <i>d</i>. This follows from step 2 and <i>c</i> ≤ <i>d</i>.

## not_written

Let <i>p</i> be a property of natural numbers. Suppose that for every natural number <i>n</i> with 5 &lt; <i>n</i>, <i>p</i>(<i>n</i>) and <i>p</i>(<i>n</i> + 1) (<i>h</i>). Let <i>n</i> be a natural number. Suppose that 5 &lt; <i>n</i>. Then <i>p</i>(<i>n</i>) and <i>p</i>(<i>n</i> + 1).

**Proof.**

This follows from <i>h</i>.

## replaced

Let <i>l</i> and <i>l'</i> be lists of natural numbers. Suppose that there is a list <i>t</i> of natural numbers such that <i>l</i> ++ <i>t</i> = <i>l'</i> (<i>h</i>). Then \|<i>l</i>\| ≤ \|<i>l'</i>\|.

**Proof.**

By <i>h</i>, we get a list <i>t</i> of natural numbers.

Here <i>l'</i> = <i>l</i> ++ <i>t</i>. It is enough to show that \|<i>l</i>\| ≤ \|<i>l</i> ++ <i>t</i>\|. By `List.length_append` and rewriting, it is enough to show that \|<i>l</i>\| ≤ \|<i>l</i>\| + \|<i>t</i>\|. This follows from `Nat.le_add_right`.

**What the lemmas say.**

- `List.length_append`: Let <i>α</i> be a set, and let <i>as</i> and <i>bs</i> be lists of elements of <i>α</i>. Then \|<i>as</i> ++ <i>bs</i>\| = \|<i>as</i>\| + \|<i>bs</i>\|.
- `Nat.le_add_right`: Let <i>n</i> and <i>k</i> be natural numbers. Then <i>n</i> ≤ <i>n</i> + <i>k</i>.

## replaced_case

Let <i>n</i> be a natural number. Suppose that <i>n</i> = 0 or 5 &lt; <i>n</i>. Then <i>n</i> = 0 or 4 &lt; <i>n</i>.

**Proof.**

By the fact that <i>n</i> = 0 or 5 &lt; <i>n</i>, there are two cases.

- Here <i>n</i> = 0. We show that 0 = 0 or 4 &lt; 0. This follows from the definitions.

- Suppose that 5 &lt; <i>n</i>. This follows from `Nat.lt_of_succ_lt` and 5 &lt; <i>n</i>.

**What the lemmas say.**

- `Nat.lt_of_succ_lt`: Let <i>n</i> and <i>m</i> be natural numbers. Suppose that <i>n</i> + 1 &lt; <i>m</i>. Then <i>n</i> &lt; <i>m</i>.

## same_label

Let <i>a</i> and <i>b</i> be natural numbers. Suppose that <i>a</i> &lt; <i>b</i> and <i>b</i> &lt; 7. Then <i>a</i> &lt; 7.

**Proof.**

This follows from `Nat.lt_trans`, <i>a</i> &lt; <i>b</i> and <i>b</i> &lt; 7.

**What the lemmas say.**

- `Nat.lt_trans`: Let <i>n</i>, <i>m</i> and <i>k</i> be natural numbers. Suppose that <i>n</i> &lt; <i>m</i> and <i>m</i> &lt; <i>k</i>. Then <i>n</i> &lt; <i>k</i>.
