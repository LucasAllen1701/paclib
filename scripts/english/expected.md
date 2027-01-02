## Set

Let <i>α</i> be a set. We write the set of subsets of <i>α</i> for <i>α</i> → (the set of truth values).

## setOf

Let <i>α</i> be a set, and let <i>p</i> be a property of elements of <i>α</i>. We define {<i>x</i> \| <i>p</i>(<i>x</i>)}, a subset of <i>α</i>, to be <i>p</i>.

## instMembershipSet

Let <i>α</i> be a set. Then `Membership` holds for <i>α</i> and the set of subsets of <i>α</i>.

## instHasSubsetSet

Let <i>α</i> be a set. Then `HasSubset` holds for the set of subsets of <i>α</i>.

## SupSet

Let <i>α</i> be a set. We say that <i>α</i> has a supremum for each subset if:

- a function from (the set of subsets of <i>α</i>) to <i>α</i> <i>sSup</i>

## iSup

Let <i>α</i> be a set that has a supremum for each subset, let <i>ι</i> be a set, and let <i>f</i> be a function from <i>ι</i> to <i>α</i>. We define ⋁<sub><i>i</i></sub> <i>f</i>(<i>i</i>), an element of <i>α</i>, to be ⋁ {<i>a</i> \| there exists <i>i</i> ∈ <i>ι</i> such that <i>f</i>(<i>i</i>) = <i>a</i>}.

## LinearOrder

Let <i>α</i> be a set. We say that <i>α</i> is a linearly ordered set if:

- <i>α</i> has a relation ≤

## Submodule.mkQ

Let <i>M</i> and <i>Q</i> be sets, let <i>N</i> be a function from <i>M</i> to <i>Q</i>, and let <i>x</i> ∈ <i>M</i>. We define the class of <i>x</i> modulo <i>N</i>, an element of <i>Q</i>, to be <i>N</i>(<i>x</i>).

## LinearMap.lsmul

Let <i>R</i> and <i>M</i> be sets, and let <i>a</i> and <i>x</i> be natural numbers. We define `lsmul` <i>R</i> <i>M</i> <i>a</i> <i>x</i>, a natural number, to be <i>a</i> · <i>x</i>.

## Module.End

Let <i>R</i> and <i>M</i> be sets. We write the set of <i>R</i>-linear maps from <i>M</i> to itself for <i>M</i> → <i>M</i>.

## Polynomial.aeval

Let <i>R</i> and <i>A</i> be sets, let <i>x</i> ∈ <i>A</i>, and let <i>p</i> be a list of elements of <i>R</i>. We define <i>p</i>(<i>x</i>), an element of <i>A</i>, to be <i>x</i>.

## twice

Let <i>n</i> be a natural number. We define `twice` <i>n</i>, a natural number, to be <i>n</i> + <i>n</i>.

## tri

Let <i>a</i> be a natural number. We define `tri` <i>a</i>, a natural number, by:

- `tri` 0 = 0
- `tri` (<i>n</i> + 1) = `tri` <i>n</i> + (<i>n</i> + 1)

## Box

An element of `Box` consists of:

- a natural number <i>size</i>
- 0 &lt; <i>size</i>

## Small

Let <i>a</i> be a natural number. The statement that `Small` holds for <i>a</i> is defined by these rules, and holds only if they give it:

- `Small` holds for 0
- `Small` holds for 1

## for_all

Let <i>f</i> be a function from ℕ to ℕ, and let <i>m</i> be a natural number. Suppose that for every natural number <i>n</i>, <i>f</i>(<i>n</i>) ≤ <i>n</i>. Then <i>f</i>(<i>m</i>) ≤ <i>m</i>.

**Proof.**

This holds since for every natural number <i>n</i>, we have <i>f</i>(<i>n</i>) ≤ <i>n</i>.

## exists_gt

Let <i>n</i> be a natural number. Then there exists a natural number <i>m</i> such that <i>n</i> &lt; <i>m</i>.

**Proof.**

Take <i>n</i> + 1. By theorem `Nat.lt_succ_self`, this has the required properties.

**What the lemmas say.**

- `Nat.lt_succ_self`: Let <i>n</i> be a natural number. Then <i>n</i> &lt; <i>n</i> + 1.

## not_both

Let <i>p</i> and <i>q</i> be statements. Suppose that <i>p</i>, and <i>p</i> and <i>q</i> are not both true. Then <i>q</i> is false.

**Proof.**

This holds since <i>p</i>, and <i>p</i> and <i>q</i> are not both true.

## order

Let <i>a</i> and <i>b</i> be natural numbers. Suppose that <i>a</i> &lt; <i>b</i> and <i>b</i> ≠ 5. Then <i>b</i> ≰ <i>a</i> and 5 ≠ <i>b</i>.

**Proof.**

This follows from theorem `Nat.not_le_of_lt`, since <i>a</i> &lt; <i>b</i> and <i>b</i> ≠ 5.

**What the lemmas say.**

- `Nat.not_le_of_lt`: Let <i>a</i> and <i>b</i> be natural numbers. Suppose that <i>a</i> &lt; <i>b</i>. Then <i>b</i> ≰ <i>a</i>.

## composed

Let <i>α</i> and <i>β</i> be sets, let <i>f</i> be a function from <i>α</i> to <i>β</i>, and let <i>g</i> be a function from <i>β</i> to <i>α</i>. Suppose that <i>f</i> and <i>g</i> are injective. Then <i>g</i> ∘ <i>f</i> is injective.

**Proof.**

This holds since <i>f</i> and <i>g</i> are injective.

## unknown

Let <i>n</i> be a natural number. Then `twice` <i>n</i> = 2 · <i>n</i>.

**Proof.**

This follows by a direct calculation.

## steps

Let <i>a</i>, <i>b</i> and <i>c</i> be natural numbers. Suppose that <i>a</i> ≤ <i>b</i> and <i>b</i> ≤ <i>c</i>. Then <i>a</i> ≤ <i>c</i> and 0 ≤ <i>a</i>.

**Proof.**

Since <i>a</i> ≤ <i>b</i> and <i>b</i> ≤ <i>c</i>, by theorem `Nat.le_trans`, we have <i>a</i> ≤ <i>c</i>.

By theorem `Nat.zero_le`, we have 0 ≤ <i>a</i>.

Therefore, we have <i>a</i> ≤ <i>c</i> and 0 ≤ <i>a</i>.

**What the lemmas say.**

- `Nat.le_trans`: Let <i>n</i>, <i>m</i> and <i>k</i> be natural numbers. Suppose that <i>n</i> ≤ <i>m</i> and <i>m</i> ≤ <i>k</i>. Then <i>n</i> ≤ <i>k</i>.
- `Nat.zero_le`: Let <i>n</i> be a natural number. Then 0 ≤ <i>n</i>.

## cases_or

Let <i>p</i>, <i>q</i> and <i>r</i> be statements. Suppose that <i>p</i> or <i>q</i>, if <i>p</i>, then <i>r</i>, and if <i>q</i>, then <i>r</i>. Then <i>r</i>.

**Proof.**

Since <i>p</i> or <i>q</i>, there are two cases.

If <i>p</i>, then since if <i>p</i>, then <i>r</i>, we have <i>r</i>.

If <i>q</i>, then since if <i>q</i>, then <i>r</i>, we have <i>r</i>.

## witness

Suppose that there exists a natural number <i>n</i> such that 5 &lt; <i>n</i> and <i>n</i> &lt; 7. Then there exists a natural number <i>n</i> &lt; 7.

**Proof.**

By assumption, there exists a natural number <i>m</i> such that 5 &lt; <i>m</i> and <i>m</i> &lt; 7.

Take <i>m</i>. Since <i>m</i> &lt; 7, this has the required properties.

## by_induction

Let <i>n</i> be a natural number. Then 0 + <i>n</i> = <i>n</i>.

**Proof.**

We use induction on <i>n</i>.

For the base case, we have 0 + 0 = 0.

For the induction step, let <i>k</i> be a natural number with 0 + <i>k</i> = <i>k</i>. Then 0 + (<i>k</i> + 1) = <i>k</i> + 1, as required.

## Tree

An element of `Tree` is one of these:

- `leaf`
- `node`, with <i>a</i>, <i>a'</i> ∈ `Tree`

## Tree.size

Let <i>a</i> ∈ `Tree`. We define `size` <i>a</i>, a natural number, by:

- `size` `leaf` = 1
- `size` (`node` <i>a</i> <i>b</i>) = `size` <i>a</i> + `size` <i>b</i>

## same_names

Let <i>t</i> ∈ `Tree`. Then 0 &lt; `size` <i>t</i>.

**Proof.**

We use induction on <i>t</i>.

In the case `leaf`, we have 0 &lt; `size` `leaf`.

In the case `node`, let <i>a</i>, <i>a'</i> ∈ `Tree` with 0 &lt; `size` <i>a</i>. Then by theorem `Nat.add_pos_left`, we have 0 &lt; `size` (`node` <i>a</i> <i>a'</i>), as required.

**What the lemmas say.**

- `Nat.add_pos_left`: Let <i>m</i> be a natural number, and let <i>n</i> be a natural number. Suppose that 0 &lt; <i>m</i>. Then 0 &lt; <i>m</i> + <i>n</i>.

## chain

Let <i>a</i>, <i>b</i> and <i>c</i> be natural numbers. Suppose that <i>a</i> = <i>b</i> and <i>b</i> &lt; <i>c</i>. Then <i>a</i> &lt; <i>c</i>.

**Proof.**

We have

```text
a = b                                                        (by assumption)
  < c.                                                       (by assumption)
```

## contradiction

Let <i>n</i> be a natural number. Suppose that 0 ≮ <i>n</i>. Then <i>n</i> = 0.

**Proof.**

It is enough to show that <i>n</i> = 0. If <i>n</i> ≠ 0, then since 0 ≮ <i>n</i>, by theorem `Nat.eq_zero_of_not_pos`, we have <i>n</i> = 0, a contradiction.

**What the lemmas say.**

- `Nat.eq_zero_of_not_pos`: Let <i>n</i> be a natural number. Suppose that 0 ≮ <i>n</i>. Then <i>n</i> = 0.

## both_ways

Let <i>a</i> and <i>b</i> be natural numbers. Then <i>a</i> = <i>b</i> if and only if <i>b</i> = <i>a</i>.

**Proof.**

If <i>a</i> = <i>b</i>, then <i>b</i> = <i>a</i>.

For the other direction, if <i>b</i> = <i>a</i>, then <i>a</i> = <i>b</i>, as required.

## finds

Let <i>a</i>, <i>b</i>, <i>c</i> and <i>d</i> be natural numbers. Suppose that <i>a</i> ≤ <i>b</i> and <i>c</i> ≤ <i>d</i>. Then <i>a</i> &lt; <i>b</i> + 2 and <i>c</i> ≤ <i>d</i>.

**Proof.**

Since <i>a</i> ≤ <i>b</i>, we have <i>a</i> &lt; <i>b</i> + 1.

Since <i>a</i> ≤ <i>b</i>, we have <i>a</i> &lt; <i>b</i> + 2.

Therefore, we have <i>a</i> &lt; <i>b</i> + 2 and <i>c</i> ≤ <i>d</i>.

## not_written

Let <i>p</i> be a property of natural numbers, and let <i>n</i> be a natural number. Suppose that 5 &lt; <i>n</i>, and for every natural number <i>n</i> with 5 &lt; <i>n</i>, we have <i>p</i>(<i>n</i>) and <i>p</i>(<i>n</i> + 1). Then <i>p</i>(<i>n</i>) and <i>p</i>(<i>n</i> + 1).

**Proof.**

This holds since for every natural number <i>n</i> with 5 &lt; <i>n</i>, we have <i>p</i>(<i>n</i>) and <i>p</i>(<i>n</i> + 1).

## replaced

Let <i>l</i> and <i>l'</i> be lists of natural numbers. Suppose that there exists a list <i>t</i> of natural numbers such that <i>l</i> ++ <i>t</i> = <i>l'</i>. Then \|<i>l</i>\| ≤ \|<i>l'</i>\|.

**Proof.**

By assumption, there exists a list <i>t</i> of natural numbers such that <i>l'</i> = <i>l</i> ++ <i>t</i>.

It is enough to show that \|<i>l</i>\| ≤ \|<i>l</i> ++ <i>t</i>\|. We have

```text
|l| ≤ |l| + |t|                                        (by Nat.le_add_right)
    = |l ++ t|.                                      (by List.length_append)
```

**What the lemmas say.**

- `List.length_append`: Let <i>α</i> be a set, and let <i>as</i> and <i>bs</i> be lists of elements of <i>α</i>. Then \|<i>as</i> ++ <i>bs</i>\| = \|<i>as</i>\| + \|<i>bs</i>\|.
- `Nat.le_add_right`: Let <i>n</i> and <i>k</i> be natural numbers. Then <i>n</i> ≤ <i>n</i> + <i>k</i>.

## replaced_case

Let <i>n</i> be a natural number. Suppose that <i>n</i> = 0 or 5 &lt; <i>n</i>. Then <i>n</i> = 0 or 4 &lt; <i>n</i>.

**Proof.**

Since <i>n</i> = 0 or 5 &lt; <i>n</i>, there are two cases.

If <i>n</i> = 0, then 0 = 0 or 4 &lt; 0.

If 5 &lt; <i>n</i>, then by theorem `Nat.lt_of_succ_lt`, we have <i>n</i> = 0 or 4 &lt; <i>n</i>.

**What the lemmas say.**

- `Nat.lt_of_succ_lt`: Let <i>n</i> and <i>m</i> be natural numbers. Suppose that <i>n</i> + 1 &lt; <i>m</i>. Then <i>n</i> &lt; <i>m</i>.

## same_label

Let <i>a</i> and <i>b</i> be natural numbers. Suppose that <i>a</i> &lt; <i>b</i> and <i>b</i> &lt; 7. Then <i>a</i> &lt; 7.

**Proof.**

This follows from theorem `Nat.lt_trans`, since <i>a</i> &lt; <i>b</i> and <i>b</i> &lt; 7.

**What the lemmas say.**

- `Nat.lt_trans`: Let <i>n</i>, <i>m</i> and <i>k</i> be natural numbers. Suppose that <i>n</i> &lt; <i>m</i> and <i>m</i> &lt; <i>k</i>. Then <i>n</i> &lt; <i>k</i>.

## directions

Let <i>P</i> be a property of natural numbers. Then for every natural number <i>n</i> with 5 &lt; <i>n</i>, we have <i>P</i>(<i>n</i>), if and only if for every natural number <i>n</i>, <i>P</i>(<i>n</i> + 6).

**Proof.**

Let <i>n</i> be a natural number. Suppose that for every natural number <i>n</i> with 5 &lt; <i>n</i>, we have <i>P</i>(<i>n</i>). Then <i>P</i>(<i>n</i> + 6).

For the other direction, let <i>n</i> be a natural number with 5 &lt; <i>n</i>. Suppose that for every natural number <i>n</i>, <i>P</i>(<i>n</i> + 6). We show that <i>P</i>(<i>n</i>). Since 5 &lt; <i>n</i>, there exists a natural number <i>k</i> such that <i>n</i> = <i>k</i> + 6.

It is enough to show that <i>P</i>(<i>k</i> + 6), which holds since for every natural number <i>n</i>, we have <i>P</i>(<i>n</i> + 6), as required.

## in_a_case

Let <i>a</i> and <i>b</i> be natural numbers. Suppose that <i>a</i> &lt; <i>b</i> or <i>b</i> &lt; <i>a</i>. Then <i>a</i> ≠ <i>b</i>.

**Proof.**

Since <i>a</i> &lt; <i>b</i> or <i>b</i> &lt; <i>a</i>, there are two cases.

If <i>a</i> &lt; <i>b</i>, then by theorem `Nat.ne_of_lt`, we have <i>a</i> ≠ <i>b</i>.

If <i>b</i> &lt; <i>a</i>, then by theorem `Nat.lt_irrefl`, we have <i>a</i> ≠ <i>b</i>.

**What the lemmas say.**

- `Nat.ne_of_lt`: Let <i>a</i> and <i>b</i> be natural numbers. Suppose that <i>a</i> &lt; <i>b</i>. Then <i>a</i> ≠ <i>b</i>.
- `Nat.lt_irrefl`: Let <i>n</i> be a natural number. Then <i>n</i> ≮ <i>n</i>.

## notes

Let <i>a</i>, <i>b</i>, <i>c</i> and <i>d</i> be natural numbers. Suppose that <i>a</i> ≤ <i>b</i> and <i>c</i> ≤ <i>d</i>. Then <i>a</i> · <i>c</i> + 1 ≤ <i>b</i> · <i>d</i> + 1.

**Proof.**

We have

```text
a · c + 1 ≤ b · c + 1                                          (since a ≤ b)
          ≤ b · d + 1.                                         (since c ≤ d)
```

**What the lemmas say.**

- `Nat.succ_le_succ`: Let <i>n</i> and <i>m</i> be natural numbers. Suppose that <i>n</i> ≤ <i>m</i>. Then <i>n</i> + 1 ≤ <i>m</i> + 1.
- `Nat.mul_le_mul_right`: Let <i>n</i>, <i>m</i> and <i>k</i> be natural numbers. Suppose that <i>n</i> ≤ <i>m</i>. Then <i>n</i> · <i>k</i> ≤ <i>m</i> · <i>k</i>.
- `Nat.mul_le_mul_left`: Let <i>n</i>, <i>m</i> and <i>k</i> be natural numbers. Suppose that <i>n</i> ≤ <i>m</i>. Then <i>k</i> · <i>n</i> ≤ <i>k</i> · <i>m</i>.

## numbers

Let <i>f</i> and <i>g</i> be functions from ℕ to ℕ, and let <i>a</i> be a natural number. Suppose that for all natural numbers <i>firstNumber</i> and <i>secondNumber</i> with <i>firstNumber</i> &lt; <i>secondNumber</i>, we have

> <i>f</i>(<i>firstNumber</i>) + <i>g</i>(<i>firstNumber</i>) &lt; <i>f</i>(<i>secondNumber</i>) + <i>g</i>(<i>secondNumber</i>) (1).

Then

> <i>f</i>(<i>a</i>) + <i>g</i>(<i>a</i>) &lt; <i>f</i>(<i>a</i> + 2) + <i>g</i>(<i>a</i> + 2).

**Proof.**

By (1) and theorem `Nat.lt_succ_self`, we have

> <i>f</i>(<i>a</i>) + <i>g</i>(<i>a</i>) &lt; <i>f</i>(<i>a</i> + 1) + <i>g</i>(<i>a</i> + 1).

By (1) and theorem `Nat.lt_succ_self`, we have

> <i>f</i>(<i>a</i> + 1) + <i>g</i>(<i>a</i> + 1) &lt; <i>f</i>(<i>a</i> + 2) + <i>g</i>(<i>a</i> + 2).

It remains to show that <i>f</i>(<i>a</i>) + <i>g</i>(<i>a</i>) &lt; <i>f</i>(<i>a</i> + 2) + <i>g</i>(<i>a</i> + 2), but this follows from theorem `Nat.lt_trans`, since <i>f</i>(<i>a</i>) + <i>g</i>(<i>a</i>) &lt; <i>f</i>(<i>a</i> + 1) + <i>g</i>(<i>a</i> + 1) and <i>f</i>(<i>a</i> + 1) + <i>g</i>(<i>a</i> + 1) &lt; <i>f</i>(<i>a</i> + 2) + <i>g</i>(<i>a</i> + 2).

**What the lemmas say.**

- `Nat.lt_succ_self`: Let <i>n</i> be a natural number. Then <i>n</i> &lt; <i>n</i> + 1.
- `Nat.lt_trans`: Let <i>n</i>, <i>m</i> and <i>k</i> be natural numbers. Suppose that <i>n</i> &lt; <i>m</i> and <i>m</i> &lt; <i>k</i>. Then <i>n</i> &lt; <i>k</i>.

## shadowed

Let <i>P</i> be a relation on ℕ, let <i>n</i> be a natural number, and let <i>m</i> be a natural number. Suppose that <i>n</i> = 0, and for every natural number <i>n</i> with <i>n</i> = 0, and every natural number <i>m</i>, we have <i>P</i>(<i>n</i>, <i>m</i>) (1). Then <i>P</i>(<i>n</i>, <i>m</i>).

**Proof.**

Let <i>n</i> be a natural number with <i>n</i> = 0, and let <i>m</i> be a natural number. Then by (1), we have <i>P</i>(<i>n</i>, <i>m</i>).

## same_name_again

Let <i>n</i> be a natural number. Suppose that 0 &lt; <i>n</i>. Then there exists a natural number <i>m</i> such that <i>n</i> = <i>m</i> + 1.

**Proof.**

If <i>n</i> = 0, then by theorem `Nat.lt_irrefl`, we have 0 ≮ 0, which contradicts 0 &lt; 0.

Let <i>n'</i> be a natural number. Suppose that <i>n</i> = <i>n'</i> + 1. We show that there exists a natural number <i>m</i> such that <i>n'</i> + 1 = <i>m</i> + 1. Take <i>n'</i>. This has the required properties.

**What the lemmas say.**

- `Nat.lt_irrefl`: Let <i>n</i> be a natural number. Then <i>n</i> ≮ <i>n</i>.

## each_case

Let <i>n</i> be a natural number. Suppose that <i>n</i> = 1 or <i>n</i> = 2. Then 0 &lt; <i>n</i>.

**Proof.**

If <i>n</i> = 1, then 0 &lt; 1.

If <i>n</i> = 2, then 0 &lt; 2.

## rewrites

Let <i>l</i> and <i>l'</i> be lists of natural numbers. Then

> \|`reverse` (<i>l</i> ++ <i>l'</i>)\| = \|<i>l'</i>\| + \|<i>l</i>\|,

where `reverse` (<i>l</i> ++ <i>l'</i>) is the reverse of <i>l</i> ++ <i>l'</i>.

**Proof.**

We have

```text
|reverse (l ++ l')| = |l ++ l'|                     (by List.length_reverse)
                    = |l| + |l'|                     (by List.length_append)
                    = |l'| + |l|.
```

**What the lemmas say.**

- `List.length_reverse`: Let <i>α</i> be a set, and let <i>as</i> be a list of elements of <i>α</i>. Then \|`reverse` <i>as</i>\| = \|<i>as</i>\|, where `reverse` <i>as</i> is the reverse of <i>as</i>.
- `List.length_append`: Let <i>α</i> be a set, and let <i>as</i> and <i>bs</i> be lists of elements of <i>α</i>. Then \|<i>as</i> ++ <i>bs</i>\| = \|<i>as</i>\| + \|<i>bs</i>\|.

## rewrites_right

Let <i>l</i> be a list of natural numbers, and let <i>n</i> be a natural number. Suppose that \|<i>l</i>\| = <i>n</i> + <i>n</i>. Then \|`reverse` <i>l</i>\| = 2 · <i>n</i>, where `reverse` <i>l</i> is the reverse of <i>l</i>.

**Proof.**

We have

```text
|reverse l| = |l|                                   (by List.length_reverse)
            = n + n                                      (since |l| = n + n)
            = 2 · n.
```

**What the lemmas say.**

- `List.length_reverse`: Let <i>α</i> be a set, and let <i>as</i> be a list of elements of <i>α</i>. Then \|`reverse` <i>as</i>\| = \|<i>as</i>\|, where `reverse` <i>as</i> is the reverse of <i>as</i>.

## induction_chain

Let <i>ls</i> be a list of lists of natural numbers. Then

> \|`flatten` <i>ls</i>\| = `sum` (`map` (<i>x</i> ↦ \|<i>x</i>\|) <i>ls</i>),

where `flatten` <i>ls</i> is the lists in <i>ls</i> joined together, `map` (<i>x</i> ↦ \|<i>x</i>\|) <i>ls</i> is the list of all \|<i>a</i>\| for <i>a</i> in <i>ls</i>, and `sum` (`map` (<i>x</i> ↦ \|<i>x</i>\|) <i>ls</i>) is the sum of `map` (<i>x</i> ↦ \|<i>x</i>\|) <i>ls</i>.

**Proof.**

We use induction on <i>ls</i>.

For the base case, we have

> \|`flatten` `nil`\| = `sum` (`map` (<i>x</i> ↦ \|<i>x</i>\|) `nil`).

Here `nil` is the empty list.

For the induction step, let <i>l</i> be a list of natural numbers, and let <i>ls</i> be a list of lists of natural numbers such that

> \|`flatten` <i>ls</i>\| = `sum` (`map` (<i>x</i> ↦ \|<i>x</i>\|) <i>ls</i>).

Then we have

```text
|flatten (l :: ls)|
  = |l ++ flatten ls|                                 (by List.flatten_cons)
  = |l| + |flatten ls|                               (by List.length_append)
  = |l| + sum (map (x ↦ |x|) ls)               (by the induction hypothesis)
  = sum (|l| :: map (x ↦ |x|) ls)                         (by List.sum_cons)
  = sum (map (x ↦ |x|) (l :: ls)),                        (by List.map_cons)
```

as required.

**What the lemmas say.**

- `List.flatten_cons`: Let <i>α</i> be a set, let <i>l</i> be a list of elements of <i>α</i>, and let <i>L</i> be a list of lists of elements of <i>α</i>. Then `flatten` (<i>l</i> :: <i>L</i>) = <i>l</i> ++ `flatten` <i>L</i>, where `flatten` <i>L</i> is the lists in <i>L</i> joined together.
- `List.length_append`: Let <i>α</i> be a set, and let <i>as</i> and <i>bs</i> be lists of elements of <i>α</i>. Then \|<i>as</i> ++ <i>bs</i>\| = \|<i>as</i>\| + \|<i>bs</i>\|.
- `List.map_cons`: Let <i>α</i> and <i>β</i> be sets, let <i>f</i> be a function from <i>α</i> to <i>β</i>, let <i>a</i> ∈ <i>α</i>, and let <i>l</i> be a list of elements of <i>α</i>. Then `map` <i>f</i> (<i>a</i> :: <i>l</i>) = <i>f</i>(<i>a</i>) :: `map` <i>f</i> <i>l</i>, where `map` <i>f</i> <i>l</i> is the list of all <i>f</i>(<i>a</i>) for <i>a</i> in <i>l</i>.
- `List.sum_cons`: Let <i>α</i> be a set that has an addition and has a zero, let <i>a</i> ∈ <i>α</i>, and let <i>l</i> be a list of elements of <i>α</i>. Then `sum` (<i>a</i> :: <i>l</i>) = <i>a</i> + `sum` <i>l</i>, where `sum` <i>l</i> is the sum of <i>l</i>.

## rewrites_claim

Let <i>l</i> and <i>l'</i> be lists of natural numbers. Suppose that <i>l</i> equals the reverse of <i>l'</i>. Then the reverse of <i>l</i> equals <i>l'</i>.

**Proof.**

This follows from theorem `List.reverse_eq_iff`, since <i>l</i> equals the reverse of <i>l'</i>.

**What the lemmas say.**

- `List.reverse_eq_iff`: Let <i>α</i> be a set, and let <i>as</i> and <i>bs</i> be lists of elements of <i>α</i>. Then the reverse of <i>as</i> equals <i>bs</i> if and only if <i>as</i> equals the reverse of <i>bs</i>.

## condition

Let <i>α</i> be a set that has at most one element, let <i>β</i> be a set, let <i>f</i> be a function from <i>β</i> to <i>α</i>, and let <i>x</i>, <i>y</i> ∈ <i>β</i>. Then <i>f</i>(<i>x</i>) = <i>f</i>(<i>y</i>).

**Proof.**

This follows from theorem `Subsingleton.elim`, since <i>α</i> has at most one element.

**What the lemmas say.**

- `Subsingleton.elim`: Let <i>α</i> be a set that has at most one element, and let <i>a</i>, <i>b</i> ∈ <i>α</i>. Then <i>a</i> = <i>b</i>.

## order_of_steps

Let <i>f</i> be a function from ℕ to ℕ, and let <i>n</i> be a natural number. Suppose that <i>n</i> = 0, and for every natural number <i>x</i>,

> <i>f</i>(<i>x</i>) = <i>x</i> · <i>x</i> + 2 · <i>x</i> + 1 + <i>n</i> · <i>n</i> · <i>n</i> (1).

Then (there exists a natural number <i>y</i> such that for every natural number <i>x</i> with <i>x</i> = <i>y</i>, we have <i>f</i>(<i>x</i>) = 1) and 0 &lt; <i>n</i> + 1.

**Proof.**

By (1), we have

> <i>f</i>(0) = 0 · 0 + 2 · 0 + 1 + <i>n</i> · <i>n</i> · <i>n</i>.

Therefore, since <i>n</i> = 0, for every natural number <i>x</i> with <i>x</i> = 0, we have <i>f</i>(<i>x</i>) = 1.

It remains to show that (there exists a natural number <i>y</i> such that for every natural number <i>x</i> with <i>x</i> = <i>y</i>, we have <i>f</i>(<i>x</i>) = 1) and 0 &lt; <i>n</i> + 1, but this holds since 0 &lt; <i>n</i> + 1 by theorem `Nat.succ_pos`, and for every natural number <i>x</i> with <i>x</i> = 0, we have <i>f</i>(<i>x</i>) = 1.

**What the lemmas say.**

- `Nat.succ_pos`: Let <i>n</i> be a natural number. Then 0 &lt; <i>n</i> + 1.

## exist_two

Let <i>s</i> be a subset of ℕ, and let <i>f</i> be a function from ℕ to ℕ. Suppose that if for every natural number <i>n</i>, <i>f</i>(<i>n</i>) ∈ <i>s</i>, then there exist <i>i</i> ∈ <i>s</i> and <i>j</i> ∉ <i>s</i> such that <i>f</i>(<i>i</i>) = <i>j</i> (1), and for every natural number <i>n</i>, <i>f</i>(<i>n</i>) ∈ <i>s</i>. Then there exist <i>i</i> ∈ <i>s</i> and <i>j</i> ∉ <i>s</i> such that <i>f</i>(<i>i</i>) = <i>j</i>.

**Proof.**

This follows from (1), since for every natural number <i>n</i>, we have <i>f</i>(<i>n</i>) ∈ <i>s</i>.

## base_case

Let <i>f</i> be a function from ℕ to ℕ, and let <i>n</i> and <i>m</i> be natural numbers. Suppose that <i>n</i> ≤ <i>m</i>, and for every natural number <i>n</i>, <i>f</i>(<i>n</i>) ≤ <i>f</i>(<i>n</i> + 1). Then <i>f</i>(<i>n</i>) &lt; <i>f</i>(<i>m</i>) + 1.

**Proof.**

- We show that for all natural numbers <i>a</i> and <i>b</i> such that `Nat.le` holds for <i>a</i> and <i>b</i> and 0 &lt; <i>f</i>(<i>a</i>), we have 0 &lt; <i>f</i>(<i>b</i>). We use induction on the proof that `Nat.le` holds for <i>a</i> and <i>b</i>.

  - For the base case, <i>b</i> = <i>a</i>, and we have 0 &lt; <i>f</i>(<i>a</i>) by assumption.

  - For the induction step, let <i>m'</i> be a natural number such that `Nat.le` holds for <i>a</i> and <i>m'</i> and 0 &lt; <i>f</i>(<i>m'</i>). Then since for every natural number <i>n</i>, we have <i>f</i>(<i>n</i>) ≤ <i>f</i>(<i>n</i> + 1), by theorem `Nat.lt_of_lt_of_le`, we have 0 &lt; <i>f</i>(<i>m'</i> + 1).

  This proves the claim.

- We show that <i>f</i>(<i>n</i>) ≤ <i>f</i>(<i>m</i>). We use induction on the proof that `Nat.le` holds for <i>n</i> and <i>m</i>.

  - For the base case, <i>m</i> = <i>n</i>, and by theorem `Nat.le_refl`, we have <i>f</i>(<i>n</i>) ≤ <i>f</i>(<i>n</i>).

  - For the induction step, let <i>m'</i> be a natural number such that `Nat.le` holds for <i>n</i> and <i>m'</i> and <i>f</i>(<i>n</i>) ≤ <i>f</i>(<i>m'</i>). Then since for every natural number <i>n</i>, we have <i>f</i>(<i>n</i>) ≤ <i>f</i>(<i>n</i> + 1), by theorem `Nat.le_trans`, we have <i>f</i>(<i>n</i>) ≤ <i>f</i>(<i>m'</i> + 1).

  This proves the claim.

It remains to show that <i>f</i>(<i>n</i>) &lt; <i>f</i>(<i>m</i>) + 1, but this follows from theorem `Nat.lt_succ_of_le`, since <i>f</i>(<i>n</i>) ≤ <i>f</i>(<i>m</i>).

**What the lemmas say.**

- `Nat.lt_of_lt_of_le`: Let <i>n</i>, <i>m</i> and <i>k</i> be natural numbers. Suppose that <i>n</i> &lt; <i>m</i> and <i>m</i> ≤ <i>k</i>. Then <i>n</i> &lt; <i>k</i>.
- `Nat.le_refl`: Let <i>n</i> be a natural number. Then <i>n</i> ≤ <i>n</i>.
- `Nat.le_trans`: Let <i>n</i>, <i>m</i> and <i>k</i> be natural numbers. Suppose that <i>n</i> ≤ <i>m</i> and <i>m</i> ≤ <i>k</i>. Then <i>n</i> ≤ <i>k</i>.
- `Nat.lt_succ_of_le`: Let <i>n</i> and <i>m</i> be natural numbers. Suppose that <i>n</i> ≤ <i>m</i>. Then <i>n</i> &lt; <i>m</i> + 1.

## contradicts

Let <i>n</i> be a natural number. Suppose that <i>n</i> ≮ 5. Then <i>n</i> ≰ 4.

**Proof.**

If <i>n</i> ≤ 4, then by theorem `Nat.lt_succ_of_le`, we have <i>n</i> &lt; 5, a contradiction.

**What the lemmas say.**

- `Nat.lt_succ_of_le`: Let <i>n</i> and <i>m</i> be natural numbers. Suppose that <i>n</i> ≤ <i>m</i>. Then <i>n</i> &lt; <i>m</i> + 1.

## letter

Let <i>r</i> be a relation on ℕ, and let <i>n</i>, <i>a</i> and <i>b</i> be natural numbers. Suppose that <i>n</i> and <i>a</i> are coprime, <i>n</i> and <i>b</i> are not coprime, and for every subset <i>s</i> of ℕ such that there exists <i>i</i> ∈ <i>s</i> and there exists <i>j</i> ∉ <i>s</i>, there exist <i>i</i> ∈ <i>s</i> and <i>j</i> ∉ <i>s</i> such that <i>r</i>(<i>i</i>, <i>j</i>) (1). Then there exist a natural number <i>x</i> such that <i>n</i> and <i>x</i> are coprime, and a natural number <i>y</i> such that <i>r</i>(<i>x</i>, <i>y</i>).

**Proof.**

Let <i>T</i> be the set of all natural numbers <i>k</i> such that <i>n</i> and <i>k</i> are coprime. Then since <i>a</i> ∈ <i>T</i> and <i>b</i> ∉ <i>T</i>, by (1) for <i>T</i>, there exist <i>x</i> ∈ <i>T</i> and a natural number <i>y</i> such that <i>r</i>(<i>x</i>, <i>y</i>).

Take <i>x</i> and <i>y</i>. Since <i>x</i> ∈ <i>T</i> and <i>r</i>(<i>x</i>, <i>y</i>), this has the required properties.

## condition_stays

Let <i>f</i> be a function from ℕ to ℕ, and let <i>n</i> be a natural number. Suppose that <i>f</i>(<i>n</i>) &lt; <i>f</i>(<i>n</i> + 1). Then <i>f</i>(<i>n</i>) + 1 ≤ <i>f</i>(<i>n</i> + 1) and <i>f</i>(<i>n</i>) ≤ <i>f</i>(<i>n</i> + 1).

**Proof.**

By theorem `Nat.succ_le_of_lt`, for all natural numbers <i>A</i> and <i>u</i> with <i>A</i> &lt; <i>u</i>, we have <i>A</i> + 1 ≤ <i>u</i>.

It remains to show that <i>f</i>(<i>n</i>) + 1 ≤ <i>f</i>(<i>n</i> + 1) and <i>f</i>(<i>n</i>) ≤ <i>f</i>(<i>n</i> + 1), but this follows from theorem `Nat.le_of_lt`, since <i>f</i>(<i>n</i>) &lt; <i>f</i>(<i>n</i> + 1), and for all natural numbers <i>A</i> and <i>u</i> with <i>A</i> &lt; <i>u</i>, we have <i>A</i> + 1 ≤ <i>u</i>.

**What the lemmas say.**

- `Nat.succ_le_of_lt`: Let <i>n</i> and <i>m</i> be natural numbers. Suppose that <i>n</i> &lt; <i>m</i>. Then <i>n</i> + 1 ≤ <i>m</i>.
- `Nat.le_of_lt`: Let <i>n</i> and <i>m</i> be natural numbers. Suppose that <i>n</i> &lt; <i>m</i>. Then <i>n</i> ≤ <i>m</i>.

## cases_of_iff

Let <i>n</i> and <i>m</i> be natural numbers. Suppose that <i>n</i> = <i>m</i>. Then <i>n</i> &lt; 5 if and only if <i>m</i> &lt; 5.

**Proof.**

If <i>n</i> &lt; 5, then since <i>n</i> = <i>m</i>, we have that <i>n</i> &lt; 5 if and only if <i>m</i> &lt; 5.

If <i>n</i> ≮ 5, then since <i>n</i> = <i>m</i>, we have that <i>n</i> &lt; 5 if and only if <i>m</i> &lt; 5.

## joins

Let <i>α</i> be a set that has a supremum for each subset and has a relation ≤, let <i>β</i> be a linearly ordered set that has a supremum for each subset, let <i>s</i> be a subset of ℕ, let <i>p</i> be a property of natural numbers, let <i>N</i> be a function from ℕ to <i>α</i>, and let <i>f</i> be a function from ℕ to <i>β</i>. Suppose that ⋁<sub><i>i</i> ∈ <i>s</i></sub> <i>N</i>(<i>i</i>) ≤ ⋁<sub><i>i</i> : ¬<i>p</i>(<i>i</i>)</sub> <i>N</i>(<i>i</i>) and sup<sub><i>i</i></sub> <i>f</i>(<i>i</i>) ≤ <i>f</i>(0). Then sup<sub><i>i</i></sub> <i>f</i>(<i>i</i>) ≤ <i>f</i>(0) and ⋁<sub><i>i</i> ∈ <i>s</i></sub> <i>N</i>(<i>i</i>) ≤ ⋁<sub><i>i</i> : ¬<i>p</i>(<i>i</i>)</sub> <i>N</i>(<i>i</i>).

**Proof.**

This holds since ⋁<sub><i>i</i> ∈ <i>s</i></sub> <i>N</i>(<i>i</i>) ≤ ⋁<sub><i>i</i> : ¬<i>p</i>(<i>i</i>)</sub> <i>N</i>(<i>i</i>) and sup<sub><i>i</i></sub> <i>f</i>(<i>i</i>) ≤ <i>f</i>(0).

## subsets

Let <i>α</i> be a set, let <i>f</i> be a function from (the set of subsets of <i>α</i>) to ℕ, and let <i>s</i> be a subset of <i>α</i>. Suppose that there exists a subset <i>t</i> ⊆ <i>s</i> such that for every subset <i>u</i> ⊆ <i>s</i> with <i>f</i>(<i>u</i>) ≠ 0, we have <i>f</i>(<i>u</i>) ≤ <i>f</i>(<i>t</i>). Then there exists a subset <i>t</i> ⊆ <i>s</i> such that for every subset <i>u</i> ⊆ <i>s</i> with <i>f</i>(<i>u</i>) ≠ 0, we have <i>f</i>(<i>u</i>) ≤ <i>f</i>(<i>t</i>).

**Proof.**

This holds since there exists a subset <i>t</i> ⊆ <i>s</i> such that for every subset <i>u</i> ⊆ <i>s</i> with <i>f</i>(<i>u</i>) ≠ 0, we have <i>f</i>(<i>u</i>) ≤ <i>f</i>(<i>t</i>).

## number_or_not

Let <i>f</i> and <i>g</i> be functions from ℕ to ℕ, and let <i>m</i> be a natural number. Suppose that <i>g</i>(<i>m</i>) = <i>f</i>(<i>m</i>), 0 &lt; <i>m</i>, and for every natural number <i>k</i>, <i>f</i>(<i>k</i>) &lt; <i>g</i>(<i>k</i>). Then <i>m</i> = 0 and <i>f</i>(1) + <i>f</i>(1) ≤ <i>g</i>(1) + <i>f</i>(1).

**Proof.**

Since for every natural number <i>k</i>, we have <i>f</i>(<i>k</i>) &lt; <i>g</i>(<i>k</i>), for all natural numbers <i>k</i> and <i>j</i> with <i>j</i> ≤ <i>f</i>(<i>k</i>) and 0 &lt; <i>k</i>, we have <i>j</i> + <i>f</i>(<i>k</i>) &lt; <i>g</i>(<i>k</i>) + <i>j</i> (1).

Therefore, by theorem `Nat.le_of_lt`, for all natural numbers <i>k</i> and <i>j</i> with <i>j</i> ≤ <i>f</i>(<i>k</i>) and 0 &lt; <i>k</i>, we have <i>j</i> + <i>f</i>(<i>k</i>) ≤ <i>g</i>(<i>k</i>) + <i>j</i>.

Therefore, by theorem `Nat.le_refl`, for every natural number <i>k</i> with 0 &lt; <i>k</i>, we have <i>f</i>(<i>k</i>) + <i>f</i>(<i>k</i>) ≤ <i>g</i>(<i>k</i>) + <i>f</i>(<i>k</i>).

It is enough to derive a contradiction. Since <i>g</i>(<i>m</i>) = <i>f</i>(<i>m</i>) and 0 &lt; <i>m</i>, by theorems `Nat.le_trans`, `Nat.le_of_eq`, `Nat.le_add_left` and `Nat.zero_le`, we have <i>g</i>(<i>m</i>) + 0 ≤ 0 + <i>f</i>(<i>m</i>), which contradicts (1).

**What the lemmas say.**

- `Nat.add_lt_add_right`: Let <i>n</i> and <i>m</i> be natural numbers, and let <i>k</i> be a natural number. Suppose that <i>n</i> &lt; <i>m</i>. Then <i>n</i> + <i>k</i> &lt; <i>m</i> + <i>k</i>.
- `Nat.le_of_lt`: Let <i>n</i> and <i>m</i> be natural numbers. Suppose that <i>n</i> &lt; <i>m</i>. Then <i>n</i> ≤ <i>m</i>.
- `Nat.le_refl`: Let <i>n</i> be a natural number. Then <i>n</i> ≤ <i>n</i>.
- `Nat.zero_le`: Let <i>n</i> be a natural number. Then 0 ≤ <i>n</i>.
- `Nat.le_trans`: Let <i>n</i>, <i>m</i> and <i>k</i> be natural numbers. Suppose that <i>n</i> ≤ <i>m</i> and <i>m</i> ≤ <i>k</i>. Then <i>n</i> ≤ <i>k</i>.
- `Nat.le_of_eq`: Let <i>n</i> and <i>m</i> be natural numbers. Suppose that <i>n</i> = <i>m</i>. Then <i>n</i> ≤ <i>m</i>.
- `Nat.le_add_left`: Let <i>n</i> and <i>m</i> be natural numbers. Then <i>n</i> ≤ <i>m</i> + <i>n</i>.

## quotient_maps

Let <i>α</i> be a set, let <i>N</i> and <i>L</i> be functions from <i>α</i> to ℕ, let <i>x</i> ∈ <i>α</i>, and let <i>π</i> be a natural number. Suppose that 2 · <i>σ</i>(<i>x</i>) &lt; <i>ρ</i>(<i>x</i>) and <i>π</i> = 0, where <i>σ</i> : <i>α</i> → ℕ is the quotient map, and <i>ρ</i> : <i>α</i> → ℕ is the quotient map. Then <i>π</i> = 0 and 2 · <i>σ</i>(<i>x</i>) &lt; <i>ρ</i>(<i>x</i>).

**Proof.**

This holds since 2 · <i>σ</i>(<i>x</i>) &lt; <i>ρ</i>(<i>x</i>) and <i>π</i> = 0.

## multiplication

Let <i>x</i>, <i>a</i> and <i>b</i> be natural numbers. Suppose that for every natural number <i>n</i>, <i>n</i> · <i>b</i> = <i>b</i>. Then there exists a natural number <i>n</i> such that <i>T</i><sub><i>n</i></sub>(<i>b</i>) = <i>b</i>, where <i>T</i><sub><i>n</i></sub> : ℕ → ℕ is the map <i>y</i> ↦ <i>n</i> · <i>y</i>.

**Proof.**

Since for every natural number <i>n</i>, we have <i>n</i> · <i>b</i> = <i>b</i>, we have <i>T</i><sub><i>a</i></sub>(<i>b</i>) = <i>b</i>.

Therefore, since for every natural number <i>n</i>, we have <i>n</i> · <i>b</i> = <i>b</i>, we have <i>T</i><sub><i>a</i></sub>(<i>b</i>) = <i>b</i> and <i>T</i><sub><i>x</i></sub>(<i>b</i>) = <i>b</i>.

Take <i>a</i>. Since <i>T</i><sub><i>a</i></sub>(<i>b</i>) = <i>b</i> and <i>T</i><sub><i>x</i></sub>(<i>b</i>) = <i>b</i>, this has the required properties.

## polynomial_at

Let <i>α</i> be a set, let <i>p</i> be a list of natural numbers, let <i>f</i> be a ℕ-linear map from <i>α</i> to itself, and let <i>n</i> be a natural number. Suppose that <i>p</i>(<i>f</i>) = <i>f</i> and <i>p</i>(<i>n</i>) = <i>n</i>. Here <i>p</i>(<i>f</i>) = ∑<sub><i>k</i></sub> <i>a</i><sub><i>k</i></sub> · <i>f</i><sup><i>k</i></sup> for <i>p</i> = ∑<sub><i>k</i></sub> <i>a</i><sub><i>k</i></sub> · <i>x</i><sup><i>k</i></sup>, where <i>f</i><sup><i>k</i></sup> is <i>f</i> applied <i>k</i> times. Then <i>p</i>(<i>n</i>) = <i>n</i> and <i>p</i>(<i>f</i>) = <i>f</i>.

**Proof.**

This holds since <i>p</i>(<i>f</i>) = <i>f</i> and <i>p</i>(<i>n</i>) = <i>n</i>.
