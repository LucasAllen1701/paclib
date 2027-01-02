import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.Tactic.Ring
import Paclib.GroupTheory.GroupExtension.Basic
import Paclib.Tactic.Gen.RepeatsBatch

/-!
# Examples for `#repeats` (docs/repeats.md)

Run by CI with `lake env lean scripts/gen/RepeatsExamples.lean`.
-/

namespace Paclib.RepeatsExamples

/-! ## A proof that does the same for `a` and for `b` -/

theorem sq_add_sq_pos {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) : 2 ≤ a ^ 2 + b ^ 2 := by
  have h_a : 1 ≤ a ^ 2 := by
    rcases lt_or_gt_of_ne ha with h | h
    · nlinarith
    · nlinarith
  have h_b : 1 ≤ b ^ 2 := by
    rcases lt_or_gt_of_ne hb with h | h
    · nlinarith
    · nlinarith
  linarith

/--
Paclib.RepeatsExamples.sq_add_sq_pos: 2 steps

One lemma for h_a, h_b:
  ∀ {a : ℤ}, a ≠ 0 → 1 ≤ a ^ 2

Two halves, with a ↔ b:
  h_a / h_b
-/
#guard_msgs (substring := true) in
#repeats sq_add_sq_pos

/-! ## Two `let`s that are one construction, although one is about a kernel and one about a range -/

theorem two_restrictions {G H : Type*} [Group G] [Group H] (f : G →* G) (g : G →* H) (hk : ∀ x ∈ g.ker, f x ∈ g.ker) (hr : ∀ x ∈ f.range, f x ∈ f.range) :
    ∃ (k : g.ker →* g.ker) (r : f.range →* f.range), (∀ x, (k x : G) = f x) ∧ ∀ x, (r x : G) = f x := by
  let k : g.ker →* g.ker := (f.comp g.ker.subtype).codRestrict g.ker fun x => hk x x.2
  let r : f.range →* f.range := (f.comp f.range.subtype).codRestrict f.range fun x => hr x x.2
  exact ⟨k, r, fun _ => rfl, fun _ => rfl⟩

/--
One construction for k, r:
  fun G [Group G] S f h_1 => (f.comp S.subtype).codRestrict S h_1
The library builds these in the same way: MonoidHom.mrangeRestrict, MonoidHom.rangeRestrict, MonoidHom.restrict
-/
#guard_msgs (substring := true) in
#repeats two_restrictions

/-! ## Nothing repeats -/

theorem no_repeat {a b : ℕ} (h : a < b) : a * a < b * b := by
  have h₁ : a * a ≤ a * b := Nat.mul_le_mul_left a h.le
  have h₂ : a * b < b * b := Nat.mul_lt_mul_of_pos_right h (by omega)
  exact h₁.trans_lt h₂

/--
Nothing in it repeats.
-/
#guard_msgs (substring := true) in
#repeats no_repeat

/-! ## The proof that this was made for -/

/--
The same fact each time, but a lemma would save little: h_a, h_a', h_b, h_b'; h_ab, h_ab'; h_range, h_range'; h_r, h_r'

One construction for k, k', r, r':
  fun L [Group L] S L' [Group L'] a S_1 h_1 => (a.comp S.subtype).codRestrict S_1 h_1
The library builds these in the same way: MonoidHom.mrangeRestrict, MonoidHom.rangeRestrict, MonoidHom.restrict

Two halves, with L ↔ L', M ↔ M', a ↔ a', f ↔ f', b ↔ b':
  h_k / h_k', h_ker / h_ker', h_q / h_q', h_ne_zero / h_ne_zero', h_a / h_a', h_ab / h_ab', h_range / h_range', h_r / h_r'
Hypotheses without a partner: hf : f.range.index ≠ 0
-/
#guard_msgs (substring := true) in
#repeats Paclib.MonoidHom.relIndex_range_ker_mul_of_finite_ker

end Paclib.RepeatsExamples
