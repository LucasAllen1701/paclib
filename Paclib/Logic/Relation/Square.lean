/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

`Relation.Square.of_wellFounded` is adapted from https://github.com/leanprover/cslib (v4.36.0, commit 22b3963), Apache 2.0:
Copyright (c) 2025 Fabrizio Montesi and Thomas Waring.
-/
import Mathlib.Logic.Relation
import Mathlib.Order.CompleteLattice.Basic

/-!
# Squares of relations

"If `x` steps to `y` and to `z`, then some `w` completes the square":

```
    x ── r ──▶ y
    │          ┊
    s          s'
    ▼          ▼
    z ┄┄ r' ┄▶ w
```

The four relations are variables here, and so are the four types. Confluence, commutation and simulation all say this, for different
sides of the square:

| Property | `r` | `s` | `s'` | `r'` |
|---|---|---|---|---|
| diamond property | `r` | `r` | `r` | `r` |
| confluence | `r*` | `r*` | `r*` | `r*` |
| local confluence | `r` | `r` | `r*` | `r*` |
| strong confluence | `r` | `r` | `r⁼` | `r*` |
| `R` is a simulation | `R` | steps of the first system | steps of the second | `R` |

With two relations, the first four are the properties of commuting. In [CSLib](https://github.com/leanprover/cslib) these are eleven
definitions, and `CaseStudies/CSLib/Squares.lean` links each of them to this one, with Mathlib's `Relation.Fibration`.

See [confluence](https://en.wikipedia.org/wiki/Confluence_(abstract_rewriting)),
[simulation](https://en.wikipedia.org/wiki/Simulation_preorder), and Baader and Nipkow, *Term Rewriting and All That*, chapter 2.

## Main definitions

* `Paclib.Relation.Square r s s' r'`: whenever `r x y` and `s x z`, there is `w` with `s' y w` and `r' z w`.

## Proved once

* `Square.symm`, `Square.mono`: exchange the two directions, and change the sides.
* `Square.comp_left`, `Square.comp_right`: squares can be pasted next to each other. For simulations: they compose.
* `Square.sup_left`, `Square.sup_right`: unions.
* `Square.reflTransGen_left`, `Square.reflTransGen_right`: from one step to many, on one side. For simulations: runs are simulated too.
* `Square.reflTransGen_left_of_reflTransGen`: the same when a step is followed up to a run. Semi-confluence gives confluence.
* `Square.reflTransGen`: from one step to many, on both sides. The diamond property gives confluence.
* `Square.reflTransGen_of_reflGen`: strong confluence gives confluence.
* `Square.of_wellFounded`: Newman's lemma.
* `Square.acc_swap`: a simulation reflects termination.
-/

namespace Paclib

open _root_.Relation

variable {α β γ δ ε ζ : Type*}

/-- Whenever `r x y` and `s x z`, there is `w` with `s' y w` and `r' z w`. -/
def Relation.Square (r : α → β → Prop) (s : α → γ → Prop) (s' : β → δ → Prop) (r' : γ → δ → Prop) : Prop :=
  ∀ ⦃x y z⦄, r x y → s x z → ∃ w, s' y w ∧ r' z w

namespace Relation.Square

variable {r : α → β → Prop} {s : α → γ → Prop} {s' : β → δ → Prop} {r' : γ → δ → Prop}

theorem symm (h : Square r s s' r') : Square s r r' s' :=
  fun _ _ _ hs hr => (h hr hs).imp fun _ => And.symm

theorem mono {r₂ : α → β → Prop} {s₂ : α → γ → Prop} {s₂' : β → δ → Prop} {r₂' : γ → δ → Prop} (h : Square r s s' r')
    (hr : r₂ ≤ r) (hs : s₂ ≤ s) (hs' : s' ≤ s₂') (hr' : r' ≤ r₂') : Square r₂ s₂ s₂' r₂' :=
  fun _ _ _ hxy hxz => (h (hr _ _ hxy) (hs _ _ hxz)).imp fun _ => And.imp (hs' _ _) (hr' _ _)

/-- Two squares side by side make a square. -/
theorem comp_left {q : β → ε → Prop} {t : ε → ζ → Prop} {q' : δ → ζ → Prop} (h : Square r s s' r') (hq : Square q s' t q') :
    Square (Comp r q) s t (Comp r' q') := by
  intro x y z ⟨u, hxu, huy⟩ hxz
  show ∃ w, t y w ∧ Comp r' q' z w
  obtain ⟨v, huv, hzv⟩ := h hxu hxz
  obtain ⟨w, hyw, hvw⟩ := hq huy huv
  exact ⟨w, hyw, v, hzv, hvw⟩

/-- Two squares on top of each other make a square. -/
theorem comp_right {q : γ → ε → Prop} {t : ε → ζ → Prop} {q' : δ → ζ → Prop} (h : Square r s s' r') (hq : Square r' q q' t) :
    Square r (Comp s q) (Comp s' q') t :=
  (h.symm.comp_left hq.symm).symm

theorem sup_left {r₂ : α → β → Prop} (h : Square r s s' r') (h₂ : Square r₂ s s' r') : Square (r ⊔ r₂) s s' r' :=
  fun _ _ _ hxy hxz => hxy.elim (h · hxz) (h₂ · hxz)

theorem sup_right {s₂ : α → γ → Prop} (h : Square r s s' r') (h₂ : Square r s₂ s' r') : Square r (s ⊔ s₂) s' r' :=
  (h.symm.sup_left h₂.symm).symm

/-- If each step of `s` follows a step of `r`, then it follows a run of `r`. -/
theorem reflTransGen_left {r : α → α → Prop} {s : α → β → Prop} {r' : β → β → Prop} (h : Square r s s r') :
    Square (ReflTransGen r) s s (ReflTransGen r') := by
  intro x y z hxy hxz
  have h_exists_and_reflTransGen {b c : α} (hab : r b c) (ih : ∃ w, s b w ∧ ReflTransGen r' z w) : ∃ w, s c w ∧ ReflTransGen r' z w := by
    obtain ⟨u, hau, hzu⟩ := ih
    obtain ⟨w, hbw, huw⟩ := h hab hau
    exact ⟨w, hbw, hzu.tail huw⟩
  show ∃ w, s y w ∧ ReflTransGen r' z w
  induction hxy with
  | refl => exact ⟨z, hxz, .refl⟩
  | tail _ hab ih => exact h_exists_and_reflTransGen hab ih

/-- It is enough that `s` follows each step of `r` up to a run. With the runs of a relation as `s`, semi-confluence gives confluence. -/
theorem reflTransGen_left_of_reflTransGen {r : α → α → Prop} {s : α → β → Prop} {r' : β → β → Prop}
    (h : Square r s s (ReflTransGen r')) : Square (ReflTransGen r) s s (ReflTransGen r') := by
  simpa only [reflTransGen_eq_self] using h.reflTransGen_left

/-- If a relation follows each step, then it follows a run. A simulation is such a relation. -/
theorem reflTransGen_right {r : α → β → Prop} {s : α → α → Prop} {s' : β → β → Prop} (h : Square r s s' r) :
    Square r (ReflTransGen s) (ReflTransGen s') r :=
  h.symm.reflTransGen_left.symm

variable {r s : α → α → Prop}

/-- If two relations commute, then so do their runs. The diamond property gives confluence. -/
theorem reflTransGen (h : Square r s s r) : Square (ReflTransGen r) (ReflTransGen s) (ReflTransGen s) (ReflTransGen r) :=
  h.reflTransGen_left.reflTransGen_right

/-- Strong confluence gives confluence, for two relations. -/
theorem reflTransGen_of_reflGen (h : Square r s (ReflGen s) (ReflTransGen r)) :
    Square (ReflTransGen r) (ReflTransGen s) (ReflTransGen s) (ReflTransGen r) := by
  have h_refl (x y : α) (hxy : r x y) : ∃ w, ReflGen s y w ∧ ReflTransGen r x w := ⟨y, .refl, .single hxy⟩
  have h_reflGen : Square r (ReflGen s) (ReflGen s) (ReflTransGen r) := fun x y z hxy hxz => by
    cases hxz with
    | refl => exact h_refl x y hxy
    | single hxz => exact h hxy hxz
  show Square (ReflTransGen r) (ReflTransGen s) (ReflTransGen s) (ReflTransGen r)
  simpa only [reflTransGen_reflGen] using h_reflGen.reflTransGen_left_of_reflTransGen.reflTransGen_right

/-- Newman's lemma for two relations: if no run of `r` and `s` together goes on for ever, then it is enough that single steps commute up to
runs. (CSLib: `LocallyCommute.commute_of_terminating_sup`) -/
theorem of_wellFounded (h : Square r s (ReflTransGen s) (ReflTransGen r)) (wf : WellFounded (Function.swap (r ⊔ s))) :
    Square (ReflTransGen r) (ReflTransGen s) (ReflTransGen s) (ReflTransGen r) := by
  have h_of_steps {x y y' z z' : α} (ih : ∀ x', (r ⊔ s) x x' → ∀ ⦃y z⦄, ReflTransGen r x' y → ReflTransGen s x' z →
      ∃ w, ReflTransGen s y w ∧ ReflTransGen r z w) (hxy' : r x y') (hy'y : ReflTransGen r y' y) (hxz' : s x z')
      (hz'z : ReflTransGen s z' z) : ∃ w, ReflTransGen s y w ∧ ReflTransGen r z w := by
    obtain ⟨u, hy'u, hz'u⟩ := h hxy' hxz'
    obtain ⟨v, hyv, huv⟩ := ih y' (.inl hxy') hy'y hy'u
    obtain ⟨w, hvw, hzw⟩ := ih z' (.inr hxz') (hz'u.trans huv) hz'z
    exact ⟨w, hyv.trans hvw, hzw⟩
  intro x
  have h_exists_reflTransGen (x : α)
      (ih : ∀ x', (r ⊔ s) x x' → ∀ ⦃y z⦄, ReflTransGen r x' y → ReflTransGen s x' z →
        ∃ w, ReflTransGen s y w ∧ ReflTransGen r z w) :
      ∀ ⦃y z : α⦄, ReflTransGen r x y → ReflTransGen s x z → ∃ w, ReflTransGen s y w ∧ ReflTransGen r z w :=
    fun y z hxy hxz => match hxy.cases_head, hxz.cases_head with
      | .inl h_eq, _ => ⟨z, h_eq ▸ hxz, .refl⟩
      | _, .inl h_eq => ⟨y, .refl, h_eq ▸ hxy⟩
      | .inr ⟨_, hxy', hy'y⟩, .inr ⟨_, hxz', hz'z⟩ => h_of_steps ih hxy' hy'y hxz' hz'z
  show ∀ ⦃y z⦄, ReflTransGen r x y → ReflTransGen s x z → ∃ w, ReflTransGen s y w ∧ ReflTransGen r z w
  induction x using wf.induction with
  | _ x ih => exact h_exists_reflTransGen x ih

/-- A simulation reflects termination: if `y` simulates `x` and no run from `y` goes on for ever, then none from `x` does. -/
theorem acc_swap {r : α → β → Prop} {s : α → α → Prop} {s' : β → β → Prop} (h : Square r s s' r) {x : α} {y : β} (hxy : r x y)
    (hy : Acc (Function.swap s') y) : Acc (Function.swap s) x := by
  have h_acc_swap (y : β) (ih : ∀ (y_1 : β), Function.swap s' y_1 y → ∀ {x : α}, r x y_1 → Acc (Function.swap s) x) (x : α)
      (hxy : r x y) : Acc (Function.swap s) x :=
    ⟨_, fun z hxz => let ⟨w, hyw, hzw⟩ := h hxy hxz; ih w hyw hzw⟩
  show Acc (Function.swap s) x
  induction hy generalizing x with
  | intro y _ ih => exact h_acc_swap y ih x hxy

end Relation.Square

end Paclib
