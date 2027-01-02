/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.
-/
import Mathlib.Algebra.Ring.CompTypeclasses
import Mathlib.Order.DirectedInverseSystem
import Mathlib.Order.Hom.Basic

/-!
# Systems of rings

A `RingSystem` is a family of rings `R i` with a ring homomorphism `R i →+* R j` whenever `i ≤ j`, such that `R i →+* R i` is the
identity and composing two of the homomorphisms gives the third. The index type only needs a preorder, so `i ≤ j` and `j ≤ i` can
both hold for different `i` and `j`. The two homomorphisms are then inverse to each other.

Mathlib states the hypotheses of semilinear maps one pair or triple of homomorphisms at a time, with the classes `RingHomInvPair` and
`RingHomCompTriple`. Both are cases of a system, and so are the longer lists of them that its theorems have (docs/ring-systems.md):

| Hypotheses | The index type |
|---|---|
| `RingHomCompTriple σ₁₂ σ₂₃ σ₁₃` | `1 ≤ 2 ≤ 3` |
| `RingHomInvPair σ₁₂ σ₂₁` | `1 ≤ 2 ≤ 1` |
| three rings with maps both ways | three elements, each `≤` the others |

`CaseStudies/Bundles/Rings.lean` proves this. The homomorphisms of a system are instances of both classes, so Mathlib's theorems about
semilinear maps apply to a system as they are. For `RingHomInvPair`, Lean has to know both `i ≤ j` and `j ≤ i`, as `Fact`s.
`CaseStudies/Bundles/Semilinear.lean` has theorems of Mathlib for systems, and gets the originals back from them.

The laws are Mathlib's `DirectedSystem`, which is about functions. A system is also a functor from `I` to the category of semirings.

## Main definitions

* `RingSystem R`: a system on the rings `R i`.
* `RingSystem.instRingHomCompTriple`, `RingSystem.instRingHomInvPair`: the links to Mathlib's classes.
* `RingSystem.comap`: a system on `I` gives one on every `J` with a monotone map to `I`.
* `RingSystem.ofRingEquiv`: rings that are all identified with one ring form a system in which every pair has a map.
-/

namespace Paclib

/-- A family of rings with compatible homomorphisms `R i →+* R j` for `i ≤ j`. -/
@[ext (iff := false)]
structure RingSystem {I : Type*} [Preorder I] (R : I → Type*) [∀ i, Semiring (R i)] where
  /-- the homomorphism from `R i` to `R j` -/
  map : ∀ ⦃i j⦄, i ≤ j → R i →+* R j
  map_self : ∀ i, map (le_refl i) = RingHom.id (R i)
  map_comp_map : ∀ ⦃i j k⦄ (hij : i ≤ j) (hjk : j ≤ k), (map hjk).comp (map hij) = map (hij.trans hjk)

namespace RingSystem

variable {I J : Type*} [Preorder I] [Preorder J] {R : I → Type*} [∀ i, Semiring (R i)] (S : RingSystem R) {i j k : I}

/-! ## The links to Mathlib -/

/-- The laws are those of Mathlib's `DirectedSystem`. -/
instance directedSystem : DirectedSystem R (fun _ _ h ↦ S.map h) where
  map_self i x := RingHom.congr_fun (S.map_self i) x
  map_map _ _ _ hij hjk x := RingHom.congr_fun (S.map_comp_map hij hjk) x

/-- Ring homomorphisms that form a directed system in Mathlib's sense are a system of rings. -/
def ofDirectedSystem (f : ∀ ⦃i j⦄, i ≤ j → R i →+* R j) [h : DirectedSystem R (fun _ _ h ↦ f h)] : RingSystem R where
  map := f
  map_self i := RingHom.ext (h.map_self (i := i))
  map_comp_map _ _ _ hij hjk := RingHom.ext (h.map_map hij hjk)

theorem ringHomCompTriple (hij : i ≤ j) (hjk : j ≤ k) (hik : i ≤ k) : RingHomCompTriple (S.map hij) (S.map hjk) (S.map hik) :=
  ⟨S.map_comp_map hij hjk⟩

theorem ringHomInvPair (hij : i ≤ j) (hji : j ≤ i) : RingHomInvPair (S.map hij) (S.map hji) :=
  ⟨(S.map_comp_map hij hji).trans (S.map_self i), (S.map_comp_map hji hij).trans (S.map_self j)⟩

/-- Lean finds the third homomorphism of a triple. The priority is low, so that for `i ≤ j ≤ i` it finds the identity first. -/
instance (priority := low) instRingHomCompTriple (hij : i ≤ j) (hjk : j ≤ k) :
    RingHomCompTriple (S.map hij) (S.map hjk) (S.map (hij.trans hjk)) :=
  S.ringHomCompTriple _ _ _

/-- Lean finds the inverse of a homomorphism when it knows that `i ≤ j` and `j ≤ i`. -/
instance instRingHomInvPair [hij : Fact (i ≤ j)] [hji : Fact (j ≤ i)] : RingHomInvPair (S.map hij.out) (S.map hji.out) :=
  S.ringHomInvPair _ _

/-! ## Constructions -/

/-- Two indices with `i ≤ j` and `j ≤ i` have isomorphic rings. -/
def ringEquiv (hij : i ≤ j) (hji : j ≤ i) : R i ≃+* R j :=
  have := S.ringHomInvPair hij hji
  RingHomInvPair.toRingEquiv (S.map hij) (S.map hji)

/-- Pull a system back along a monotone map. -/
def comap (f : J →o I) : RingSystem (fun j ↦ R (f j)) where
  map _ _ h := S.map (f.monotone h)
  map_self j := S.map_self (f j)
  map_comp_map _ _ _ hij hjk := S.map_comp_map (f.monotone hij) (f.monotone hjk)

/-- Rings `R i` that are all identified with one ring `A`. Every pair of them has a map, whatever the order. -/
def ofRingEquiv {A : Type*} [Semiring A] (e : ∀ i, A ≃+* R i) : RingSystem R where
  map i j _ := ((e i).symm.trans (e j) : R i ≃+* R j)
  map_self i := by ext; simp
  map_comp_map i j k _ _ := by ext; simp

/-- When every pair of rings has a map, the system is one of these: all rings are identified with any one of them. -/
theorem eq_ofRingEquiv (h : ∀ i j : I, i ≤ j) (o : I) : S = ofRingEquiv fun i ↦ S.ringEquiv (h o i) (h i o) := by
  ext i j hij x
  exact (RingHom.congr_fun (S.map_comp_map (h i o) (h o j)) x).symm

/-! ## Systems on the natural numbers

A property of ring homomorphisms that composition keeps holds for the whole system when it holds from each ring to the next. -/

variable {A : ℕ → Type*} [∀ n, Semiring (A n)] (T : RingSystem A) {m n : ℕ}

instance ringHomSurjective_map [h : ∀ n : ℕ, RingHomSurjective (T.map n.le_succ)] (hmn : m ≤ n) : RingHomSurjective (T.map hmn) := by
  have h_self : RingHomSurjective (T.map (le_refl m)) := T.map_self m ▸ RingHomSurjective.ids
  have h_succ (n : ℕ) (hmn : m ≤ n) (ih : RingHomSurjective (T.map hmn)) : RingHomSurjective (T.map (hmn.trans n.le_succ)) :=
    RingHomSurjective.comp (σ₁₂ := T.map hmn) (σ₂₃ := T.map n.le_succ)
  show RingHomSurjective (T.map hmn)
  exact Nat.le_induction h_self h_succ n hmn

end RingSystem

end Paclib
