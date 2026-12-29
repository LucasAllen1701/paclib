/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/AxiomMath/Stacks (commit d759079), Apache 2.0.
-/
import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.RingTheory.Ideal.IdempotentFG
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.RingTheory.Spectrum.Prime.Topology`

## From Stacks

The lemmas marked "Stacks" are adapted from the `StacksCore` part of AxiomMath's formalization of the Stacks project, which is under the
Apache 2.0 licence, as paclib is. `docs/stacks.md` says how they were chosen.
-/

namespace Paclib

open _root_.PrimeSpectrum

section

variable {R : Type*} [CommSemiring R]

/-- `D(f)` is the whole spectrum exactly when `f` is a unit. (Stacks: `PrimeSpectrum.basicOpen_eq_top_iff_isUnit`, tag 00E0 (17)) -/
theorem PrimeSpectrum.basicOpen_eq_top_iff {f : R} : basicOpen f = ⊤ ↔ IsUnit f := by
  rw [← Ideal.span_singleton_eq_top, ← zeroLocus_empty_iff_eq_top, zeroLocus_span, ← TopologicalSpace.Opens.coe_eq_univ,
    basicOpen_eq_zeroLocus_compl, Set.compl_univ_iff]

/-- `D(u f) = D(f)` for a unit `u`. (Stacks: `PrimeSpectrum.basicOpen_eq_of_unit_mul`, tag 00E0 (13)) -/
theorem PrimeSpectrum.basicOpen_mul_of_isUnit {u : R} (hu : IsUnit u) (f : R) : basicOpen (u * f) = basicOpen f := by
  rw [basicOpen_mul, PrimeSpectrum.basicOpen_eq_top_iff.2 hu, top_inf_eq]

/-- A point outside `V(s)` is in some `D(f)` with `f` in `s`. Such a `D(f)` does not meet `V(s)`.
(Stacks: `PrimeSpectrum.exists_basicOpen_disjoint_zeroLocus`, tag 00E0 (14), for an ideal) -/
theorem PrimeSpectrum.exists_mem_basicOpen_disjoint {s : Set R} {p : PrimeSpectrum R} (hp : p ∉ zeroLocus s) :
    ∃ f ∈ s, p ∈ basicOpen f ∧ Disjoint (basicOpen f : Set (PrimeSpectrum R)) (zeroLocus s) := by
  have h_disjoint (f : R) (hf : f ∈ s) : Disjoint (basicOpen f : Set (PrimeSpectrum R)) (zeroLocus s) :=
    Set.disjoint_left.2 fun q hqf hqs => (mem_basicOpen f q).1 hqf (hqs hf)
  show ∃ f ∈ s, p ∈ basicOpen f ∧ Disjoint (basicOpen f : Set (PrimeSpectrum R)) (zeroLocus s)
  obtain ⟨f, hfs, hfp⟩ := Set.not_subset.1 hp
  exact ⟨f, hfs, (mem_basicOpen f p).2 hfp, h_disjoint f hfs⟩

/-- The union of the `D(f i)` is the complement of `V(f)`. (Stacks: `PrimeSpectrum.iUnion_basicOpen_eq_compl_zeroLocus`, tag 00E0 (16)) -/
theorem PrimeSpectrum.iUnion_coe_basicOpen {ι : Type*} (f : ι → R) :
    ⋃ i, (basicOpen (f i) : Set (PrimeSpectrum R)) = (zeroLocus (Set.range f))ᶜ := by
  simp [basicOpen_eq_zeroLocus_compl, ← Set.compl_iInter, ← zeroLocus_iUnion]

/-- A semiring is local if and only if its spectrum has exactly one closed point.
(Stacks: `isLocalRing_iff_existsUnique_isClosed_singleton`, tag 00E9) -/
theorem isLocalRing_iff_existsUnique_isClosed :
    IsLocalRing R ↔ ∃! p : PrimeSpectrum R, IsClosed ({p} : Set (PrimeSpectrum R)) := by
  have h_existsUnique (_ : IsLocalRing R) : ∃! p : PrimeSpectrum R, p.asIdeal.IsMaximal :=
    ⟨IsLocalRing.closedPoint R, IsLocalRing.maximalIdeal.isMaximal R, fun _ hq => PrimeSpectrum.ext (IsLocalRing.eq_maximalIdeal hq)⟩
  have h_isLocalRing (p : PrimeSpectrum R) (hp : p.asIdeal.IsMaximal) (h : ∀ q : PrimeSpectrum R, q.asIdeal.IsMaximal → q = p) :
      IsLocalRing R :=
    .of_unique_max_ideal ⟨p.asIdeal, hp, fun m hm => congrArg PrimeSpectrum.asIdeal (h ⟨m, hm.isPrime⟩ hm)⟩
  show IsLocalRing R ↔ ∃! p : PrimeSpectrum R, IsClosed ({p} : Set (PrimeSpectrum R))
  simp only [isClosed_singleton_iff_isMaximal]
  exact ⟨h_existsUnique, fun ⟨p, hp, h⟩ => h_isLocalRing p hp h⟩

/-- The spectrum of a semiring is preconnected if and only if `e * f = 0` and `e + f = 1` only hold when `e` or `f` is zero.
(Stacks: `PrimeSpectrum.preconnectedSpace_iff_mul_eq_zero_add_eq_one`, tag 00EF) -/
theorem PrimeSpectrum.preconnectedSpace_iff :
    PreconnectedSpace (PrimeSpectrum R) ↔ ∀ e f : R, e * f = 0 → e + f = 1 → e = 0 ∨ f = 0 := by
  have h_eq_zero (e f : R) (hmul : e * f = 0) (hadd : e + f = 1) (he : (basicOpen e : Set (PrimeSpectrum R)) = ∅) : e = 0 :=
    (IsIdempotentElem.of_mul_add hmul hadd).1.eq_zero_of_isNilpotent
      ((basicOpen_eq_bot_iff e).1 (TopologicalSpace.Opens.coe_eq_empty.1 he))
  have h_basicOpen (e f : R) (hmul : e * f = 0) (hadd : e + f = 1) (he : (basicOpen e : Set (PrimeSpectrum R)) = Set.univ) :
      (basicOpen f : Set (PrimeSpectrum R)) = ∅ := by
    rw [← Set.compl_univ, ← he, basicOpen_eq_zeroLocus_of_mul_add f e (mul_comm e f ▸ hmul) (add_comm e f ▸ hadd),
      basicOpen_eq_zeroLocus_compl, compl_compl]
  have h_eq_zero_or (h : ∀ s : Set (PrimeSpectrum R), IsClopen s → s = ∅ ∨ s = Set.univ) (e f : R) (hmul : e * f = 0)
      (hadd : e + f = 1) : e = 0 ∨ f = 0 :=
    (h _ (isClopen_basicOpen_of_mul_add e f hmul hadd)).imp (h_eq_zero e f hmul hadd) fun he =>
      h_eq_zero f e (mul_comm e f ▸ hmul) (add_comm e f ▸ hadd) (h_basicOpen e f hmul hadd he)
  have h_eq_univ (e f : R) (hadd : e + f = 1) (hf : f = 0) : (basicOpen e : Set (PrimeSpectrum R)) = Set.univ := by
    simp [show e = 1 by simpa [hf] using hadd]
  have h_eq_empty (e : R) (he : e = 0) : (basicOpen e : Set (PrimeSpectrum R)) = ∅ := by
    simp [he]
  have h_eq_empty_or (h : ∀ e f : R, e * f = 0 → e + f = 1 → e = 0 ∨ f = 0) (s : Set (PrimeSpectrum R)) (hs : IsClopen s) :
      s = ∅ ∨ s = Set.univ := by
    obtain ⟨e, f, hmul, hadd, rfl⟩ := isClopen_iff_mul_add.1 hs
    exact (h e f hmul hadd).imp (h_eq_empty e) (h_eq_univ e f hadd)
  show PreconnectedSpace (PrimeSpectrum R) ↔ ∀ e f : R, e * f = 0 → e + f = 1 → e = 0 ∨ f = 0
  exact preconnectedSpace_iff_clopen.trans ⟨h_eq_zero_or, h_eq_empty_or⟩

end

section

variable {R : Type*} [CommRing R]

/-- The spectrum of a ring is preconnected if and only if `0` and `1` are the only idempotents.
(Stacks: `PrimeSpectrum.preconnectedSpace_iff_isIdempotentElem`, tag 00EF) -/
theorem PrimeSpectrum.preconnectedSpace_iff_forall_isIdempotentElem :
    PreconnectedSpace (PrimeSpectrum R) ↔ ∀ e : R, IsIdempotentElem e → e = 0 ∨ e = 1 := by
  have h_eq_one (h : ∀ e f : R, e * f = 0 → e + f = 1 → e = 0 ∨ f = 0) (e : R) (he : IsIdempotentElem e) : e = 0 ∨ e = 1 :=
    (h e (1 - e) he.mul_one_sub_self (add_sub_cancel e 1)).imp_right fun h1 => (sub_eq_zero.1 h1).symm
  have h_eq_zero (h : ∀ e : R, IsIdempotentElem e → e = 0 ∨ e = 1) (e f : R) (hmul : e * f = 0) (hadd : e + f = 1) : e = 0 ∨ f = 0 :=
    (h e (IsIdempotentElem.of_mul_add hmul hadd).1).imp_right fun he => by simpa [he] using hadd
  show PreconnectedSpace (PrimeSpectrum R) ↔ ∀ e : R, IsIdempotentElem e → e = 0 ∨ e = 1
  exact PrimeSpectrum.preconnectedSpace_iff.trans ⟨h_eq_one, h_eq_zero⟩

/-- The spectrum of a nontrivial ring is connected if and only if `0` and `1` are the only idempotents.
(Stacks: `PrimeSpectrum.connectedSpace_iff_isIdempotentElem`, tag 00EF) -/
theorem PrimeSpectrum.connectedSpace_iff [Nontrivial R] :
    ConnectedSpace (PrimeSpectrum R) ↔ ∀ e : R, IsIdempotentElem e → e = 0 ∨ e = 1 := by
  rw [← PrimeSpectrum.preconnectedSpace_iff_forall_isIdempotentElem]
  exact ⟨fun _ => inferInstance, fun _ => ⟨inferInstance⟩⟩

/-- `V(I)` is open and closed for a finitely generated idempotent ideal `I`.
(Stacks: `PrimeSpectrum.isClopen_zeroLocus_of_isIdempotentElem_of_fg`, tag 00EH (3)) -/
theorem PrimeSpectrum.isClopen_zeroLocus {I : Ideal R} (hI : I.FG) (h : IsIdempotentElem I) : IsClopen (zeroLocus (I : Set R)) := by
  have h_isClopen (e : R) (he : IsIdempotentElem e) : IsClopen (zeroLocus (Ideal.span {e} : Set R)) :=
    zeroLocus_span {e} ▸ isClopen_iff_zeroLocus.2 ⟨e, he, rfl⟩
  show IsClopen (zeroLocus (I : Set R))
  obtain ⟨e, he, rfl⟩ := (I.isIdempotentElem_iff_of_fg hI).1 h
  exact h_isClopen e he

end

end Paclib
