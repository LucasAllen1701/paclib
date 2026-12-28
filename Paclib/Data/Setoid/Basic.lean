/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/TauCetiProject/TauCeti (v4.36.0, commit d91980b), Apache 2.0:
Copyright (c) 2026 The Tau Ceti contributors.

Adapted from https://github.com/lsernau/abc-lean (commit 6b1a33c), Apache 2.0:
Copyright 2026 Anthropic, PBC.
-/
import Mathlib.Data.Setoid.Basic
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.Data.Setoid.Basic`

## From Tau Ceti

The lemmas marked "Tau Ceti" are adapted from Tau Ceti, which is under the Apache 2.0 licence, as paclib is.
`docs/tau-ceti-abc-lean.md` says how they were chosen.

## From abc-lean

The lemmas marked "abc-lean" are adapted from abc-lean, which is under the Apache 2.0 licence, as paclib is.
`docs/tau-ceti-abc-lean.md` says how they were chosen.
-/

namespace Paclib

open _root_.Setoid in
/-- (Tau Ceti: `Setoid.ofPred_rel_eq_iff`) -/
theorem Setoid.setOf_rel_eq_setOf_rel_iff {α : Type*} {r : Setoid α} {x y : α} :
    {z | r z x} = {z | r z y} ↔ r x y :=
  ⟨fun h => (Set.ext_iff.mp h x).mp (r.refl' x), fun h =>
    Set.ext fun _ => ⟨fun hx => r.trans' hx h, fun hy => r.trans' hy (r.symm' h)⟩⟩

open _root_.Setoid in
/-- Two points are related by a meet of equivalence relations if and only if they are related by
each of them. (abc-lean: `Setoid.iInf_iff`) -/
theorem Setoid.iInf_iff {α : Type*} {ι : Sort*} {Y : ι → Setoid α} {a b : α} :
    (⨅ i, Y i) a b ↔ ∀ i, Y i a b := by
  rw [← sInf_range, sInf_iff, Set.forall_mem_range]

open _root_.Setoid in
/-- The preimage of a meet of equivalence relations is the meet of their preimages. (abc-lean:
`Setoid.comap_iInf`) -/
theorem Setoid.comap_iInf {α β : Type*} {ι : Sort*} (f : α → β) (Y : ι → Setoid β) :
    (⨅ i, Y i).comap f = ⨅ i, (Y i).comap f :=
  gc_map_comap.u_iInf

end Paclib
