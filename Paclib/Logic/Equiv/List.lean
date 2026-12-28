/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/TauCetiProject/TauCeti (v4.36.0, commit d91980b), Apache 2.0:
Copyright (c) 2026 The Tau Ceti contributors.
-/
import Mathlib.Logic.Equiv.List
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.Logic.Equiv.List`

## From Tau Ceti

The lemmas marked "Tau Ceti" are adapted from Tau Ceti, which is under the Apache 2.0 licence, as paclib is.
`docs/tau-ceti-abc-lean.md` says how they were chosen.
-/

namespace Paclib

open _root_.Encodable in
/-- (Tau Ceti: `Encodable.encode_list_map_encode`) -/
theorem Encodable.encode_encode_map {α : Type*} [Encodable α] (l : List α) : encode (l.map encode) = encode l := by
  induction l <;> simp [*]

open _root_.Denumerable in
/-- (Tau Ceti: `Denumerable.ofNat_encode_list`) -/
theorem Denumerable.ofNat_encode_list {α : Type*} [Encodable α] (l : List α) :
    ofNat (List ℕ) (Encodable.encode l) = l.map Encodable.encode := by
  rw [← Encodable.encode_encode_map, ofNat_encode]

end Paclib
