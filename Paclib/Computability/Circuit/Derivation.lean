/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.
-/
import Paclib.Computability.Circuit.Basic
import Paclib.Logic.Derivation.Basic

/-!
# A circuit is a derivation

`Paclib.StraightLine` is a case of `Paclib.IsDerivation`: a gate is inferred from the values that it reads. So a
circuit with `s` gates and a proof with `s` lines are the same thing for two choices of what may be inferred.
-/

namespace Paclib

variable {A : Type*} {free leaf : A → Prop} {gate : A → A → A → Prop} {s : ℕ} {f : A}

/-- `c` can be held by a gate that reads free values and the values `ps`. -/
def GateInfers (free leaf : A → Prop) (gate : A → A → A → Prop) (ps : List A) (c : A) : Prop :=
  leaf c ∨ ∃ a b, (free a ∨ a ∈ ps) ∧ (free b ∨ b ∈ ps) ∧ gate a b c

theorem straightLine_iff_isDerivation : StraightLine free leaf gate s f ↔
    ∃ l, IsDerivation (GateInfers free leaf gate) l ∧ l.length = s ∧ (free f ∨ f ∈ l) := by
  rw [exists_isDerivation_length]
  refine exists_congr fun v => and_comm.trans (and_congr (forall_congr' fun i => ?_) ?_)
  · constructor
    · intro h
      refine ⟨((List.finRange s).filter (· < i)).map v, h.imp id fun ⟨a, b, ha, hb, e⟩ => ?_, by simp⟩
      exact ⟨a, b, by simpa [Available] using ha, by simpa [Available] using hb, e⟩
    · rintro ⟨ps, h, hps⟩
      exact h.imp id fun ⟨a, b, ha, hb, e⟩ => ⟨a, b, ha.imp id (hps a), hb.imp id (hps b), e⟩
  · simp [Available]

end Paclib
