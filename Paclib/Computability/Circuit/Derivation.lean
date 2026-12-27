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

theorem straightLine_iff : StraightLine free leaf gate s f ↔
    ∃ l, IsDerivation (GateInfers free leaf gate) l ∧ l.length = s ∧ (free f ∨ f ∈ l) := by
  have gate_iff (v : Fin s → A) (i : Fin s) :
      (leaf (v i) ∨ ∃ a b, Available free v i a ∧ Available free v i b ∧ gate a b (v i)) ↔
        ∃ ps, GateInfers free leaf gate ps (v i) ∧ ∀ p ∈ ps, ∃ j < i, v j = p :=
    ⟨fun h => ⟨((List.finRange s).filter (· < i)).map v, h.imp id fun ⟨a, b, ha, hb, e⟩ =>
        ⟨a, b, by simpa [Available] using ha, by simpa [Available] using hb, e⟩, by simp⟩,
      fun ⟨_, h, hps⟩ => h.imp id fun ⟨a, b, ha, hb, e⟩ => ⟨a, b, ha.imp id (hps a), hb.imp id (hps b), e⟩⟩
  have h_available_iff (v : Fin s → A) : Available free v s f ↔ free f ∨ f ∈ (List.ofFn v).reverse := by
    simp [Available]
  show StraightLine free leaf gate s f ↔ ∃ l, IsDerivation (GateInfers free leaf gate) l ∧ l.length = s ∧ (free f ∨ f ∈ l)
  rw [exists_isDerivation_iff]
  refine exists_congr fun v => and_comm.trans (and_congr (forall_congr' fun i => ?_) ?_)
  · exact gate_iff v i
  · exact h_available_iff v

end Paclib
