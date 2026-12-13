import Power.Foundation.Basic

/-! # Updating a single block in a power -/

noncomputable section
namespace ADCP.Power.Lift
open Blocks

variable {V J : Type} [Fintype J] [DecidableEq J] {b : ℕ} {G : SimpleGraph V}

/-- A local edge gives a single edge of the long Cartesian power. -/
lemma adj_update (z : J → Vec V b) {j : J} {y : Vec V b} (hy : Adj G (z j) y) :
    Adj G ((split J b).symm z) ((split J b).symm (Function.update z j y)) := by
  obtain ⟨i, hi, heq⟩ := hy
  refine ⟨coord J b (j, i), by simpa using hi, ?_⟩
  intro a ha
  obtain ⟨⟨k, l⟩, rfl⟩ := (coord J b).surjective a
  by_cases hk : k = j
  · subst k
    have hl : l ≠ i := fun h => ha (by rw [h])
    simpa using heq l hl
  · simp [hk]

end ADCP.Power.Lift
