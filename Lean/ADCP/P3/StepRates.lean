import ADCP.P3.MaskedBounds

/-!
# From approximations of the three rates to a binary recursion step

The estimates on the color count, the influence, and the number of labels are
one-sided. The identity `(1 - deficit²) * R = U` converts them to a bound on
the next deficit, where `R` is the target label rate and `U` the current
rate of available colors.
-/

noncomputable section
open Filter

namespace ADCP

variable {b q : ℕ}

def StepRates (F : Coloring b q) (ε : ℝ) (b' : ℕ) : Prop :=
  ∃ q' : ℕ, 0 < q' ∧ ∃ F' : Coloring b' q',
    meanU F / b - ε ≤ meanU F' / b' ∧
    meanI F' / b' ≤ meanI F / b + ε ∧
    (q' : ℝ) / b' ≤ q / ((1 + deficit F) * b) + ε

def RateStep : Prop :=
  ∀ (b q : ℕ), 0 < b → 0 < q → ∀ (F : Coloring b q),
    ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop, StepRates F ε (b * 2 ^ k)

theorem stepResult_of_rates (F : Coloring b q) (hb : 0 < b) (hq : 0 < q)
    (η : ℝ) (hη : 0 < η) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ b' : ℕ, 0 < b' → StepRates F ε b' → StepResult F η b' := by
  let R : ℝ := q / ((1 + deficit F) * b)
  have hd := deficit_pos F
  have hR : 0 < R := by unfold R; positivity
  have he : (1 - deficit F ^ 2) * R = meanU F / b := by
    rw [show 1 - deficit F ^ 2 = (1 - deficit F) * (1 + deficit F) by ring]
    unfold R
    rw [show 1 - deficit F = meanU F / q by unfold deficit; ring]
    field_simp
  obtain ⟨ε, hε, hsmall⟩ := exists_between
    (lt_min hη (show 0 < η * R / 2 by positivity))
  obtain ⟨hεη, hεR⟩ := lt_min_iff.mp hsmall
  refine ⟨ε, hε, ?_⟩
  rintro b' hb' ⟨q', hq', F', hu, hi, hr⟩
  refine ⟨q', hq', F', by linarith, by linarith, ?_⟩
  have hlow : 1 - deficit F ^ 2 - η ≤ (meanU F / b - ε) / (R + ε) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [mul_nonneg (sq_nonneg (deficit F)) hε.le, mul_pos hη hε]
  have hratio : (meanU F / b - ε) / (R + ε) ≤ meanU F' / q' := by
    rw [← div_div_div_cancel_right₀ (show (b' : ℝ) ≠ 0 by positivity) (meanU F') (q' : ℝ)]
    exact div_le_div₀ (div_nonneg (meanU_pos F' hb').le (by positivity)) hu
      (by positivity) hr
  change 1 - meanU F' / q' ≤ _
  linarith

theorem binaryStep_of_rates (h : RateStep) : BinaryStep := by
  intro b q hb hq F η hη
  obtain ⟨ε, hε, hstep⟩ := stepResult_of_rates F hb hq η hη
  filter_upwards [h b q hb hq F ε hε] with k hk
  exact hstep _ (by positivity) hk

/-- Three finite error bounds for a fixed coloring imply a step at tolerance
`t`. The bounds already suffice for arbitrary real tolerances. -/
theorem stepRates_of_errors {J b' q' : ℕ} {t ζ : ℝ}
    (F : Coloring b q) (F' : Coloring b' q')
    (hb : 0 < b) (hq : 0 < q) (hJ : 0 < J) (hb' : b' = J * b) (hq' : 0 < q')
    (hr : (q' : ℝ) / (J * (q : ℝ)) - 1 / (1 + deficit F) ≤ ζ)
    (hu : J * meanU F - meanU F' ≤ ζ * (J * (q : ℝ)))
    (hi : meanI F' - J * meanI F ≤ ζ * (J * (b : ℝ)))
    (hqt : (q : ℝ) / b * ζ ≤ t) (hζt : ζ ≤ t) :
    StepRates F t b' := by
  have hlen : (b' : ℝ) = J * (b : ℝ) := by exact_mod_cast hb'
  refine ⟨q', hq', F', ?_, ?_, ?_⟩
  · calc
      _ ≤ meanU F / b - q / (b : ℝ) * ζ := sub_le_sub_left hqt _
      _ = (J * meanU F - ζ * (J * (q : ℝ))) / (J * (b : ℝ)) := by
        field_simp
      _ ≤ _ := by
        rw [hlen]
        exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  · calc
      _ ≤ (J * meanI F + ζ * (J * (b : ℝ))) / (J * (b : ℝ)) := by
        rw [hlen]
        exact div_le_div_of_nonneg_right (by linarith) (by positivity)
      _ = meanI F / b + ζ := by
        field_simp
      _ ≤ _ := add_le_add_right hζt _
  · calc
      _ = (q : ℝ) / b * (q' / (J * (q : ℝ))) := by
        rw [hlen]
        field_simp
      _ ≤ (q : ℝ) / b * (1 / (1 + deficit F) + ζ) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = q / ((1 + deficit F) * b) + (q : ℝ) / b * ζ := by
        rw [mul_add, div_mul_div_comm, mul_one, mul_comm (b : ℝ)]
      _ ≤ _ := add_le_add_right hqt _

end ADCP
