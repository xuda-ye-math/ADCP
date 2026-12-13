import General.Actions.Interface

/-! # Choosing a uniform reduction in the label count -/

noncomputable section
namespace ADCP.General.Labels
open Filter
open scoped Classical Topology

variable {α β : ℝ}

theorem powers_large (F : Type) [Field F] [Fintype F] :
    Tendsto (fun k : ℕ => ((Fintype.card F ^ k : ℕ) : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp (tendsto_pow_atTop_atTop_of_one_lt
    (Fintype.one_lt_card_iff_nontrivial.mpr inferInstance))

/-- Choose the number of rows before choosing any of the block lengths. -/
theorem parameters (F : Type) [Field F] [Fintype F]
    (C : ℝ) (hα : 0 < α) (hβ : 0 < β) (hβ' : β ≤ 1) :
    ∃ m : ℕ, 3 ≤ m ∧ (∃ l : ℕ, m = Fintype.card F ^ l) ∧
      ∃ h : ℝ, 0 < h ∧ h < 1 ∧ C / ((m : ℝ) - 1)^2 ≤ α * h ∧
        ∀ τ : ℝ, τ ≤ 1 - β → 1 / (1 + (1 - τ) / ((m : ℝ) - 1)) ≤ 1 - 2*h := by
  obtain ⟨l, hl⟩ := ((powers_large F).eventually
    (eventually_ge_atTop (max 3 (4*C/(α*β) + 1)))).exists
  let m := Fintype.card F ^ l
  obtain ⟨hm, hc⟩ := max_le_iff.mp (show max 3 (4*C/(α*β) + 1) ≤ (m : ℝ) from hl)
  let d := (m : ℝ) - 1
  have hd : 1 ≤ d := by unfold d; linarith
  have hd' : 0 < d := one_pos.trans_le hd
  have ht : 0 < β / d := div_pos hβ hd'
  have ht' : β / d ≤ 1 := (div_le_one hd').mpr (hβ'.trans hd)
  refine ⟨m, by exact_mod_cast hm, ⟨l, rfl⟩, β/d/4, by positivity, by linarith, ?_, ?_⟩
  · have hc' := (div_le_iff₀ (mul_pos hα hβ)).mp (show 4*C/(α*β) ≤ d by
      unfold d
      linarith)
    change C / d^2 ≤ α * (β / d / 4)
    field_simp
    linarith only [hc']
  · intro τ hτ
    calc
      _ ≤ 1 / (1 + β / d) :=
        one_div_le_one_div_of_le (by positivity)
          (add_le_add_right (div_le_div_of_nonneg_right (by linarith : β ≤ 1 - τ) hd'.le) _)
      _ ≤ 1 - 2 * (β/d/4) := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith only [mul_le_mul_of_nonneg_left ht' ht.le]

end ADCP.General.Labels
