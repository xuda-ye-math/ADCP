import General.Probability.Tests

/-!
# Mark probability and palette ratio

The ratio is chosen so that the expected contribution of a missing token
on the other rows exactly fills the deficit in the palette size.
-/

noncomputable section
namespace ACPD.General

def markRate (m : ℕ) : ℝ := 1 / ((m : ℝ) - 1)^2

def ratio (m : ℕ) (τ : ℝ) : ℝ := 1 / (1 + (1-τ) / ((m : ℝ) - 1))

variable {m : ℕ} {τ : ℝ}

theorem rows_sub_one_pos (hm : 3 ≤ m) : 0 < (m : ℝ) - 1 :=
  sub_pos.mpr (by exact_mod_cast (show 1 < m by omega))

theorem markRate_pos (hm : 3 ≤ m) : 0 < markRate m :=
  one_div_pos.mpr (pow_pos (rows_sub_one_pos hm) _)

theorem markRate_lt_one (hm : 3 ≤ m) : markRate m < 1 := by
  have ht : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have h : 1 < (m : ℝ) - 1 := by linarith
  exact (div_lt_one (pow_pos (rows_sub_one_pos hm) _)).mpr (one_lt_pow₀ h (by decide))

theorem ratio_pos (hm : 3 ≤ m) (ht : τ < 1) : 0 < ratio m τ :=
  one_div_pos.mpr (add_pos one_pos (div_pos (sub_pos.mpr ht) (rows_sub_one_pos hm)))

theorem ratio_lt_one (hm : 3 ≤ m) (ht : τ < 1) : ratio m τ < 1 := by
  have h := div_pos (sub_pos.mpr ht) (rows_sub_one_pos hm)
  exact (div_lt_one (add_pos one_pos h)).mpr (lt_add_of_pos_right _ h)

theorem one_sub_ratio (hm : 3 ≤ m) (ht : τ < 1) :
    1 - ratio m τ = ratio m τ * (1-τ) / ((m : ℝ) - 1) := by
  have h := add_pos one_pos (div_pos (sub_pos.mpr ht) (rows_sub_one_pos hm))
  have he := one_div_mul_cancel h.ne'
  unfold ratio
  rw [mul_add, mul_one, ← mul_div_assoc] at he
  linarith only [he]

theorem markRate_mul_ratio (hm : 3 ≤ m) (ht : τ < 1) :
    ((m : ℝ) - 1) * markRate m * ratio m τ * (1-τ) = 1 - ratio m τ := by
  rw [one_sub_ratio hm ht, markRate]
  have h := rows_sub_one_pos hm
  field_simp

end ACPD.General
