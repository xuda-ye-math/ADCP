import General.Probability.RealizeBase

/-!
# Bounding the total loss of the block-compression policy (Section 4.5, Lemma 14)

The terms from missing palette entries and duplicate mark pairs are bounded by
multiples of the mark probability `p = 1/(m - 1)^2` depending only on `T = |Fˣ|`.
For sufficiently large `M = |𝕂|`, the finite-size errors and the query transfer
penalty `C₁ / J` (with `C₁ = exp((r + 1) s₁)`) each cost at most one further
mark probability per action.
-/

noncomputable section
namespace ADCP.General
open Filter

def fee (T : ℕ) : ℝ := 4 + 3 * (T : ℝ) + 4 * (T : ℝ)^2

theorem fee_pos (T : ℕ) : 0 < fee T := by
  unfold fee
  positivity

def debit (m T d M : ℕ) (τ ξ : ℝ) : ℝ :=
  ξ + ξ + (T : ℝ) * markRate m +
    (d : ℝ) * markRate m * (1 - ratio m τ + 1 / (M : ℝ)) +
    (d : ℝ)^2 * (markRate m ^ 2 + 1 / (M : ℝ))

variable {m T d : ℕ} {τ : ℝ}

private theorem fixed_expenses (hm : 3 ≤ m) (ht₀ : 0 < τ) (ht : τ < 1) (hd : d = m*T) :
    (d : ℝ) * markRate m * (1 - ratio m τ) ≤ 2 * T * markRate m ∧
    (d : ℝ)^2 * markRate m ^ 2 ≤ 4 * (T : ℝ)^2 * markRate m := by
  have hm' : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hd' : (d : ℝ) ≤ 2 * T * ((m : ℝ) - 1) := by
    rw [hd, Nat.cast_mul]
    nlinarith only [mul_le_mul_of_nonneg_right hm' (Nat.cast_nonneg (α := ℝ) T),
      Nat.cast_nonneg (α := ℝ) T]
  have hp := markRate_pos hm
  have hl := rows_sub_one_pos hm
  constructor
  · have hρ : 1 - ratio m τ ≤ 1 / ((m : ℝ) - 1) := by
      rw [one_sub_ratio hm ht]
      refine div_le_div_of_nonneg_right ?_ hl.le
      exact (mul_le_of_le_one_right (ratio_pos hm ht).le (sub_le_self _ ht₀.le)).trans
        (ratio_lt_one hm ht).le
    refine (mul_le_mul_of_nonneg_left hρ (by positivity : 0 ≤ (d : ℝ) * markRate m)).trans ?_
    rw [mul_one_div, div_le_iff₀ hl]
    linarith only [mul_le_mul_of_nonneg_right hd' hp.le]
  · have hsq : (d : ℝ)^2 * markRate m ≤ 4 * (T : ℝ)^2 := by
      rw [markRate, mul_one_div, div_le_iff₀ (pow_pos hl _)]
      refine (pow_le_pow_left₀ (Nat.cast_nonneg d) hd' 2).trans_eq ?_
      ring
    rw [sq (markRate m), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hsq hp.le

theorem expense_large (hm : 3 ≤ m) (ht₀ : 0 < τ) (ht : τ < 1)
    (hd : d = m*T) (s₁ : ℕ) :
    ∀ᶠ M : ℕ in atTop, 0 < ⌊ratio m τ * M⌋₊ ∧
      debit m T d M τ (markRate m) * ((m : ℝ) * M) + Real.exp (((d : ℝ) + 1) * s₁) ≤
        fee T / ((m : ℝ) - 1)^2 * ((m : ℝ) * M) := by
  have hp := markRate_pos hm
  have hρ := ratio_pos hm ht
  have hm' : 0 < m := by omega
  obtain ⟨h₁, h₂⟩ := fixed_expenses hm ht₀ ht hd
  have large (x : ℝ) : ∀ᶠ M : ℕ in atTop, x ≤ (M : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop x)
  filter_upwards [eventually_gt_atTop 0, large (1 / ratio m τ),
    large (((d : ℝ) * markRate m + (d : ℝ)^2) / markRate m),
    large (Real.exp (((d : ℝ) + 1) * s₁) / (markRate m * m))] with M hM hs hf hq
  constructor
  · rw [Nat.floor_pos, mul_comm]
    exact (div_le_iff₀ hρ).mp hs
  have hfinite : (d : ℝ) * markRate m * (1 / (M : ℝ)) + (d : ℝ)^2 * (1 / (M : ℝ)) ≤
      markRate m := by
    rw [← add_mul, mul_one_div, div_le_iff₀ (by positivity), mul_comm (markRate m)]
    exact (div_le_iff₀ hp).mp hf
  have hquery : Real.exp (((d : ℝ) + 1) * s₁) ≤ markRate m * ((m : ℝ) * M) := by
    rw [← mul_assoc, mul_comm (markRate m * (m : ℝ))]
    exact (div_le_iff₀ (by positivity)).mp hq
  have htotal : debit m T d M τ (markRate m) + markRate m ≤ fee T * markRate m := by
    unfold debit fee
    linarith only [h₁, h₂, hfinite]
  refine (add_le_add le_rfl hquery).trans ?_
  rw [← add_mul, ← mul_one_div (fee T)]
  exact mul_le_mul_of_nonneg_right htotal (by positivity)

end ADCP.General
