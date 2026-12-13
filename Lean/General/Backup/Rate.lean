import General.Probability.RealizeBase
import General.Probability.Variance

/-!
# Common target for the backup degrees

The point has one candidate for each nonzero offset and each long target
in the palette. A live line already guarantees one mark and one missing
token. The reserve probability makes the two target degrees agree up to
the integer rounding of the palette size.
-/

noncomputable section
namespace ADCP.General

/-- Probability that the free tests at a regular point all pass. -/
def backupPointRate (m T : ℕ) (τ : ℝ) : ℝ :=
  markRate m ^ (m*T/2) * (1-τ) ^ (m*T)

/-- Probability that the free tests at a regular position on a demanded
line all pass. This is also the target degree divided by the line length. -/
def backupRate (m T : ℕ) (τ : ℝ) : ℝ :=
  markRate m ^ (m*T/2 - 1) * ((1 - ratio m τ) * (1-τ) ^ (m*T - 1))

def backupWidth (m T : ℕ) : ℕ := m * (m*T + 1)

def backupCost (m T : ℕ) : ℝ := Tests.costFactor m (backupWidth m T)

theorem backupCost_nonneg (m T : ℕ) : 0 ≤ backupCost m T := Tests.costFactor_nonneg _ _

variable {m T M w : ℕ} {τ : ℝ}

theorem backupPointRate_pos (hm : 3 ≤ m) (ht : τ < 1) :
    0 < backupPointRate m T τ :=
  mul_pos (pow_pos (markRate_pos hm) _) (pow_pos (sub_pos.mpr ht) _)

theorem backupRate_pos (hm : 3 ≤ m) (ht : τ < 1) :
    0 < backupRate m T τ :=
  mul_pos (pow_pos (markRate_pos hm) _)
    (mul_pos (sub_pos.mpr (ratio_lt_one hm ht)) (pow_pos (sub_pos.mpr ht) _))

private theorem prob_product_le_one {x y : ℝ} (hx : x ≤ 1) (hy : 0 ≤ y) (hy' : y ≤ 1) :
    x * y ≤ 1 := (mul_le_of_le_one_left hy hx).trans hy'

theorem backupPointRate_le_one (hm : 3 ≤ m) (ht₀ : 0 < τ) (ht : τ < 1) :
    backupPointRate m T τ ≤ 1 :=
  prob_product_le_one (pow_le_one₀ (markRate_pos hm).le (markRate_lt_one hm).le)
    (pow_nonneg (sub_nonneg.mpr ht.le) _)
    (pow_le_one₀ (sub_nonneg.mpr ht.le) (sub_le_self _ ht₀.le))

theorem backupRate_le_one (hm : 3 ≤ m) (ht₀ : 0 < τ) (ht : τ < 1) :
    backupRate m T τ ≤ 1 := by
  have h := pow_nonneg (sub_nonneg.mpr ht.le) (m*T - 1)
  exact prob_product_le_one (pow_le_one₀ (markRate_pos hm).le (markRate_lt_one hm).le)
    (mul_nonneg (sub_nonneg.mpr (ratio_lt_one hm ht).le) h)
    (prob_product_le_one (sub_le_self _ (ratio_pos hm ht).le) h
      (pow_le_one₀ (sub_nonneg.mpr ht.le) (sub_le_self _ ht₀.le)))

theorem backupRate_eq (hm : 3 ≤ m) (hT : 0 < T) (ht : τ < 1) :
    backupRate m T τ = ((m : ℝ)-1) * ratio m τ * backupPointRate m T τ := by
  have hr := hm.trans (Nat.le_mul_of_pos_right _ hT)
  have hp : markRate m ^ (m*T/2) = markRate m ^ (m*T/2 - 1) * markRate m := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  have hb : (1-τ) ^ (m*T) = (1-τ) ^ (m*T - 1) * (1-τ) := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  rw [backupRate, backupPointRate, hp, hb, ← markRate_mul_ratio hm ht]
  ring

theorem le_backupWidth (hm : 0 < m) : m*T + 1 ≤ backupWidth m T :=
  Nat.le_mul_of_pos_left _ hm

/-- Rounding the size of the palette changes the point mean by at most
one candidate per nonzero offset. -/
theorem backupPoint_bias (hm : 3 ≤ m) (hT : 0 < T) (ht₀ : 0 < τ) (ht : τ < 1)
    (hw : w = ⌊ratio m τ * M⌋₊) :
    |(↑((m-1)*w) : ℝ) * backupPointRate m T τ - backupRate m T τ * M| ≤ backupWidth m T := by
  have hw' : |(w : ℝ) - ratio m τ * M| ≤ 1 := by
    rw [hw]
    have h := mul_nonneg (ratio_pos hm ht).le (Nat.cast_nonneg (α := ℝ) M)
    exact abs_le.mpr ⟨by linarith only [Nat.lt_floor_add_one (ratio m τ * M)],
      by linarith only [Nat.floor_le h]⟩
  have hp : 0 ≤ backupPointRate m T τ := (backupPointRate_pos hm ht).le
  have hr := (rows_sub_one_pos hm).le
  rw [backupRate_eq hm hT ht, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
  calc
    _ = |(((m : ℝ)-1) * backupPointRate m T τ) * (w - ratio m τ * M)| := by
      congr 1
      ring
    _ ≤ ((m : ℝ)-1) * 1 * 1 := by
      rw [abs_mul, abs_of_nonneg (mul_nonneg hr hp)]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (backupPointRate_le_one hm ht₀ ht) hr)
        hw' (abs_nonneg _) (by positivity)
    _ ≤ backupWidth m T := by
      rw [mul_one, mul_one]
      exact (sub_le_self _ zero_le_one).trans
        (Nat.cast_le.mpr (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)))

end ADCP.General
