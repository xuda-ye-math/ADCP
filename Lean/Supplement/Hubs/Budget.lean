import Supplement.Hubs.Basic

/-!
# The moment gap for powers with a varying alphabet

An individual second moment of order at most the square root of the
dimension is still sufficient for the logarithmic criterion. In particular
the same estimate works after deleting rare letters.
-/

noncomputable section
namespace ACPD.Mixed.Hubs
open Finset Factor Filter Real
open scoped Classical BigOperators Topology

variable {A : ℕ → Factor} {C : ℝ}

private theorem gap_aux {t : ℕ → ℝ} (ht : Tendsto t atTop atTop) (hC : 0 < C) :
    Tendsto (fun n => (t n - 1) / (C * √(t n)) - log (t n)) atTop atTop := by
  have hl := (isLittleO_log_rpow_atTop (show 0 < (1:ℝ)/2 by norm_num)).bound
    (show 0 < 1/(4*C) by positivity)
  refine tendsto_atTop_mono' atTop ?_
    ((tendsto_sqrt_atTop.comp ht).atTop_div_const (show 0 < 4*C by positivity))
  filter_upwards [ht.eventually hl, ht.eventually (eventually_ge_atTop 2)] with n he hn
  have hp : 0 < t n := by linarith
  rw [← sqrt_eq_rpow, Real.norm_of_nonneg (sqrt_nonneg _),
    Real.norm_of_nonneg (log_nonneg (by linarith))] at he
  have hb : √(t n)/(2*C) ≤ (t n - 1)/(C * √(t n)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [congrArg (fun x => C*x) (sq_sqrt hp.le),
      mul_le_mul_of_nonneg_left hn hC.le]
  change √(t n)/(4*C) ≤ _
  rw [one_div, inv_mul_eq_div] at he
  have h : √(t n)/(2*C) = 2 * (√(t n)/(4*C)) := by field_simp; ring
  linarith only [he, hb, h]

theorem width_top (hm : ∀ᶠ n in atTop, 1 ≤ (A n).mean) :
    Tendsto (fun n => width (A n) n) atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_ nat_top
  filter_upwards [hm] with n hn
  exact (le_mul_of_one_le_right (Nat.cast_nonneg _) hn).trans
    (le_add_of_nonneg_left zero_le_one)

/-- A budget valid for either bounded or moderately growing second moments. -/
theorem row_budget (hC : 0 < C) (hm : ∀ᶠ n in atTop, 1 ≤ (A n).mean)
    (he : ∀ᶠ n in atTop, (A n).second ≤ C * √(n:ℝ)) :
    Budget (fun n => row (A n) n) (fun n => C * √(width (A n) n)) atTop := by
  refine ⟨((tendsto_sqrt_atTop.comp (width_top hm)).const_mul_atTop hC).eventually
    (eventually_ge_atTop 1), ?_, ?_⟩
  · filter_upwards [hm, he] with n hn hb
    have h : (n:ℝ) ≤ width (A n) n :=
      (le_mul_of_one_le_right (Nat.cast_nonneg _) hn).trans
        (le_add_of_nonneg_left zero_le_one)
    rw [energy_row, mean_replicate, mul_comm (C * _), mul_assoc]
    exact mul_le_mul_of_nonneg_left
      ((hb.trans (mul_le_mul_of_nonneg_left (sqrt_le_sqrt h) hC.le)).trans
        (le_mul_of_one_le_left (by positivity) hn)) (Nat.cast_nonneg _)
  · refine (gap_aux (width_top hm) hC).congr fun n => ?_
    rw [← width_eq, add_sub_cancel_left]

theorem row_gap (hC : 0 < C) (hm : ∀ᶠ n in atTop, 1 ≤ (A n).mean)
    (he : ∀ᶠ n in atTop, (A n).second ≤ C * √(n:ℝ)) :
    Tendsto (fun n => (chain (row (A n) n)).mean ^ 2 / energy (row (A n) n) -
      log (1 + (chain (row (A n) n)).mean)) atTop atTop := by
  have h := row_budget hC hm he
  refine tendsto_atTop_mono' atTop ?_ h.gap
  filter_upwards [hm, h.bound, h.valid, eventually_gt_atTop 0] with n hn hb hr hn'
  have hp : 0 < (A n).mean := zero_lt_one.trans_le hn
  have hs : 0 < (A n).second :=
    (sq_pos_of_pos hp).trans_le (A n).mean_sq_le_second
  have he' : 0 < energy (row (A n) n) := by rw [energy_row]; positivity
  have hm' : 0 ≤ (chain (row (A n) n)).mean := mean_nonneg _
  refine sub_le_sub ?_ le_rfl
  rw [div_le_div_iff₀ (zero_lt_one.trans_le hr) he']
  linarith only [mul_le_mul_of_nonneg_left hb hm']

theorem bounded_budget (hC : 0 < C) (hm : ∀ᶠ n in atTop, 1 ≤ (A n).mean)
    (he : ∀ᶠ n in atTop, (A n).second ≤ C) :
    Budget (fun n => row (A n) n) (fun n => C * √(width (A n) n)) atTop := by
  apply row_budget hC hm
  filter_upwards [he, sqrt_top.eventually (eventually_ge_atTop 1)] with n hn hb
  exact hn.trans (le_mul_of_one_le_right hC.le hb)

/-- No maximum-degree restriction is needed in this upper estimate. -/
theorem upper_eventually (hC : 0 < C) (hm : ∀ᶠ n in atTop, 1 ≤ (A n).mean)
    (he : ∀ᶠ n in atTop, (A n).second ≤ C) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, normalizedDominationDensity (A n).G n ≤ 1 + ε := by
  have h := bounded_budget hC hm he
  filter_upwards [h.savings zero_lt_one hε] with n hn
  have h₀ : 0 ≤ surplusAt (row (A n) n) 1 := totalSurplus_nonneg _ _
  have hx := exp_le_one_iff.mpr (neg_nonpos.mpr h₀)
  rw [← density_replicate]
  linarith only [hn, hx]

end ACPD.Mixed.Hubs
