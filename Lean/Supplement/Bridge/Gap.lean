import Supplement.Bridge.Moments

/-!
# Failure of the gap hypothesis

Under an exponential lower bound on the order of the clique, the gap
tends to minus infinity even though all the surpluses vanish.
-/

noncomputable section
namespace ADCP.Mixed.Bridge
open Hubs Factor Filter Real
open scoped Topology

variable {m : ℕ → ℕ} [∀ n, NeZero (m n)] {b : ℝ}

private theorem log_lower (hb : 0 < b) (h : ∀ᶠ n in atTop, b ≤ (m n:ℝ)/2^n) :
    ∀ᶠ n in atTop, n * log 2 ≤ log (1 + (chain (factors m n)).mean) := by
  have hn := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop (2/b))
  filter_upwards [hn, h] with n hn he
  rw [← log_pow, factors, mean_replicate, mean_eq]
  apply log_le_log (by positivity)
  have h₁ := mul_le_mul_of_nonneg_right ((div_le_iff₀ hb).mp hn)
    (by positivity : (0:ℝ) ≤ 2^n)
  have h₂ := mul_le_mul_of_nonneg_left ((le_div_iff₀ (by positivity)).mp he)
    (Nat.cast_nonneg n)
  linarith

theorem gap_negative (hb : 0 < b) (h : ∀ᶠ n in atTop, b ≤ (m n:ℝ)/2^n) :
    Tendsto (fun n => (chain (factors m n)).mean ^ 2 / energy (factors m n) -
        log (1 + (chain (factors m n)).mean)) atTop atBot := by
  have h₁ := (effective_ratio (grows hb h)).eventually_le_const
    (show (1:ℝ)/2 < 3/5 from by norm_num)
  have h₂ := (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop
    (by linarith [log_two_gt_d9] : 0 < log 2 - 3/5)
  refine tendsto_atBot.2 fun c => ?_
  filter_upwards [log_lower hb h, h₁, h₂.eventually (eventually_ge_atTop (-c)),
    eventually_gt_atTop 0] with n hl hd hn hp
  rw [div_le_iff₀ (by positivity : (0:ℝ) < n)] at hd
  linarith only [hd, hl, hn]

end ADCP.Mixed.Bridge
