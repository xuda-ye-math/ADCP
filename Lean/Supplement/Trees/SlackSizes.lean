import Supplement.Trees.Limit

/-!
# Rounding the parameters in the example with no slack

The difference between the degree of the distinguished vertex and the
normalizing factor must be estimated on the square-root scale.
-/

noncomputable section
namespace ADCP.Mixed
open Factor Filter Real Hubs
open scoped Classical BigOperators Topology

namespace Slack

def m (n : ℕ) := ⌈2 * (n:ℝ) + 2 * √(n:ℝ)⌉₊

def N (n : ℕ) := ⌈√(n:ℝ) * m n⌉₊

def graph (n : ℕ) := Broom.tree (m n) (N n)

theorem m_ratio : Tendsto (fun n : ℕ => (m n:ℝ) / n) atTop (𝓝 2) := by
  refine ceil_limit (f := fun n => 2 * (n:ℝ) + 2 * √(n:ℝ))
    (Eventually.of_forall fun _ => by positivity) nat_top ?_
  have h := (sqrt_div_nat.const_mul 2).const_add 2
  rw [mul_zero,add_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [add_div, mul_div_cancel_right₀ _ (by positivity), mul_div_assoc]

theorem m_difference :
    Tendsto (fun n : ℕ => ((m n:ℝ) - 2 * n) / √(n:ℝ)) atTop (𝓝 2) := by
  refine ceil_sub_limit (f := fun n => 2 * (n:ℝ) + 2 * √(n:ℝ))
    (Eventually.of_forall fun _ => by positivity) sqrt_top ?_
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [add_sub_cancel_left, mul_div_cancel_right₀ _ (by positivity)]

theorem N_ratio :
    Tendsto (fun n : ℕ => (N n:ℝ) / (n * √(n:ℝ))) atTop (𝓝 2) := by
  refine ceil_limit (f := fun n => √(n:ℝ) * m n)
    (Eventually.of_forall fun _ => by positivity) (nat_top.atTop_mul_atTop₀ sqrt_top) ?_
  refine m_ratio.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  field_simp

theorem N_top : Tendsto (fun n => (N n:ℝ)) atTop atTop :=
  grows_of_ratio (nat_top.atTop_mul_atTop₀ sqrt_top) (by norm_num) N_ratio

theorem sizes : ∀ᶠ n in atTop, 2 ≤ m n ∧ m n < N n := by
  have h : Tendsto (fun n => (m n:ℝ)) atTop atTop :=
    grows_of_ratio nat_top (by norm_num) m_ratio
  filter_upwards [h.eventually (eventually_ge_atTop 2),
    m_ratio.eventually_le_const (by norm_num : (2:ℝ) < 3),
    N_ratio.eventually_const_le (by norm_num : (1:ℝ) < 2),
    sqrt_top.eventually (eventually_gt_atTop 3), eventually_gt_atTop 0] with n hm hm' hN hs hn
  refine ⟨by exact_mod_cast hm, ?_⟩
  rw [div_le_iff₀ (by positivity)] at hm'
  rw [le_div_iff₀ (by positivity)] at hN
  have hx : (m n:ℝ) < N n := by
    linarith only [hm', hN, mul_lt_mul_of_pos_left hs (by positivity : 0 < (n:ℝ))]
  exact_mod_cast hx

theorem mean : Tendsto (fun n => (graph n).mean) atTop (𝓝 2) :=
  Broom.mean_limit sizes N_top

theorem n_over_N : Tendsto (fun n : ℕ => (n:ℝ) / N n) atTop (𝓝 0) := by
  have h := inv_sqrt.div N_ratio (by norm_num)
  rw [zero_div] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp only [Pi.div_apply]
  rw [div_div_eq_mul_div]
  field_simp

theorem second : ∀ᶠ n in atTop, (graph n).second ≤ 7 * √(n:ℝ) := by
  have h := (m_ratio.pow 2).div N_ratio (by norm_num)
  filter_upwards [sizes, sqrt_top.eventually (eventually_ge_atTop 1),
    h.eventually_le_const (by norm_num : (2:ℝ)^2 / 2 < 3), eventually_gt_atTop 0]
    with n hn hs he hp
  refine (Broom.second_tree (by omega) hn.2).trans ?_
  have ht : (m n:ℝ)^2 / N n / √(n:ℝ) ≤ 3 := by
    refine le_trans (le_of_eq ?_) he
    simp only [Pi.div_apply]
    rw [div_div_eq_mul_div]
    field_simp
    rw [sq_sqrt (by positivity)]
  rw [div_le_iff₀ (by positivity)] at ht
  linarith only [ht, hs]

theorem difference :
    Tendsto (fun n => ((m n:ℝ) - width (graph n) n) / √(n:ℝ)) atTop (𝓝 2) := by
  have h := (m_difference.sub inv_sqrt).add ((n_over_N.const_mul 2).div_atTop sqrt_top)
  rw [sub_zero, add_zero] at h
  refine h.congr' ?_
  filter_upwards [sizes] with n hn
  dsimp only [graph, width]
  rw [Broom.mean_tree (by omega) hn.2]
  ring

theorem witness :
    Tendsto (fun n => n * (((m n:ℝ) - width (graph n) n) / N n)) atTop (𝓝 1) := by
  have h := difference.div N_ratio (by norm_num)
  rw [div_self (by norm_num : (2:ℝ) ≠ 0)] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp only [Pi.div_apply]
  rw [div_div_eq_mul_div]
  field_simp

end Slack
end ADCP.Mixed
