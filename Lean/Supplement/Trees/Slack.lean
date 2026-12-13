import Supplement.Trees.SlackSizes

/-!
# Positive slack in the single-factor criterion is necessary

A single hub per factor beats the uninflated price by order √n. The
total surplus at the uninflated price actually converges to one.
-/

noncomputable section
namespace ACPD.Mixed
open Finset Factor Filter Real Hubs
open scoped Classical BigOperators Topology

namespace Slack

/-- Every non-exceptional letter can be discarded from a maximizing
set without decreasing the surplus. -/
private theorem one_large (A : Factor) (x : A.V) (r : ℝ) (hx : r ≤ A.deg x)
    (h : ∀ y, y ≠ x → A.deg y ≤ r) :
    A.surplus r = (A.deg x - r) / Fintype.card A.V := by
  refine le_antisymm (surplus_le fun S => ?_) (surplus_single A x r)
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have hc : ((A.openSet S).card : ℝ) ≤ ∑ y ∈ S, A.deg y := by
    simpa only [Nat.cast_sum, deg, openSet] using
      (Nat.cast_le (α := ℝ)).mpr (card_biUnion_le (s := S) (t := A.neighbors))
  have hs : (∑ y ∈ S, A.deg y) ≤ ∑ y ∈ S, (r + if y = x then A.deg x - r else 0) := by
    refine sum_le_sum fun y _ => ?_
    by_cases hy : y = x
    · rw [ite_eq_left hy, hy]; linarith
    rw [ite_eq_right hy, add_zero]
    exact h y hy
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, sum_ite_eq'] at hs
  split at hs <;> linarith only [hc, hs, hx]

abbrev rows (n : ℕ) := row (graph n) n

theorem gap :
    Tendsto (fun n => (chain (rows n)).mean ^ 2 / energy (rows n) -
      log (1 + (chain (rows n)).mean)) atTop atTop :=
  row_gap (by norm_num : (0:ℝ) < 7) (mean.eventually_const_le (by norm_num)) second

theorem large : Tendsto (fun n => (chain (rows n)).mean) atTop atTop := by
  simp only [rows, row, mean_replicate]
  exact nat_top.atTop_mul_pos (by norm_num : (0:ℝ) < 2) mean

theorem positive (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ n in atTop, surplusAt (rows n) δ = 0 := by
  have hw := (width_limit mean).const_mul (1+δ)
  filter_upwards [sizes, m_ratio.eventually_le_const (show 2 < 2+δ by linarith),
    hw.eventually_const_le (show 2+δ < (1+δ)*2 by linarith), eventually_gt_atTop 0]
    with n hn h₁ h₂ hn'
  rw [rows, excess_row, surplus_zero, mul_zero]
  intro x
  refine (Broom.max_tree hn.1 hn.2 x).trans ?_
  rw [← mul_div_assoc] at h₂
  exact (div_le_div_iff_of_pos_right (by positivity : 0 < (n:ℝ))).mp (h₁.trans h₂)

theorem zero_limit : Tendsto (fun n => surplusAt (rows n) 0) atTop (𝓝 1) := by
  have hw := (width_top (mean.eventually_const_le (by norm_num))).eventually
    (eventually_ge_atTop 2)
  refine witness.congr' ?_
  filter_upwards [sizes, hw, difference.eventually_const_le (by norm_num : (0:ℝ) < 2),
    eventually_gt_atTop 0] with n hn ht hd hn'
  have hb : (graph n).deg (Broom.center (m n) (N n)) = m n :=
    Broom.center_tree (by omega) hn.2
  rw [rows, excess_row, add_zero, one_mul,
    one_large (graph n) (Broom.center (m n) (N n)), hb, graph, Broom.card_tree (by omega) hn.2]
  · rw [hb]
    rw [le_div_iff₀ (by positivity), zero_mul] at hd
    exact sub_nonneg.mp hd
  · exact fun y hy => (Broom.small_tree y hy).trans ht

theorem density : Tendsto (fun n => normalizedDominationDensity (graph n).G n)
    atTop (𝓝 1) := by
  have hb := row_budget (by norm_num : (0:ℝ) < 7)
    (mean.eventually_const_le (by norm_num)) second
  have hd := (surplus_criterion hb).mpr fun δ hδ =>
    tendsto_const_nhds.congr' ((positive δ hδ).mono fun _ h => h.symm)
  exact hd.congr fun n => density_replicate _ _

end Slack

/-- For these explicit changing trees the logarithmic moment condition
holds and the density tends to one, yet the zero-slack surplus tends to
one as well. Every fixed positive slack makes the surplus eventually zero. -/
theorem positive_slack_necessary :
    (∀ n, (Slack.graph n).G.IsTree) ∧
    Tendsto (fun n => (chain (Slack.rows n)).mean) atTop atTop ∧
    Tendsto (fun n => (chain (Slack.rows n)).mean ^ 2 / energy (Slack.rows n) -
      log (1 + (chain (Slack.rows n)).mean)) atTop atTop ∧
    (∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop, surplusAt (Slack.rows n) δ = 0) ∧
    Tendsto (fun n => normalizedDominationDensity (Slack.graph n).G n) atTop (𝓝 1) ∧
    Tendsto (fun n => surplusAt (Slack.rows n) 0) atTop (𝓝 1) :=
  ⟨fun _ => Broom.isTree _ _, Slack.large, Slack.gap, Slack.positive,
    Slack.density, Slack.zero_limit⟩

/-- Replacing the family of tests in `surplus_criterion_energy` by its
zero-slack counterpart makes even the necessary direction false. -/
theorem zero_slack_criterion_fails :
    ¬ ∀ L : ℕ → List Factor,
      Tendsto (fun n => (chain (L n)).mean) atTop atTop →
      Tendsto (fun n => (chain (L n)).mean ^ 2 / energy (L n) -
        log (1 + (chain (L n)).mean)) atTop atTop →
      Tendsto (fun n => (chain (L n)).density) atTop (𝓝 1) →
      Tendsto (fun n => totalSurplus (L n) (1 + (chain (L n)).mean)) atTop (𝓝 0) := by
  intro h
  have hd : Tendsto (fun n => (chain (Slack.rows n)).density) atTop (𝓝 1) :=
    Slack.density.congr fun n => (density_replicate _ _).symm
  have hz := Slack.zero_limit
  simp only [surplusAt, add_zero, one_mul] at hz
  exact one_ne_zero (tendsto_nhds_unique hz (h Slack.rows Slack.large Slack.gap hd))

end ACPD.Mixed
