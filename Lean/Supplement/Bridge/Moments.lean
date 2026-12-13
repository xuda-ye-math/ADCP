import Supplement.Bridge.Scale
import Supplement.Hubs.Basic

/-!
# Degree data of the graph with one joining edge

The maximum degree is negligible compared with the mean degree in the
power. The degrees in the clique alone give the leading second moment.
-/

noncomputable section
namespace ACPD.Mixed.Bridge
open Hubs Factor Filter Finset
open scoped Topology Classical BigOperators

theorem second_lower (m : ℕ) [NeZero m] :
    ((m:ℝ)-1)^2 / 2 ≤ (letterGraph m).second := by
  have hm : (1:ℝ) ≤ m := by exact_mod_cast (NeZero.one_le : 1 ≤ m)
  have hm' : (0:ℝ) < m := by linarith
  rw [second, Fintype.expect_eq_sum_div_card, letter_order]
  change _ ≤ (∑ x : Fin m ⊕ Fin m, (letterGraph m).deg x ^ 2) / _
  rw [Fintype.sum_sum_type, Nat.cast_mul, Nat.cast_ofNat, le_div_iff₀ (by positivity)]
  have he : (∑ _x : Fin m, ((m:ℝ)-1)^2) ≤
      ∑ x : Fin m, (letterGraph m).deg (.inl x) ^ 2 := by
    refine sum_le_sum fun x _ => ?_
    rw [deg_clique]
    split <;> nlinarith
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at he
  exact le_add_of_le_of_nonneg (by linarith) (sum_nonneg fun _ _ => sq_nonneg _)

variable {m : ℕ → ℕ} [∀ n, NeZero (m n)]

/-- The list of factors of the n-th power. -/
abbrev factors (m : ℕ → ℕ) [∀ n, NeZero (m n)] (n : ℕ) := row (letterGraph (m n)) n

theorem mean_ratio (hm : Tendsto m atTop atTop) :
    Tendsto (fun n => (letterGraph (m n)).mean / m n) atTop (𝓝 (1/2)) := by
  have hi := (tendsto_const_nhds (x := (1:ℝ))).div_atTop
    ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hm)
  have h := (hi.const_add 1).div_const 2
  rw [add_zero] at h
  refine h.congr fun n => ?_
  rw [mean_eq, Function.comp_apply]
  have hn : (m n:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
  field_simp

theorem second_ratio (hm : Tendsto m atTop atTop) :
    Tendsto (fun n => (letterGraph (m n)).second / (m n:ℝ)^2) atTop (𝓝 (1/2)) := by
  have hi := (tendsto_const_nhds (x := (1:ℝ))).div_atTop
    ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hm)
  have h := (((tendsto_const_nhds (x := (1:ℝ))).sub hi).pow 2).div_const 2
  rw [sub_zero, one_pow] at h
  refine h.squeeze' (mean_ratio hm) ?_ ?_
  · refine Eventually.of_forall fun n => ?_
    simp only [Function.comp_apply]
    have hn : (0:ℝ) < m n := Nat.cast_pos.mpr (NeZero.pos _)
    rw [le_div_iff₀ (by positivity), show (1-1/(m n:ℝ))^2 / 2 * (m n:ℝ)^2 =
        ((m n:ℝ)-1)^2 / 2 from by field_simp]
    exact second_lower _
  filter_upwards [hm.eventually (eventually_ge_atTop 3)] with n hn
  have hp : (0:ℝ) < m n := Nat.cast_pos.mpr (NeZero.pos _)
  rw [div_le_div_iff₀ (by positivity) hp]
  linarith only [mul_le_mul_of_nonneg_right (second_le_of_deg_le
    (degree_le (m n) hn)) hp.le]

theorem energy_ratio (hm : Tendsto m atTop atTop) :
    Tendsto (fun n => energy (factors m n) / (n * (m n:ℝ)^2)) atTop (𝓝 (1/2)) := by
  refine (second_ratio hm).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [factors, energy_row, mul_div_mul_left _ _ (by positivity : (n:ℝ) ≠ 0)]

theorem effective_ratio (hm : Tendsto m atTop atTop) :
    Tendsto (fun n => (chain (factors m n)).mean ^ 2 / energy (factors m n) / n)
      atTop (𝓝 (1/2)) := by
  have h := ((mean_ratio hm).pow 2).div (second_ratio hm) (by norm_num)
  rw [show (1/2:ℝ)^2/(1/2) = 1/2 from by norm_num] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hp : (0:ℝ) < m n := Nat.cast_pos.mpr (NeZero.pos _)
  rw [Pi.div_apply, factors, energy_row, mean_replicate]
  field_simp

theorem mean_top :
    Tendsto (fun n => (chain (factors m n)).mean) atTop atTop := by
  refine tendsto_atTop_mono ?_ (tendsto_natCast_atTop_atTop (R := ℝ))
  intro n
  rw [factors, mean_replicate, mean_eq]
  have h : (1:ℝ) ≤ m n := by exact_mod_cast (NeZero.one_le : 1 ≤ m n)
  exact le_mul_of_one_le_right (by positivity) (by linarith)

theorem negligible :
    Tendsto (fun n => (m n:ℝ) / (chain (factors m n)).mean) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => 2/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine tendsto_const_nhds.squeeze' h ?_ ?_
  · exact Eventually.of_forall fun n => div_nonneg (Nat.cast_nonneg _) (mean_nonneg _)
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [factors, mean_replicate, mean_eq, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

theorem zero_surplus (hm : Tendsto m atTop atTop) :
    ∀ᶠ n in atTop, ∀ δ : ℝ, 0 ≤ δ → surplusAt (factors m n) δ = 0 := by
  filter_upwards [eventually_ge_atTop 2, hm.eventually (eventually_ge_atTop 3)]
    with n hn he
  intro δ hδ
  rw [factors, excess_row, surplus_zero, mul_zero]
  intro x
  refine (degree_le (m n) he x).trans
    ((show (m n:ℝ) ≤ width (letterGraph (m n)) n from ?_).trans
      (le_mul_of_one_le_left (width_pos _ _).le (le_add_of_nonneg_right hδ)))
  rw [width, mean_eq]
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  nlinarith

end ACPD.Mixed.Bridge
