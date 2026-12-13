import Supplement.Bridge.Limit

/-!
# The exponential scale in the example with one joining edge

Isolate the slope of the contribution of the all-path words. The
centered asymptotic then determines all finite limits of the density.
-/

noncomputable section
namespace ACPD.Mixed.Bridge
open Filter
open scoped Topology

private def slope (n : ℕ) : ℝ := (1 - 1/(2*(n:ℝ)+1))/4

private theorem inv_limit :
    Tendsto (fun n : ℕ => 1 / (2*(n:ℝ)+1)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop
    (((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop
      (by norm_num : (0:ℝ)<2)).atTop_add tendsto_const_nhds)

private theorem slope_limit : Tendsto slope atTop (𝓝 (1/4)) := by
  unfold slope
  simpa only [sub_zero] using ((tendsto_const_nhds (x := (1:ℝ))).sub inv_limit).div_const 4

private theorem power_top : Tendsto (fun n : ℕ => (2:ℝ)^n) atTop atTop :=
  tendsto_pow_atTop_atTop_of_one_lt (by norm_num)

variable {m : ℕ → ℕ}

private theorem linear (hm : Tendsto m atTop atTop) :
    Tendsto (fun n => normalizedDominationDensity (joined (m n)) n -
        ((m n:ℝ)/2^n)*slope n) atTop (𝓝 1) := by
  have h := (bridge_density hm tendsto_id).add ((inv_limit.add slope_limit).div_atTop power_top)
  rw [add_zero] at h
  refine h.congr fun n => ?_
  dsimp [slope]
  field_simp
  ring

/-- The density has a prescribed finite limit exactly when the ratio
of the order of the clique to the number of subsets has the corresponding
finite limit. This includes the case of density tending to one. -/
theorem finite_iff (hm : Tendsto m atTop atTop) (c : ℝ) :
    Tendsto (fun n => normalizedDominationDensity (joined (m n)) n) atTop (𝓝 (1+c)) ↔
      Tendsto (fun n => (m n:ℝ)/2^n) atTop (𝓝 (4*c)) := by
  constructor
  · intro h
    have hh := (h.sub (linear hm)).div slope_limit (by norm_num)
    rw [show (1+c-1)/(1/4) = 4*c by ring] at hh
    refine hh.congr' ?_
    filter_upwards [slope_limit.eventually_ne (by norm_num : (1/4:ℝ) ≠ 0)] with n hn
    rw [Pi.div_apply, sub_sub_cancel, mul_div_cancel_right₀ _ hn]
  · intro h
    have hh := (linear hm).add (h.mul slope_limit)
    rw [show 4*c*(1/4) = c by ring] at hh
    exact hh.congr fun _ => sub_add_cancel _ _

theorem divergent_iff (hm : Tendsto m atTop atTop) :
    Tendsto (fun n => normalizedDominationDensity (joined (m n)) n) atTop atTop ↔
      Tendsto (fun n => (m n:ℝ)/2^n) atTop atTop := by
  constructor
  · intro h
    have hh := (h.atTop_add (linear hm).neg).atTop_mul_pos
      (by norm_num : (0:ℝ)<(1/4)⁻¹) (slope_limit.inv₀ (by norm_num))
    refine hh.congr' ?_
    filter_upwards [slope_limit.eventually_ne (by norm_num : (1/4:ℝ) ≠ 0)] with n hn
    rw [← sub_eq_add_neg, sub_sub_cancel, mul_inv_cancel_right₀ hn]
  · intro h
    have hh := (linear hm).add_atTop (h.atTop_mul_pos (by norm_num : (0:ℝ)<1/4) slope_limit)
    exact hh.congr fun _ => sub_add_cancel _ _

/-- An exponential lower bound, independent of the density limit. -/
theorem grows {b : ℝ} (hb : 0 < b) (h : ∀ᶠ n in atTop, b ≤ (m n:ℝ)/2^n) :
    Tendsto m atTop atTop := by
  rw [← tendsto_natCast_atTop_iff (R := ℝ)]
  refine tendsto_atTop_mono' atTop ?_ (power_top.const_mul_atTop hb)
  exact h.mono fun n hn => (le_div_iff₀ (by positivity)).mp hn

theorem prescribed {c : ℝ} (hc : 0 < c)
    (h : Tendsto (fun n => (m n:ℝ)/2^n) atTop (𝓝 (4*c))) :
    Tendsto (fun n => normalizedDominationDensity (joined (m n)) n) atTop (𝓝 (1+c)) :=
  (finite_iff (grows hc (h.eventually_const_le (by linarith))) c).mpr h

theorem divergent (h : Tendsto (fun n => (m n:ℝ)/2^n) atTop atTop) :
    Tendsto (fun n => normalizedDominationDensity (joined (m n)) n) atTop atTop :=
  (divergent_iff (grows zero_lt_one (h.eventually (eventually_ge_atTop _)))).mpr h

end ACPD.Mixed.Bridge
