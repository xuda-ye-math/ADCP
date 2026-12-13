import Supplement.Infimum.Basic
import Mixed.Examples.StarCover

/-!
# Comparison with stars of a fixed mean

For means at least two we can realize the unused mean by a product of
matchings. We group it with a large star into a single replacement factor.
For smaller means, a mixture of disjoint stars and isolated vertices works.
-/

noncomputable section
namespace ADCP.Mixed.Factor.Min

/-- No change in just the last factor, preserving its mean, improves the cost. -/
def LocalMinimum (W A : Factor) : Prop :=
  ∀ Y : Factor, Y.mean = A.mean → (W.box A).frac ≤ (W.box Y).frac

variable {W A : Factor}

theorem LocalMinimum.lt_two (h : LocalMinimum W A) : A.mean < 2 := by
  by_contra! hm
  obtain ⟨d,hd⟩ := exists_nat_one_div_lt (frac_pos (W.box A))
  obtain ⟨Y,hY,_,hc⟩ := Star.factor (u := 1) ⟨1,1,by decide,by norm_num⟩ le_rfl d
  have hY' : Y.mean ≤ A.mean := by
    refine le_trans ?_ hm
    rw [hY,one_mul,div_le_iff₀ (by positivity)]
    linarith
  obtain ⟨L,hL,_⟩ := matching_product ((mean_rat A).sub (mean_rat Y) hY')
  have hcmp := h (Y.box (chain L)) (by rw [mean_box,hL,add_sub_cancel])
  have hcover := hc (chain L)
  rw [sub_self,zero_mul,add_zero] at hcover
  exact hd.not_ge (hcmp.trans ((frac_box_le_right _ _).trans hcover))

/-- One can take arbitrarily many leaves while keeping the mean of the
replacement factor exactly equal to the prescribed value. -/
theorem LocalMinimum.frac_le (h : LocalMinimum W A) :
    (W.box A).frac ≤ (1 - A.mean/2) * W.frac := by
  have hm := h.lt_two
  have h0 := A.mean_nonneg
  by_contra! hbad
  let ε := (W.box A).frac - (1 - A.mean/2) * W.frac
  have hε : 0 < ε := sub_pos.mpr hbad
  obtain ⟨d,hd⟩ := exists_nat_gt (max (A.mean/(2-A.mean)) (1/ε))
  have hd₁ := (le_max_left _ _).trans_lt hd
  have hd₂ := (le_max_right _ _).trans_lt hd
  have hd' : 0 < (d : ℝ) := (by positivity : (0 : ℝ) < 1/ε).trans hd₂
  have hdn := Nat.cast_pos.mp hd'
  rw [div_lt_iff₀ (sub_pos.mpr hm)] at hd₁
  let u := A.mean * (((d:ℝ)+1)/(2*d))
  have hur : RationalRate u :=
    (mean_rat A).mul ⟨d+1,2*d,by omega,by push_cast; rfl⟩
  have hu : u ≤ 1 := by
    dsimp [u]
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    linarith only [hd₁]
  have hl : A.mean/2 ≤ u := by
    dsimp [u]
    rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
    linarith only [h0]
  obtain ⟨Y,hY,_,hc⟩ := Star.factor hur hu d
  have hcmp := h Y (by rw [hY]; unfold u; field_simp)
  have hsmall : 1 / ((d:ℝ)+1) < ε := by
    rw [div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ hε] at hd₂
    linarith only [hd₂,hε]
  have hub : (W.box A).frac < ε + (1-A.mean/2)*W.frac := by
    rw [(box_comm W Y).frac] at hcmp
    refine (hcmp.trans (hc W)).trans_lt (add_lt_add_of_lt_of_le ?_ ?_)
    · exact (div_le_div_of_nonneg_right hu (by positivity)).trans_lt hsmall
    · exact mul_le_mul_of_nonneg_right (sub_le_sub_left hl _) W.frac_nonneg
  unfold ε at hub
  linarith only [hub]

end ADCP.Mixed.Factor.Min
