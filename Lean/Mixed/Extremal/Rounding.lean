import Mixed.Extremal.Envelope
import Mixed.Examples.Clique

/-!
# Rounding the scale to an integer clique degree

The cost of replacing R by its integer part is negligible relative
to the envelope, even when R varies without any upper bound.
-/

noncomputable section
namespace ACPD.Mixed
open Finset
open scoped Classical BigOperators
open Filter Real
open scoped Topology
namespace Envelope

def gap (x : ℝ) := (4*x^2+2)*exp (-x)

theorem gap_zero : Tendsto gap atTop (𝓝 0) := by
  have h := ((tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).const_mul 4).add
    (tendsto_exp_neg_atTop_nhds_zero.const_mul 2)
  rw [mul_zero,mul_zero,add_zero] at h
  refine h.congr fun x => ?_
  unfold gap
  ring

theorem gap_uniform {ε : ℝ} (he : 0 < ε) :
    ∃ T : ℝ, 1 ≤ T ∧ ∀ μ : ℝ, T ≤ μ → ∀ R : ℝ, 1 ≤ R →
      gap (μ/R) ≤ ε * upperModel μ R := by
  obtain ⟨M,hM⟩ := eventually_atTop.mp (gap_zero.eventually_lt_const he)
  refine ⟨max 1 ((4*M^2+2)/ε),le_max_left _ _,fun μ ht R hR => ?_⟩
  obtain ⟨hm,h⟩ := max_le_iff.mp ht
  unfold upperModel
  rcases le_total M (μ/R) with ha | ha
  · exact (hM _ ha).le.trans (le_mul_of_one_le_right he.le
      (le_add_of_nonneg_right (by positivity)))
  · have hb := pow_le_pow_left₀ (by positivity) ha 2
    rw [div_le_iff₀' he] at h
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left zero_le_one) he.le)
    rw [← mul_assoc, gap]
    exact mul_le_mul_of_nonneg_right (by linarith only [h,hb,he]) (exp_pos _).le

theorem rounded {μ R D : ℝ} (hm : 1 ≤ μ) (hr : 1 ≤ R)
    (hd : 1 ≤ D) (hle : D ≤ R) (hg : R ≤ D+1) :
    upperModel μ R - gap (μ/R) ≤
      (1 + μ) * exp (-μ / D) + (1 - exp (-μ / D))^2 := by
  have hp : 0 < μ := zero_lt_one.trans_le hm
  have hD : 0 < D := zero_lt_one.trans_le hd
  have hR : 0 < R := zero_lt_one.trans_le hr
  have hh : μ / D - μ / R ≤ 2 * μ / R^2 := by
    field_simp
    nlinarith only [hd,hg,mul_le_mul_of_nonneg_right hg hR.le]
  have hx : exp (-μ / D) ≤ exp (-(μ/R)) := by
    rw [neg_div,exp_le_exp,neg_le_neg_iff]
    exact div_le_div_of_nonneg_left hp.le hD hle
  have h : exp (-(μ/R)) - exp (-μ/D) ≤ (2*μ/R^2)*exp (-(μ/R)) := by
    have hy := (sub_le_sub_left hh 1).trans (one_sub_le_exp_neg (μ/D-μ/R))
    have hw := mul_le_mul_of_nonneg_right hy (exp_pos (-(μ/R))).le
    rw [← exp_add,show -(μ/D-μ/R)+ -(μ/R) = -μ/D by ring] at hw
    linarith only [hw]
  have hz : (1+μ)*(2*μ/R^2) ≤ 4*(μ/R)^2 := by field_simp; linarith
  have hu := (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 1+μ))
  rw [← mul_assoc (1+μ)] at hu
  have hv := hu.trans (mul_le_mul_of_nonneg_right hz (exp_pos _).le)
  unfold upperModel gap
  linarith only [hx,hv,sq_nonneg (exp (-μ/D))]

theorem cap_ne {μ D : ℝ} (hq : RationalRate μ) (hD : 1 ≤ D) :
    (capRange μ D).Nonempty := by
  obtain ⟨L,hl,h⟩ := matching_product hq
  exact ⟨_,L,hl,(fun A hA x => (h A hA x).trans hD),rfl⟩

theorem moment_ne {μ R : ℝ} (hq : RationalRate μ) (hR : 1 ≤ R) :
    (momentRange μ R).Nonempty := (cap_ne hq hR).mono (capRange_subset le_rfl)

theorem sup_lower {μ R : ℝ} (hq : RationalRate μ) (hm : 1 ≤ μ) (hr : 1 ≤ R) :
    upperModel μ R - gap (μ/R) ≤ sSup (capRange μ ⌊R⌋₊) := by
  have hD : 1 ≤ ⌊R⌋₊ := Nat.floor_pos.mpr hr
  have h := rounded hm hr (D := (⌊R⌋₊:ℝ)) (by exact_mod_cast hD)
    (Nat.floor_le (zero_le_one.trans hr)) (Nat.lt_floor_add_one R).le
  refine h.trans (le_of_forall_pos_le_add fun δ hδ => ?_)
  obtain ⟨L,hl,hd,hv⟩ := clique_extremal_strong hq hD δ hδ
  exact sub_le_iff_le_add.mp (hv.trans (le_csSup (capRange_bddAbove _ _) ⟨L,hl,hd,rfl⟩))

end Envelope
end ACPD.Mixed
