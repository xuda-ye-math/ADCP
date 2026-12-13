import Mixed.Bounds.Bulk
import Mixed.Extremal.Range

/-!
# Uniform lower envelope under a second-moment budget

One affine lower estimate suffices for every bounded range of excess
moments. For large excess, the unrestricted weight estimate is relative.
-/

noncomputable section
namespace ADCP.Mixed
open Finset
open scoped Classical BigOperators
open Factor
namespace Envelope

theorem tangent (s : ℝ) : ∃ c : ℝ, 2 ≤ c ∧
    lowerModel s = 2/c - s/c^2 ∧ 1/c ≤ lowerModel s := by
  rcases le_or_gt s 2 with h|h
  · rw [lowerModel,ite_eq_left h]
    exact ⟨2,le_rfl,by ring,by linarith⟩
  · rw [lowerModel,ite_eq_right h.not_ge]
    have hs : 0 < s := by linarith
    exact ⟨s,h.le,by field_simp; ring,le_rfl⟩

theorem loss {μ s c θ X : ℝ} (hμ : 0 ≤ μ) (hs : 0 ≤ s)
    (hc : 2 ≤ c) (hf : lowerModel s = 2/c - s/c^2) (hi : 1/c ≤ lowerModel s)
    (hθ : 0 < θ) (hv : X ≤ θ) (ht : 1/θ ≤ μ) :
    (1-3*θ)*lowerModel s ≤
      2/c*(1-X) - (1+s*μ)/((1+μ)*c^2) := by
  have hcp : 0 < c := by linarith
  have hd : (1+s*μ)/((1+μ)*c^2) ≤ (s+θ)/c^2 := by
    rw [← div_div,div_le_div_iff_of_pos_right (by positivity),
      div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ hθ] at ht
    linarith
  have hr : θ/c^2 ≤ θ/c := by
    gcongr
    nlinarith
  have hh := mul_le_mul_of_nonneg_left hi hθ.le
  have hv' := mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ 2/c)
  simp only [div_eq_mul_inv] at hf hd hr hh hv' ⊢
  linarith only [hf,hd,hr,hh,hv']

theorem large_excess {s ε : ℝ} (hs : 2 < s) (h : 1/ε ≤ s) (he : 0 < ε) :
    (1-ε)*lowerModel s ≤ 1/(1+s) := by
  have hp : 0 < s := by linarith
  rw [lowerModel,ite_eq_right hs.not_ge,mul_one_div,div_le_div_iff₀ hp (by positivity)]
  rw [div_le_iff₀ he] at h
  linarith

theorem scale {μ θ s E : ℝ} (hμ : 0 ≤ μ) (hθ : 0 < θ)
    (hs : s ≤ 1/θ) (he : E ≤ (1+s)*μ)
    (ht : 2*(1+1/θ)/θ^3 ≤ μ) :
    2*E/(θ*(1+μ))^2 ≤ θ := by
  rw [div_le_iff₀ (by positivity)]
  rw [div_le_iff₀ (by positivity)] at ht
  have hu := he.trans (mul_le_mul_of_nonneg_right (add_le_add le_rfl hs) hμ)
  have ha := mul_le_mul_of_nonneg_right ht hμ
  have hb : 0 ≤ θ^3 * μ := by positivity
  have hc : 0 ≤ θ^3 := by positivity
  linarith only [hu,ha,hb,hc]

end Envelope

theorem uniform_lower (ε : ℝ) (he : 0 < ε) :
    ∃ T : ℝ, 1 ≤ T ∧ ∀ L : List Factor, T ≤ (chain L).mean →
      ∀ s : ℝ, 0 ≤ s → energy L ≤ (1+s) * (chain L).mean →
      (1-ε) * lowerModel s ≤ (chain L).density := by
  let θ := min (ε/5) (1/4)
  have hθ : 0 < θ := by unfold θ; positivity
  have hθ₁ : θ ≤ ε/5 := min_le_left _ _
  have hθ₂ : θ ≤ 1/4 := min_le_right _ _
  have hmin : 2 < 1/θ := by rw [lt_div_iff₀ hθ]; linarith
  refine ⟨max (1/θ) (2*(1+1/θ)/θ^3),le_trans (by linarith) (le_max_left _ _),
    fun L ht s hs hE => ?_⟩
  obtain ⟨ht₁,ht₂⟩ := max_le_iff.mp ht
  have hm := (chain L).mean_nonneg
  rcases le_total (1/θ) s with hu | hu
  · have hh : 1/ε ≤ s := (one_div_le_one_div_of_le hθ (by linarith)).trans hu
    exact (Envelope.large_excess (hmin.trans_le hu) hh he).trans (lower_density_budget L hs hE)
  obtain ⟨c,hc,hf,hi⟩ := Envelope.tangent s
  let t := 1+(chain L).mean
  have ht' : 0 < t := by unfold t; positivity
  have hv := Envelope.scale hm hθ hu hE ht₂
  have hl := Envelope.loss hm hs hc hf hi hθ hv ht₁
  refine le_trans ?_ (lower_density_bulk L hs hE (mul_pos hθ ht') hc)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hl (by positivity))
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (lowerModel_pos s).le
  rw [show (1+(chain L).mean)/(1+(chain L).mean+2*(θ*t)) = 1/(1+2*θ)
    by change t / (t + 2*(θ*t)) = _; field_simp]
  rw [one_div, ← div_eq_inv_mul,le_div_iff₀ (by positivity)]
  nlinarith only [hθ₁, mul_pos hθ he]

end ADCP.Mixed
