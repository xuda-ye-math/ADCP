import Mixed.Extremal.Range

/-!
# Numerical estimates for the upper envelope

The same two estimates work at every value of the moment budget.
-/

noncomputable section
namespace ACPD.Mixed
open Finset
open scoped Classical BigOperators
open Filter Real
open scoped Topology

namespace Envelope

theorem sq_exp_decay {a : ℝ} (ha : 0 < a) :
    Tendsto (fun x : ℝ => x^2 * exp (-a*x)) atTop (𝓝 0) := by
  have ht : Tendsto (fun x : ℝ => a*x) atTop atTop := tendsto_id.const_mul_atTop ha
  have h := ((tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp ht).div_const (a^2)
  rw [zero_div] at h
  refine h.congr fun x => ?_
  change (a*x)^2 * exp (-(a*x)) / a^2 = _
  rw [neg_mul]
  field_simp

theorem select {ε : ℝ} (he : 0 < ε) :
    ∃ θ : ℝ, 0 < θ ∧ θ < 1/8 ∧ (1+θ)/(1-2*θ) < 1+ε := by
  let θ := min (ε/16) (1/16)
  have hθ : 0 < θ := by unfold θ; positivity
  have hl : θ ≤ ε/16 := min_le_left _ _
  have hu : θ ≤ 1/16 := min_le_right _ _
  refine ⟨θ,hθ,by linarith,(div_lt_iff₀ (by linarith : 0 < 1-2*θ)).mpr ?_⟩
  nlinarith only [hl,hu,mul_le_mul_of_nonneg_left hu he.le,he]

theorem large {θ ε : ℝ} (hθ : 0 < θ) (he : 0 < ε)
    (hm : (1+θ)/(1-2*θ) < 1+ε) (C : ℝ) :
    ∃ M : ℝ, 1 ≤ M ∧ (2/θ)^2 ≤ M ∧ ∀ K : ℝ, M ≤ K →
      (1+θ)/(1-2*θ)+C/K+K^2 * exp (-(θ^2/2)*K) ≤ 1+ε ∧
      exp (K*exp (-K)) ≤ 1+ε := by
  have h₁ : Tendsto (fun K : ℝ => (1+θ)/(1-2*θ)+C/K+K^2 * exp (-(θ^2/2)*K))
      atTop (𝓝 ((1+θ)/(1-2*θ))) := by
    simpa using ((tendsto_const_nhds (x := (1+θ)/(1-2*θ))).add
      (tendsto_const_nhds (x := C) |>.div_atTop tendsto_id)).add
      (sq_exp_decay (a := θ^2/2) (by positivity))
  have h₂ : Tendsto (fun K : ℝ => exp (K*exp (-K))) atTop (𝓝 1) := by
    simpa [Function.comp_def] using (continuous_exp.tendsto 0).comp (tendsto_pow_mul_exp_neg_atTop_nhds_zero 1)
  obtain ⟨N,h⟩ := eventually_atTop.mp
    ((h₁.eventually_lt_const hm).and (h₂.eventually_lt_const (by linarith : (1:ℝ) < 1+ε)))
  refine ⟨max (max 1 ((2/θ)^2)) N,(le_max_left _ _).trans (le_max_left _ _),
    (le_max_right _ _).trans (le_max_left _ _),fun K hK => ?_⟩
  obtain ⟨h₃,h₄⟩ := h K ((le_max_right _ _).trans hK)
  exact ⟨h₃.le,h₄.le⟩

theorem small {M ε : ℝ} (hM : 1 ≤ M) (he : 0 < ε) :
    ∃ T : ℝ, 0 < T ∧ ∀ μ : ℝ, T ≤ μ → ∀ R : ℝ, 1 ≤ R → (1+μ)/R ≤ M →
      ∃ p : ℝ, 0 ≤ p ∧ p ≤ 1 ∧
        p+(1-p)*exp (-(1-exp (-p*R))*μ/R) ≤ (1+ε)*exp (-(μ/R)) := by
  have hx : Tendsto (fun x : ℝ => exp (M*exp (-x))) atTop (𝓝 1) := by
    simpa [Function.comp_def] using (continuous_exp.tendsto (M*0)).comp
      (tendsto_exp_neg_atTop_nhds_zero.const_mul M)
  obtain ⟨x,hx₀,hx₁⟩ := ((eventually_gt_atTop (0:ℝ)).and
    (hx.eventually_lt_const (by linarith : (1:ℝ) < 1+ε/2))).exists
  let d := min 1 (ε/2*exp (-M))
  have hd : 0 < d := by unfold d; positivity
  have hm : 0 < M := zero_lt_one.trans_le hM
  refine ⟨x*M/d,by positivity,fun μ ht R hR hK => ?_⟩
  have hr : 0 < R := zero_lt_one.trans_le hR
  have hμ : 0 < μ := (by positivity : 0 < x*M/d).trans_le ht
  have hp : x/R ≤ d := by
    rw [div_le_iff₀ hr]
    rw [div_le_iff₀ hd] at ht
    have h := mul_le_mul_of_nonneg_right ((div_le_iff₀ hr).mp hK) hd.le
    apply le_of_mul_le_mul_right _ hm
    linarith only [h,ht,hd]
  have hk : μ/R ≤ M := (div_le_div_of_nonneg_right (by linarith : μ ≤ 1+μ) hr.le).trans hK
  have h₁ : x/R ≤ ε/2*exp (-(μ/R)) := by
    refine hp.trans ((min_le_right _ _).trans ?_)
    gcongr
  have h₂ : exp (-(1-exp (-(x/R)*R))*μ/R) ≤ (1+ε/2)*exp (-(μ/R)) := by
    rw [neg_mul (x/R), div_mul_cancel₀ _ hr.ne',
      show -(1-exp (-x))*μ/R = exp (-x)*(μ/R) + (-(μ/R)) by ring, exp_add]
    refine mul_le_mul_of_nonneg_right (le_trans ?_ hx₁.le) (exp_pos _).le
    rw [exp_le_exp, mul_comm]
    exact mul_le_mul_of_nonneg_right hk (exp_pos _).le
  refine ⟨x/R,by positivity,hp.trans (min_le_left _ _),?_⟩
  refine le_trans (add_le_add h₁ ((mul_le_of_le_one_left (exp_pos _).le
    (by linarith [show 0 < x/R by positivity])).trans h₂)) ?_
  exact le_of_eq (by ring)

end Envelope
end ACPD.Mixed
