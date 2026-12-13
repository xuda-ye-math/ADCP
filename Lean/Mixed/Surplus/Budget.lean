import Mixed.Surplus.SavingsLoss

/-!
# The logarithmic moment condition

The sum of the individual second moments is at most R times the total
mean. The gap above the logarithmic threshold must tend to infinity.
-/

noncomputable section
namespace ACPD.Mixed
open Finset
open scoped Classical BigOperators
open Filter Real Factor
open scoped Topology

variable {ι : Type*} {l : Filter ι} {L : ι → List Factor} {R : ι → ℝ}

structure Budget (L : ι → List Factor) (R : ι → ℝ) (l : Filter ι) : Prop where
  valid : ∀ᶠ n in l, 1 ≤ R n
  bound : ∀ᶠ n in l, energy (L n) ≤ R n * (chain (L n)).mean
  gap : Tendsto (fun n => (chain (L n)).mean/R n - log (1+(chain (L n)).mean)) l atTop

namespace Budget

theorem large (h : Budget L R l) :
    Tendsto (fun n => (1+(chain (L n)).mean)/R n) l atTop := by
  refine tendsto_atTop_mono' l ?_ h.gap
  filter_upwards [h.valid] with n hn
  have hm := (chain (L n)).mean_nonneg
  exact (sub_le_self _ (log_nonneg (by linarith))).trans
    (div_le_div_of_nonneg_right (by linarith) (by positivity))

theorem small (h : Budget L R l) :
    Tendsto (fun n => energy (L n)/(1+(chain (L n)).mean)^2) l (𝓝 0) := by
  refine tendsto_const_nhds.squeeze' h.large.inv_tendsto_atTop ?_ ?_
  · exact Eventually.of_forall fun n => div_nonneg (energy_nonneg _) (sq_nonneg _)
  filter_upwards [h.valid,h.bound] with n hR hb
  have hm := (chain (L n)).mean_nonneg
  rw [Pi.inv_apply,inv_div]
  field_simp
  linarith

theorem remainder (h : Budget L R l) {θ : ℝ} (hθ : 0 < θ) (C : ℝ) :
    Tendsto (fun n =>
      let t := 1+(chain (L n)).mean
      let K := t/R n
      C/K + K^2*exp (-(θ^2/2)*K) +
        t*exp (-(chain (L n)).mean/R n)*exp (K*exp (-K))) l (𝓝 0) := by
  have h₁ := (tendsto_const_nhds (x := C)).div_atTop h.large
  have h₂ := (Envelope.sq_exp_decay (a := θ^2/2) (by positivity)).comp h.large
  have h₃ : Tendsto (fun n => (1+(chain (L n)).mean) * exp (-(chain (L n)).mean/R n))
      l (𝓝 0) := by
    refine (tendsto_exp_neg_atTop_nhds_zero.comp h.gap).congr fun n => ?_
    have hm := (chain (L n)).mean_nonneg
    simp only [Function.comp_apply]
    rw [neg_sub,sub_eq_add_neg,exp_add,exp_log (by positivity :
      0 < 1+(chain (L n)).mean),neg_div]
  have h₄ := (continuous_exp.tendsto 0).comp
    ((tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp h.large)
  simpa only [zero_mul,add_zero,pow_one,Function.comp_def] using
    (h₁.add h₂).add (h₃.mul h₄)

end Budget
end ACPD.Mixed
