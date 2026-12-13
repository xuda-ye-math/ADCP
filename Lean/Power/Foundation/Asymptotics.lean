import ACPD.Foundation.Graph

/-! # From density to an edge-count asymptotic -/

noncomputable section
namespace ACPD.Power
open Filter
open scoped Topology Asymptotics

variable {V : Type} [Fintype V] [Nonempty V] {G : SimpleGraph V}

/-- For a graph of positive average degree, the density and leading-term
normalizations have the same limit. -/
theorem asymptotic_of_density (hμ : 0 < averageDegree G)
    (h : Tendsto (normalizedDominationDensity G) atTop (𝓝 1)) :
    (fun n : ℕ => (dominationNumber (boxPower G n) : ℝ)) ~[atTop]
      (fun n : ℕ => (Fintype.card V : ℝ)^n / (n * averageDegree G)) := by
  have ht : Tendsto (fun n : ℕ => 1 + n * averageDegree G) atTop atTop := by
    apply tendsto_atTop.2
    intro a
    filter_upwards [tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop (a / averageDegree G))] with n hn
    exact ((div_le_iff₀ hμ).mp hn).trans (le_add_of_nonneg_left zero_le_one)
  have h' := (tendsto_const_nhds (x := (1:ℝ))).sub (tendsto_inv_atTop_zero.comp ht)
  have hp := h'.mul h
  rw [sub_zero, one_mul] at hp
  apply Asymptotics.isEquivalent_of_tendsto_one
  apply hp.congr
  intro n
  change (1 - (1 + n * averageDegree G)⁻¹) * normalizedDominationDensity G n = _
  rw [Pi.div_apply, div_div_eq_mul_div, normalizedDominationDensity]
  field_simp
  ring

theorem edge_asymptotic_of_density (hμ : 0 < averageDegree G)
    (h : Tendsto (normalizedDominationDensity G) atTop (𝓝 1)) :
    (fun n : ℕ => (dominationNumber (boxPower G n) : ℝ)) ~[atTop]
      (fun n : ℕ => (Fintype.card V : ℝ)^(n+1) / (2 * (n : ℝ) * G.edgeSet.ncard)) := by
  apply (asymptotic_of_density hμ h).congr_right
  filter_upwards with n
  rw [averageDegree, ← mul_div_assoc, div_div_eq_mul_div, pow_succ]
  ring

end ACPD.Power
