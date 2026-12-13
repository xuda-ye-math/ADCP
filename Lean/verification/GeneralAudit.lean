import General

/-! # Unconditional checks for an arbitrary finite nonempty graph -/

open ADCP Filter
open scoped Asymptotics Topology BigOperators

variable {V : Type} [Fintype V] [Nonempty V]

example (G : SimpleGraph V) [DecidableRel G.Adj] :
    Tendsto (fun n : ℕ =>
      (1 + (n : ℝ) * (𝔼 v, (G.degree v : ℝ))) *
        (dominationNumber (boxPower G n) : ℝ) / (Fintype.card V : ℝ)^n) atTop (𝓝 1) := by
  rw [← averageDegree_eq_mean G]
  exact adcp G

example (G : SimpleGraph V) (he : 0 < G.edgeSet.ncard) :
    (fun n : ℕ => (dominationNumber (boxPower G n) : ℝ)) ~[atTop]
      (fun n => (Fintype.card V : ℝ)^(n+1) / (2 * (n:ℝ) * G.edgeSet.ncard)) :=
  dominationNumber_boxPower_asymptotic G he

#check ADCP.adcp
#check ADCP.adcp_explicit
#check ADCP.dominationNumber_boxPower_asymptotic
#check ADCP.General.supply
#check ADCP.General.Frame.choose_both
#check ADCP.General.Frame.freeze
#check ADCP.General.Frame.record_bound
#check ADCP.General.Web.choose_packing_mean
#check ADCP.General.Labels.targets
#check ADCP.General.prefix_of_supply
#check ADCP.Power.adcp_of_prefix

#print axioms ADCP.adcp
#print axioms ADCP.adcp_explicit
#print axioms ADCP.dominationNumber_boxPower_asymptotic
#print axioms ADCP.General.supply
#print axioms ADCP.General.Frame.choose_both
#print axioms ADCP.General.Frame.freeze
#print axioms ADCP.General.Frame.record_bound
#print axioms ADCP.General.Web.choose_packing_mean
#print axioms ADCP.General.Labels.targets
#print axioms ADCP.General.prefix_of_supply
#print axioms ADCP.Power.adcp_of_prefix
