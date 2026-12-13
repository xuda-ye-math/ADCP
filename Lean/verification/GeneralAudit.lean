import General

/-! # Unconditional checks for an arbitrary finite nonempty graph -/

open ACPD Filter
open scoped Asymptotics Topology BigOperators

variable {V : Type} [Fintype V] [Nonempty V]

example (G : SimpleGraph V) [DecidableRel G.Adj] :
    Tendsto (fun n : ℕ =>
      (1 + (n : ℝ) * (𝔼 v, (G.degree v : ℝ))) *
        (dominationNumber (boxPower G n) : ℝ) / (Fintype.card V : ℝ)^n) atTop (𝓝 1) := by
  rw [← averageDegree_eq_mean G]
  exact acpd G

example (G : SimpleGraph V) (he : 0 < G.edgeSet.ncard) :
    (fun n : ℕ => (dominationNumber (boxPower G n) : ℝ)) ~[atTop]
      (fun n => (Fintype.card V : ℝ)^(n+1) / (2 * (n:ℝ) * G.edgeSet.ncard)) :=
  dominationNumber_boxPower_asymptotic G he

#check ACPD.acpd
#check ACPD.acpd_explicit
#check ACPD.dominationNumber_boxPower_asymptotic
#check ACPD.General.supply
#check ACPD.General.Frame.choose_both
#check ACPD.General.Frame.freeze
#check ACPD.General.Frame.record_bound
#check ACPD.General.Web.choose_packing_mean
#check ACPD.General.Labels.targets
#check ACPD.General.prefix_of_supply
#check ACPD.Power.acpd_of_prefix

#print axioms ACPD.acpd
#print axioms ACPD.acpd_explicit
#print axioms ACPD.dominationNumber_boxPower_asymptotic
#print axioms ACPD.General.supply
#print axioms ACPD.General.Frame.choose_both
#print axioms ACPD.General.Frame.freeze
#print axioms ACPD.General.Frame.record_bound
#print axioms ACPD.General.Web.choose_packing_mean
#print axioms ACPD.General.Labels.targets
#print axioms ACPD.General.prefix_of_supply
#print axioms ACPD.Power.acpd_of_prefix
