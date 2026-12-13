import General.Powers.Graph
import General.Policy.Supply

/-!
# Asymptotic domination of Cartesian powers

For each fixed nonempty finite simple graph, including disconnected graphs
and graphs with isolated vertices, the normalized domination density tends
to one. The edge-count equivalent is stated separately with the necessary
positive-edge hypothesis.
-/

noncomputable section
namespace ADCP
open Filter
open scoped Topology Asymptotics

variable {V : Type} [Fintype V] [Nonempty V]

/-- The normalized ADCP limit for every fixed nonempty finite simple graph. -/
theorem adcp (G : SimpleGraph V) :
    Tendsto (normalizedDominationDensity G) atTop (𝓝 1) :=
  General.adcp_of_supply General.supply G

/-- The same limit with the normalization expanded. -/
theorem adcp_explicit (G : SimpleGraph V) :
    Tendsto (fun n : ℕ =>
      (1 + (n : ℝ) * (2 * (G.edgeSet.ncard : ℝ) / (Fintype.card V : ℝ))) *
      dominationNumber (boxPower G n) / (Fintype.card V : ℝ)^n) atTop (𝓝 1) :=
  adcp G

/-- The equivalent asymptotic formula when at least one edge exists. -/
theorem dominationNumber_boxPower_asymptotic (G : SimpleGraph V) (he : 0 < G.edgeSet.ncard) :
    (fun n : ℕ => (dominationNumber (boxPower G n) : ℝ)) ~[atTop]
      (fun n : ℕ => (Fintype.card V : ℝ)^(n+1) / (2 * (n : ℝ) * G.edgeSet.ncard)) :=
  General.asymptotic_of_supply General.supply G he

end ADCP
