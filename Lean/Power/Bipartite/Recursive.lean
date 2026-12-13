import Power.Foundation.Recursive
import Power.Bipartite.Fixed

/-! # Bipartite graphs with isolated vertices -/

noncomputable section
namespace ACPD.Power
open Filter Finset
open scoped Topology Asymptotics Classical

variable {V : Type} [Fintype V] [Nonempty V] {G : SimpleGraph V}

/-- Every finite nonempty bipartite graph, including graphs with isolated vertices. -/
theorem acpd_all_bipartite (h : G.IsBipartite) :
    Tendsto (normalizedDominationDensity G) atTop (𝓝 1) := by
  have hμ : 0 ≤ averageDegree G := by unfold averageDegree; positivity
  rcases hμ.eq_or_lt with h0 | hpos
  · rw [funext (density_zero_average h0.symm)]
    exact tendsto_const_nhds
  obtain ⟨p, hp⟩ := flips_of_isBipartite h
  exact acpd_of_prefix hpos (prefix_of_lift hpos (lift_of_flips hp))

/-- The edge-count asymptotic whenever the bipartite graph has an edge. -/
theorem all_bipartite_asymptotic (h : G.IsBipartite) (he : 0 < G.edgeSet.ncard) :
    (fun n : ℕ => (dominationNumber (boxPower G n) : ℝ)) ~[atTop]
      (fun n : ℕ => (Fintype.card V : ℝ)^(n+1) / (2 * (n : ℝ) * G.edgeSet.ncard)) :=
  edge_asymptotic_of_density (by unfold averageDegree; positivity) (acpd_all_bipartite h)

end ACPD.Power
