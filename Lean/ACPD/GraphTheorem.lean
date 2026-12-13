import ACPD.GraphModel
import ACPD.Theorem

/-!
# The result for the iterated graph product

This file states the limit using a simple graph, its average degree and
the minimum size of a closed-neighborhood cover of its box power.
-/

noncomputable section
namespace ACPD
open Filter
open scoped Topology Asymptotics BigOperators

theorem averageDegree_pathGraph_three : averageDegree (SimpleGraph.pathGraph 3) = 4/3 := by
  rw [averageDegree, ncard_pathGraph_three_edges, card_pathGraph_three_vertices]
  norm_num

theorem density_pathGraph_three (n : ℕ) :
    normalizedDominationDensity (SimpleGraph.pathGraph 3) n = density n := by
  rw [normalizedDominationDensity, averageDegree_pathGraph_three, card_pathGraph_three_vertices,
    ← show pathPower n = boxPower (SimpleGraph.pathGraph 3) n from rfl,
    dominationNumber_pathPower, density, Nat.cast_ofNat]
  ring

/-- The ACPD limit in the graph notation, for the path on three vertices. -/
theorem acpd_pathGraph_three :
    Tendsto (normalizedDominationDensity (SimpleGraph.pathGraph 3)) atTop (𝓝 1) := by
  rw [funext density_pathGraph_three]
  exact acpd_p3

/-- Minimum closed-neighborhood cover size in the iterated Cartesian product. -/
theorem dominationNumber_pathPower_asymptotic :
    (fun n : ℕ => (dominationNumber (pathPower n) : ℝ)) ~[atTop]
      (fun n : ℕ => (3 : ℝ)^(n+1) / (4*n)) := by
  simp_rw [dominationNumber_pathPower]
  exact gamma_p3_asymptotic

/-- The same asymptotic with the edge and vertex counts left in the formula. -/
theorem pathGraph_three_asymptotic :
    (fun n : ℕ => (dominationNumber (boxPower (SimpleGraph.pathGraph 3) n) : ℝ)) ~[atTop]
      (fun n : ℕ => (Fintype.card (Fin 3) : ℝ)^(n+1) /
        (2 * (n : ℝ) * (SimpleGraph.pathGraph 3).edgeSet.ncard)) := by
  rw [card_pathGraph_three_vertices, ncard_pathGraph_three_edges]
  simp_rw [Nat.cast_ofNat, show ∀ n : ℕ, 2 * (n : ℝ) * 2 = 4 * n from fun n => by ring]
  exact dominationNumber_pathPower_asymptotic

end ACPD
