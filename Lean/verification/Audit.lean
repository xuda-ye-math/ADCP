import ADCP

/-!
# Public statements and trust check

These tests use the library's public import. The first argument to
`boxPower` is the actual path graph from mathlib.
-/

open Filter ADCP
open scoped Topology Asymptotics BigOperators Classical

example : Tendsto
    (fun n : ℕ =>
      (1 + n * (𝔼 v : Fin 3, ((SimpleGraph.pathGraph 3).degree v : ℝ))) *
        dominationNumber (boxPower (SimpleGraph.pathGraph 3) n) / (Fintype.card (Fin 3) : ℝ)^n)
    atTop (𝓝 1) := by
  simp_rw [← averageDegree_eq_mean]
  exact adcp_pathGraph_three

example : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    |(1 + 4 * (n : ℝ) / 3) * dominationNumber (boxPower (SimpleGraph.pathGraph 3) n) /
      (3 : ℝ)^n - 1| < ε := by
  simpa only [Real.dist_eq, pathPower] using Metric.tendsto_atTop.mp
    (show Tendsto (fun n : ℕ => (1 + 4 * (n : ℝ) / 3) * dominationNumber (pathPower n) /
      3^n) atTop (𝓝 1) by simpa only [dominationNumber_pathPower] using adcp_p3)

example :
    (fun n : ℕ => (dominationNumber (boxPower (SimpleGraph.pathGraph 3) n) : ℝ))
      ~[atTop] (fun n : ℕ => (3 : ℝ)^(n+1) / (4*n)) :=
  dominationNumber_pathPower_asymptotic

#check adcp_pathGraph_three
#check dominationNumber_pathPower_asymptotic
#check pathGraph_three_asymptotic
#check adcp_p3
#check adcp_p3_ratio
#check gamma_p3_asymptotic
#check gamma_lower
#check dominationNumber_pathPower
#check wordIsoPathPower
#check averageDegree_eq_mean
#print normalizedDominationDensity
#print averageDegree
#print IsDominatingSet
#print dominationNumber
#print axioms adcp_pathGraph_three
#print axioms dominationNumber_pathPower_asymptotic
#print axioms pathGraph_three_asymptotic
#print axioms averageDegree_eq_mean
#print axioms dominationNumber_pathPower
#print axioms dominationNumber_spec
#print axioms adcp_p3
#print axioms adcp_p3_ratio
#print axioms gamma_p3_asymptotic
#print axioms gamma_lower
#print axioms frozen_supply
#print axioms ADCP.Packing.System.small_population
