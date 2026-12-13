import Power

/-! # Checks using the order m and dimension n as separate natural numbers -/

open Filter ADCP ADCP.Power
open scoped Topology Asymptotics

example : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ m : ℕ, 2 ≤ m →
    |(1 + n * (2 * ((m : ℝ) - 1) / m)) *
      dominationNumber (boxPower (SimpleGraph.pathGraph m) n) / (m : ℝ)^n - 1| < ε := by
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp (uniform_path_density ε hε)
  refine ⟨N, ?_⟩
  intro n hn m hm
  have h := hN n hn m hm
  simpa only [normalizedDominationDensity, path_average_degree, Fintype.card_fin,
    Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one] using h

example (m : ℕ → ℕ) (hm : ∀ n, 2 ≤ m n) :
    (fun n : ℕ => (dominationNumber (boxPower (SimpleGraph.pathGraph (m n)) n) : ℝ))
      ~[atTop] (fun n : ℕ => (m n : ℝ)^(n+1) / (2 * n * ((m n : ℝ) - 1))) :=
  varying_path_asymptotic m hm

#check ADCP.Power.adcp_bipartite
#check ADCP.Power.adcp_all_bipartite
#check ADCP.Power.adcp_connected_bipartite
#check ADCP.Power.bipartite_asymptotic
#check ADCP.Power.adcp_tree
#check ADCP.Power.dominationNumber_lower
#check ADCP.Power.adcp_path
#check ADCP.Power.path_density_limit
#check ADCP.Power.path_asymptotic
#check ADCP.Power.uniform_path_density
#check ADCP.Power.varying_path_density
#check ADCP.Power.varying_path_asymptotic
#check ADCP.Power.grid_lower_degree

#print axioms ADCP.Power.adcp_bipartite
#print axioms ADCP.Power.adcp_all_bipartite
#print axioms ADCP.Power.adcp_connected_bipartite
#print axioms ADCP.Power.bipartite_asymptotic
#print axioms ADCP.Power.adcp_tree
#print axioms ADCP.Power.dominationNumber_lower
#print axioms ADCP.Power.adcp_path
#print axioms ADCP.Power.path_density_limit
#print axioms ADCP.Power.path_asymptotic
#print axioms ADCP.Power.uniform_path_density
#print axioms ADCP.Power.varying_path_density
#print axioms ADCP.Power.varying_path_asymptotic
#print axioms ADCP.Power.grid_lower_degree
