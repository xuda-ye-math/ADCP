import Power

/-! # Checks using the order m and dimension n as separate natural numbers -/

open Filter ACPD ACPD.Power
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

#check ACPD.Power.acpd_bipartite
#check ACPD.Power.acpd_all_bipartite
#check ACPD.Power.acpd_connected_bipartite
#check ACPD.Power.bipartite_asymptotic
#check ACPD.Power.acpd_tree
#check ACPD.Power.dominationNumber_lower
#check ACPD.Power.acpd_path
#check ACPD.Power.path_density_limit
#check ACPD.Power.path_asymptotic
#check ACPD.Power.uniform_path_density
#check ACPD.Power.varying_path_density
#check ACPD.Power.varying_path_asymptotic
#check ACPD.Power.grid_lower_degree

#print axioms ACPD.Power.acpd_bipartite
#print axioms ACPD.Power.acpd_all_bipartite
#print axioms ACPD.Power.acpd_connected_bipartite
#print axioms ACPD.Power.bipartite_asymptotic
#print axioms ACPD.Power.acpd_tree
#print axioms ACPD.Power.dominationNumber_lower
#print axioms ACPD.Power.acpd_path
#print axioms ACPD.Power.path_density_limit
#print axioms ACPD.Power.path_asymptotic
#print axioms ACPD.Power.uniform_path_density
#print axioms ACPD.Power.varying_path_density
#print axioms ACPD.Power.varying_path_asymptotic
#print axioms ACPD.Power.grid_lower_degree
