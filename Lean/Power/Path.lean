import Power.Foundation.Paths
import Power.Bipartite.Fixed

/-!
# All fixed paths

For every m ≥ 2 fixed in advance, the n-fold Cartesian power of the
m-vertex path has domination number asymptotic to m^(n+1)/(2n(m-1)).
-/

noncomputable section
namespace ADCP.Power
open Filter SimpleGraph
open scoped Topology Asymptotics

theorem path_flips (m : ℕ) :
    Flips (pathGraph m) (fun i => (i.val : ZMod 2)) := by
  intro x y h
  change (y.val : ZMod 2) = x.val + 1
  rcases pathGraph_adj.mp h with h | h
  · rw [← h, Nat.cast_add, Nat.cast_one]
  · rw [← h, Nat.cast_add, Nat.cast_one, add_assoc, CharTwo.add_self_eq_zero, add_zero]

theorem path_no_isolates {m : ℕ} (hm : 2 ≤ m) : NoIsolates (pathGraph m) := by
  have : Nontrivial (Fin m) := Fin.nontrivial_iff_two_le.mpr hm
  exact (pathGraph_preconnected m).exists_adj_of_nontrivial

/-- The normalized density limit for every fixed path with at least two vertices. -/
theorem adcp_path (m : ℕ) (hm : 2 ≤ m) :
    Tendsto (normalizedDominationDensity (pathGraph m)) atTop (𝓝 1) := by
  have : Nontrivial (Fin m) := Fin.nontrivial_iff_two_le.mpr hm
  exact adcp_of_flips (path_flips m) (path_no_isolates hm)

/-- The same limit with the path's average degree written out. -/
theorem path_density_limit (m : ℕ) (hm : 2 ≤ m) :
    Tendsto (fun n : ℕ => (1 + n * (2 * ((m : ℝ) - 1) / m)) *
      dominationNumber (boxPower (pathGraph m) n) / (m : ℝ)^n) atTop (𝓝 1) := by
  apply (adcp_path m hm).congr
  intro n
  rw [normalizedDominationDensity, path_average_degree, Fintype.card_fin,
    Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]

/-- The leading term for the entire sequence of powers of each fixed path. -/
theorem path_asymptotic (m : ℕ) (hm : 2 ≤ m) :
    (fun n : ℕ => (dominationNumber (boxPower (pathGraph m) n) : ℝ)) ~[atTop]
      (fun n : ℕ => (m : ℝ)^(n+1) / (2 * (n : ℝ) * ((m : ℝ) - 1))) := by
  have : Nontrivial (Fin m) := Fin.nontrivial_iff_two_le.mpr hm
  have hμ := averageDegree_pos (path_no_isolates hm)
  have h := edge_asymptotic_of_density hμ (adcp_path m hm)
  simpa only [path_edges, Fintype.card_fin, Nat.cast_sub (by omega : 1 ≤ m),
    Nat.cast_one] using h

end ADCP.Power
