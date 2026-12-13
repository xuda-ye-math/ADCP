import Power.Foundation.Asymptotics
import Power.Foundation.Product
import Power.Bipartite.Cover
import Power.Bipartite.Lift
import Power.Bipartite.Bridge

/-!
# Bipartite graphs without isolated vertices

A proper two-coloring makes the parity of each block flip on every edge.
This allows the fixed-table construction to act on all graph moves at once.
The proof uses no decomposition of the edge set into directions.
-/

noncomputable section
namespace ACPD.Power
open Filter
open scoped Topology Asymptotics

variable {V : Type} {G : SimpleGraph V} {p : V → ZMod 2}

theorem flips_of_isBipartite (h : G.IsBipartite) : ∃ p : V → ZMod 2, Flips G p := by
  obtain ⟨C⟩ := h
  refine ⟨fun x => ((C x).val : ZMod 2), fun x y hxy => ?_⟩
  exact (show ∀ a b : Fin 2, a ≠ b → (b.val : ZMod 2) = a.val + 1 by decide)
    (C x) (C y) (C.valid hxy)

variable [Fintype V]

section Nonempty
variable [Nonempty V]

/-- The lift estimates hold for every power of a bipartite graph. -/
theorem lift_of_flips (hp : Flips G p) : LiftStep G := by
  intro b q hq F hu hu' ε hε
  exact lift_step hp hq F hu hu' ε hε

/-- Both inequalities hold eventually along the full sequence of dimensions. -/
theorem acpd_of_flips (hp : Flips G p) (hn : NoIsolates G) :
    Tendsto (normalizedDominationDensity G) atTop (𝓝 1) := by
  have hμ := averageDegree_pos hn
  have hs := prefix_of_lift hμ (lift_of_flips hp)
  rw [funext (density_eq G)]
  apply tendsto_order.mpr
  constructor
  · intro a ha
    filter_upwards [density_lower hμ ((1-a)/2) (by linarith)] with n h
    linarith
  · intro a ha
    filter_upwards [density_upper_of_prefix hp hn hμ hs ((a-1)/2) (by linarith)] with n h
    linarith

/-- ACPD for any fixed finite nonempty bipartite graph with no isolated vertices. -/
theorem acpd_bipartite (h : G.IsBipartite) (hn : NoIsolates G) :
    Tendsto (normalizedDominationDensity G) atTop (𝓝 1) := by
  obtain ⟨p, hp⟩ := flips_of_isBipartite h
  exact acpd_of_flips hp hn

theorem bipartite_asymptotic (h : G.IsBipartite) (hn : NoIsolates G) :
    (fun n : ℕ => (dominationNumber (boxPower G n) : ℝ)) ~[atTop]
      (fun n : ℕ => (Fintype.card V : ℝ)^(n+1) / (2 * (n : ℝ) * G.edgeSet.ncard)) :=
  edge_asymptotic_of_density (averageDegree_pos hn) (acpd_bipartite h hn)

end Nonempty

/-- In particular, the asymptotic domination limit holds for every fixed nontrivial
connected finite bipartite simple graph. -/
theorem acpd_connected_bipartite [Nontrivial V] (h : G.IsBipartite) (hc : G.Connected) :
    Tendsto (normalizedDominationDensity G) atTop (𝓝 1) :=
  acpd_bipartite h hc.preconnected.exists_adj_of_nontrivial

theorem acpd_tree [Nontrivial V] (h : G.IsTree) :
    Tendsto (normalizedDominationDensity G) atTop (𝓝 1) :=
  acpd_connected_bipartite h.isBipartite h.connected

end ACPD.Power
