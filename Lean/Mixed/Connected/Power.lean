import Mixed.Connected.Limit
import Mixed.Results.Fixed

/-!
# Connected domination in Cartesian powers

For a fixed connected finite graph, the connected domination number
has the same first-order asymptotics as the domination number. The
normalized limit also holds for the one-vertex graph.
-/

noncomputable section
namespace ACPD.Mixed
open Finset Factor Filter
open scoped Classical BigOperators Topology Asymptotics

theorem connected_replicate_limit (A : Factor) (hc : A.G.Connected) :
    Tendsto (fun n => (chain (List.replicate n A)).connectedDensity) atTop (𝓝 1) := by
  have hc' (n : ℕ) : ∀ B ∈ List.replicate n A, B.G.Connected := by
    intro B hB
    rw [(List.mem_replicate.mp hB).2]
    exact hc
  rcases A.mean_nonneg.eq_or_lt with he | he
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le (replicate_limit A)
      (tendsto_const_nhds (x := (1 : ℝ)))
      (fun n => density_le_connectedDensity (connected_chain (hc' n))) ?_
    intro n
    change (chain (List.replicate n A)).connectedDensity ≤ 1
    rw [connectedDensity, mean_replicate, ← he, mul_zero, add_zero, one_mul]
    exact connectedFrac_le_one (connected_chain (hc' n))
  · let D := (Fintype.card A.V : ℝ)
    have hD : 1 ≤ D := by
      unfold D
      exact_mod_cast (Fintype.card_pos (α := A.V))
    have hd (n : ℕ) : ∀ B ∈ List.replicate n A, ∀ x, B.deg x ≤ D := by
      intro B hB
      rw [(List.mem_replicate.mp hB).2]
      exact fun x => Nat.cast_le.mpr (card_le_univ _)
    apply varying_connected_chain_density (fun n => List.replicate n A) D hD
      (Eventually.of_forall hc') (Eventually.of_forall hd)
    simp_rw [mean_replicate]
    exact tendsto_natCast_atTop_atTop.atTop_mul_const he

variable {V : Type}

theorem connected_boxPower (G : SimpleGraph V) (hc : G.Connected) (n : ℕ) :
    (boxPower G n).Connected := by
  induction n with
  | zero =>
    change (⊥ : SimpleGraph Unit).Connected
    exact SimpleGraph.Connected.of_subsingleton
  | succ n ih => exact hc.boxProd ih

variable [Fintype V]

def normalizedConnectedDominationDensity (G : SimpleGraph V) (n : ℕ) : ℝ :=
  (1 + n * averageDegree G) * connectedDominationNumber (boxPower G n) /
    (Fintype.card V : ℝ)^n

theorem Factor.connectedDensity_replicate (A : Factor) (n : ℕ) :
    (chain (List.replicate n A)).connectedDensity = normalizedConnectedDominationDensity A.G n := by
  obtain ⟨e⟩ := chain_replicate A n
  rw [connectedDensity, mean_replicate, mean_eq_average, connectedFrac,
    connectedDominationNumber_eq_of_iso e, card_chain, List.map_replicate, List.prod_replicate,
    Nat.cast_pow, normalizedConnectedDominationDensity, mul_div_assoc]

/-- The connected domination number has normalized limit one for all
finite connected graphs, including a singleton. -/
theorem fixed_connected_power (G : SimpleGraph V) (hc : G.Connected) :
    Tendsto (normalizedConnectedDominationDensity G) atTop (𝓝 1) := by
  let _ : Nonempty V := hc.nonempty
  exact (connected_replicate_limit (ofGraph G) hc).congr
    (connectedDensity_replicate (ofGraph G))

theorem connected_equivalent_domination (G : SimpleGraph V) (hc : G.Connected) :
    (fun n : ℕ => (connectedDominationNumber (boxPower G n) : ℝ)) ~[atTop]
      (fun n : ℕ => (dominationNumber (boxPower G n) : ℝ)) := by
  let _ : Nonempty V := hc.nonempty
  have h := (fixed_connected_power G hc).div (fixed_power G) one_ne_zero
  rw [div_one] at h
  apply Asymptotics.isEquivalent_of_tendsto_one
  refine h.congr fun n => ?_
  have hμ : 0 ≤ averageDegree G := by unfold averageDegree; positivity
  rw [Pi.div_apply, Pi.div_apply, normalizedConnectedDominationDensity, normalizedDominationDensity,
    div_div_div_cancel_right₀ (by positivity), mul_div_mul_left _ _ (by positivity)]

/-- The edge-count form when G has an edge. -/
theorem fixed_connected_asymptotic (G : SimpleGraph V) (hc : G.Connected)
    (he : 0 < G.edgeSet.ncard) :
    (fun n : ℕ => (connectedDominationNumber (boxPower G n) : ℝ)) ~[atTop]
      (fun n : ℕ => (Fintype.card V : ℝ)^(n+1) / (2 * (n:ℝ) * G.edgeSet.ncard)) := by
  let _ : Nonempty V := hc.nonempty
  exact (connected_equivalent_domination G hc).trans (fixed_asymptotic G he)

end ACPD.Mixed
