import Power.Foundation.Asymptotics
import Mixed.Results.Limit
import Mixed.Product.Powers
import Mixed.Bounds.BulkMoments

/-!
# Cartesian powers from the mixed product theorem

This route uses a single degree bound for the factors. The graph may be
disconnected, have isolated vertices, or have no edges.
-/

noncomputable section
namespace ACPD.Mixed
open Finset
open scoped Classical BigOperators
open Filter Factor
open scoped Topology Asymptotics

variable {V : Type} [Fintype V] [Nonempty V]

/-- Any factor can be repeated with a cap independent of the exponent. -/
theorem replicate_limit (A : Factor) :
    Tendsto (fun n => (chain (List.replicate n A)).density) atTop (𝓝 1) := by
  let D := (Fintype.card A.V : ℝ)
  have hD : 1 ≤ D := by
    unfold D
    exact_mod_cast (Fintype.card_pos (α := A.V))
  have hd (n : ℕ) : ∀ B ∈ List.replicate n A, ∀ x, B.deg x ≤ D := by
    intro B hB
    rw [(List.mem_replicate.mp hB).2]
    exact fun x => Nat.cast_le.mpr (card_le_univ _)
  rcases A.mean_nonneg.eq_or_lt with he|he
  · refine tendsto_const_nhds.congr fun n => ?_
    let L := List.replicate n A
    have hm : (chain L).mean = 0 := by rw [mean_replicate,← he,mul_zero]
    have hl := energy_le_of_deg_le (hd n)
    change energy L ≤ D * (chain L).mean at hl
    rw [hm,mul_zero] at hl
    have hu := one_le_energy_mul_frac L
    rw [hl.antisymm (energy_nonneg L),add_zero,one_mul] at hu
    change 1 = (chain L).density
    rw [Factor.density,hm,add_zero,one_mul]
    exact hu.antisymm (frac_le_one _)
  · apply varying_chain_density (fun n => List.replicate n A) D hD (Eventually.of_forall hd)
    simp_rw [mean_replicate]
    exact tendsto_natCast_atTop_atTop.atTop_mul_const he

/-- The original normalized limit, proved through the mixed theorem. -/
theorem fixed_power (G : SimpleGraph V) :
    Tendsto (normalizedDominationDensity G) atTop (𝓝 1) := by
  exact (replicate_limit (ofGraph G)).congr (density_replicate (ofGraph G))

/-- The edge formula requires a positive mean degree. -/
theorem fixed_asymptotic (G : SimpleGraph V) (he : 0 < G.edgeSet.ncard) :
    (fun n : ℕ => (dominationNumber (boxPower G n) : ℝ)) ~[atTop]
      (fun n : ℕ => (Fintype.card V : ℝ)^(n+1) / (2*(n:ℝ)*G.edgeSet.ncard)) :=
  Power.edge_asymptotic_of_density (by unfold averageDegree; positivity) (fixed_power G)

end ACPD.Mixed
