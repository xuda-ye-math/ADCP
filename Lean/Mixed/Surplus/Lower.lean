import Mixed.Surplus.High
import Mixed.Bounds.BulkGeometry

/-!
# A lower bound from the open-neighborhood surpluses of the factors

A center with small letter degrees can serve at most 1 + mean + 2h
typical targets. The remaining centers are charged to the coordinate
forced to change, using one surplus per factor for the whole cover.
-/

noncomputable section
namespace ADCP.Mixed.Factor
open Finset
open scoped Classical BigOperators

private theorem cover_low_price (L : List Factor) {T S : Finset (chain L).V} {h r : ℝ}
    (hh : 0 ≤ h) (hr : 1 + (chain L).mean + 2*h ≤ r)
    (hT : T ⊆ bulkTypical L h) (hS : ∀ y ∈ S, maxCoordDeg L y ≤ h)
    (hC : (chain L).Covers T S) :
    (T.card : ℝ) ≤ r * S.card := by
  have hs : T ⊆ S.biUnion ((chain L).coveredTargets T) := by
    intro x hx
    obtain ⟨y, hy, hxy⟩ := hC x hx
    exact mem_biUnion.mpr ⟨y, hy, mem_coveredTargets.mpr ⟨hx, hxy⟩⟩
  calc
    _ ≤ ((∑ y ∈ S, ((chain L).coveredTargets T y).card : ℕ) : ℝ) :=
      Nat.cast_le.mpr ((card_le_card hs).trans card_biUnion_le)
    _ ≤ ∑ _y ∈ S, r := by
      rw [Nat.cast_sum]
      refine sum_le_sum fun y hy => ?_
      by_cases hn : ((chain L).coveredTargets T y).Nonempty
      · obtain ⟨x, hx⟩ := hn
        obtain ⟨hx, ha⟩ := mem_coveredTargets.mp hx
        have hd := (mem_bulkTypical.mp (hT hx)).2
        refine (card_coveredTargets_le _ _ _).trans (le_trans ?_ hr)
        linarith only [deg_le_add_maxCoordDeg L ha, hS y hy, hd]
      · rw [not_nonempty_iff_eq_empty.mp hn, card_empty, Nat.cast_zero]
        linarith only [hr, hh, (chain L).mean_nonneg]
    _ = _ := by rw [sum_const, nsmul_eq_mul, mul_comm]

/-- Any cover of a subset of the typical targets pays for that subset up to
an additive loss bounded by the sum of factor surpluses. -/
theorem cover_bulkTypical_surplus (L : List Factor) {T S : Finset (chain L).V} {h r : ℝ}
    (hh : 0 ≤ h) (hr : 1 + (chain L).mean + 2*h ≤ r)
    (hT : T ⊆ bulkTypical L h) (hC : (chain L).Covers T S) :
    (T.card : ℝ) ≤ r * S.card + totalSurplus L r * Fintype.card (chain L).V := by
  have hb := SurplusCount.split hC (fun y => h < maxCoordDeg L y) r (totalSurplus L r) 0
  rw [add_zero] at hb
  refine hb ?_ ?_
  · intro U hU W _ hW hcov
    exact cover_high_surplus L hh (fun _ hx => (mem_bulkTypical.mp (hT (hU hx))).1)
      hW hcov r
  · intro U hU W _ hW hcov
    rw [zero_mul, add_zero]
    exact cover_low_price L hh hr (hU.trans hT) (fun y hy => le_of_not_gt (hW y hy)) hcov

/-- The price can be chosen independently of the typicality threshold
provided it bounds the closed degree of a small center meeting that demand. -/
theorem lower_density_surplus_of_le (L : List Factor) {h r : ℝ}
    (hh : 0 < h) (hr : 1 + (chain L).mean + 2*h ≤ r) :
    1 - 2 * energy L / h ^ 2 ≤ r * (chain L).frac + totalSurplus L r := by
  obtain ⟨S, hS, hs⟩ := (chain L).coverNumber_spec univ
  have hC : (chain L).Covers (bulkTypical L h) S := fun x _ => hS x (mem_univ _)
  have hb := cover_bulkTypical_surplus L hh.le hr (Subset.refl _) hC
  rw [hs, coverNumber_univ] at hb
  have hm := bulkTypical_mass L hh
  rw [Fintype.expect_eq_sum_div_card, sum_boole, filter_mem_eq_inter, univ_inter] at hm
  refine hm.trans ?_
  rw [frac, div_le_iff₀ (by positivity), add_mul, mul_assoc, div_mul_cancel₀ _ (by positivity)]
  exact hb

/-- Finite surplus lower bound at price 1 + mean + 2h. -/
theorem lower_density_surplus (L : List Factor) {h : ℝ} (hh : 0 < h) :
    1 - 2 * energy L / h ^ 2 ≤ (1 + (chain L).mean + 2*h) * (chain L).frac +
      totalSurplus L (1 + (chain L).mean + 2*h) :=
  lower_density_surplus_of_le L hh le_rfl

/-- Fixed relative slack. Only the energy divided by the square of
the closed mean enters the exceptional term. -/
theorem lower_density_surplus_delta (L : List Factor) {δ : ℝ} (hδ : 0 < δ) :
    1 - (8 / δ ^ 2) * (energy L / (1 + (chain L).mean) ^ 2) ≤
      (1 + δ) * (chain L).density + totalSurplus L ((1 + δ) * (1 + (chain L).mean)) := by
  let t := 1 + (chain L).mean
  have ht : 0 < t := add_pos_of_pos_of_nonneg one_pos (chain L).mean_nonneg
  have hh : 0 < δ * t / 2 := by positivity
  have hr : 1 + (chain L).mean + 2 * (δ * t / 2) ≤ (1 + δ) * t := by
    change t + 2 * (δ * t / 2) ≤ (1 + δ) * t
    exact le_of_eq (by ring)
  have hb := lower_density_surplus_of_le L hh hr
  have he : 2 * energy L / (δ * t / 2) ^ 2 = (8 / δ ^ 2) * (energy L / t ^ 2) := by
    field_simp
    ring
  rw [he, mul_assoc] at hb
  exact hb

end ADCP.Mixed.Factor
