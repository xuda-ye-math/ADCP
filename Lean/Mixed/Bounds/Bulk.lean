import Mixed.Bounds.BulkGeometry

/-!
# Lower bounds under a second-moment budget

The coarse bound `lower_density_budget` uses all targets. The sharper
`lower_density_bulk` uses only typical targets. On those targets the
reciprocal weight from `card_bulkTypical_le` admits an affine lower
bound in the neighbor excess, whose expectation we know exactly.
-/

noncomputable section
namespace ADCP.Mixed.Factor
open Finset
open scoped Classical BigOperators

private theorem bulk_tangent {t u v c : ℝ} (ht : 0 < t) (hu : t ≤ u)
    (hv : 0 < v) (hc : 2 ≤ c) :
    2 / c - v / (t * c ^ 2) ≤ u * (1 / max u v) := by
  have hp : 0 < c := by linarith only [hc]
  rw [mul_one_div]
  rcases le_total v u with h | h
  · rw [max_eq_left h, div_self (ht.trans_le hu).ne']
    exact (sub_le_self _ (by positivity)).trans ((div_le_one hp).mpr hc)
  · rw [max_eq_right h]
    refine le_trans ?_ (div_le_div_of_nonneg_right hu hv.le)
    field_simp
    linarith only [sq_nonneg (t*c-v)]

private theorem bulk_scaled (L : List Factor) {h c : ℝ} (hh : 0 < h) (hc : 2 ≤ c) :
    2 / c * (1 - 2 * energy L / h ^ 2) -
      (1 + (energy L - (chain L).mean)) / ((1 + (chain L).mean) * c ^ 2) ≤
        (1 + (chain L).mean + 2*h) * (chain L).frac := by
  let t := 1 + (chain L).mean
  let u := t + 2*h
  let v := fun x => 1 + wordExcess L x
  let T := bulkTypical L h
  let f := fun x => if x ∈ T then (1 : ℝ) else 0
  let d := fun x => max u (v x)
  have ht : 0 < t := add_pos_of_pos_of_nonneg one_pos (chain L).mean_nonneg
  have hu : t ≤ u := le_add_of_nonneg_right (by positivity)
  have hp : 0 < c := by linarith only [hc]
  have hv (x : (chain L).V) : 0 < v x :=
    add_pos_of_pos_of_nonneg one_pos (wordExcess_nonneg L x)
  have hm : (𝔼 x, v x) = 1 + (energy L - (chain L).mean) := by
    unfold v
    rw [expect_add_distrib, Fintype.expect_const, expect_wordExcess]
  have hw : (𝔼 x, if x ∈ T then 1 / d x else 0) ≤ (chain L).frac :=
    expect_weighted_targets_le _ T d fun _ hx _ ha => card_bulkTypical_le L hx ha
  calc
    _ ≤ 2 / c * (𝔼 x, f x) - (𝔼 x, v x) / (t * c ^ 2) := by
      rw [hm]
      exact sub_le_sub (mul_le_mul_of_nonneg_left (bulkTypical_mass L hh) (by positivity)) le_rfl
    _ = 𝔼 x, (2 / c * f x - v x / (t * c ^ 2)) := by
      rw [expect_sub_distrib, mul_expect, expect_div]
    _ ≤ u * (𝔼 x, if x ∈ T then 1 / d x else 0) := by
      rw [mul_expect]
      refine expect_le_expect fun x _ => ?_
      unfold f d
      by_cases hx : x ∈ T
      · rw [ite_eq_left hx, ite_eq_left hx, mul_one]
        exact bulk_tangent ht hu (hv x) hc
      · rw [ite_eq_right hx, ite_eq_right hx, mul_zero, mul_zero]
        exact sub_le_self _ (div_nonneg (hv x).le (by positivity))
    _ ≤ _ := mul_le_mul_of_nonneg_left hw (ht.trans_le hu).le

/-- The typical-target estimate with the actual energy of the product. -/
theorem lower_density_bulk_energy (L : List Factor) {h c : ℝ} (hh : 0 < h) (hc : 2 ≤ c) :
    (1 + (chain L).mean) / (1 + (chain L).mean + 2*h) *
      (2 / c * (1 - 2 * energy L / h ^ 2) -
        (1 + (energy L - (chain L).mean)) / ((1 + (chain L).mean) * c ^ 2)) ≤
      (chain L).density := by
  have hm := (chain L).mean_nonneg
  rw [density, div_mul_eq_mul_div, div_le_iff₀ (by positivity), mul_assoc,
    mul_comm (chain L).frac]
  exact mul_le_mul_of_nonneg_left (bulk_scaled L hh hc) (by positivity)

/-- Finite lower bound for a second-moment budget of (1+s) times the mean. -/
theorem lower_density_bulk (L : List Factor) {s h c : ℝ} (_hs : 0 ≤ s)
    (hE : energy L ≤ (1+s)*(chain L).mean) (hh : 0 < h) (hc : 2 ≤ c) :
    (1 + (chain L).mean) / (1 + (chain L).mean + 2*h) *
      (2 / c * (1 - 2 * energy L / h ^ 2) -
        (1 + s * (chain L).mean) / ((1 + (chain L).mean) * c ^ 2)) ≤
      (chain L).density := by
  have hm := (chain L).mean_nonneg
  refine le_trans ?_ (lower_density_bulk_energy L hh hc)
  refine mul_le_mul_of_nonneg_left (sub_le_sub le_rfl ?_) (by positivity)
  exact div_le_div_of_nonneg_right (by linarith only [hE]) (by positivity)

end ADCP.Mixed.Factor
