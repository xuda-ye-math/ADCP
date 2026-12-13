import Mixed.Bounds.BulkMoments

/-!
# Typical targets in a mixed product

The squared fluctuation of the total degree and the squared largest
letter degree each have expectation bounded by the energy. We charge
every atypical target to the sum of these two quantities.
-/

noncomputable section
namespace ADCP.Mixed.Factor
open Finset
open scoped Classical BigOperators

/-- The largest single-letter degree in a word, with zero for the empty word. -/
def maxCoordDeg : (L : List Factor) → (chain L).V → ℝ
  | [], _ => 0
  | A :: L, (x,z) => max (A.deg x) (maxCoordDeg L z)

theorem maxCoordDeg_nonneg (L : List Factor) (x : (chain L).V) :
    0 ≤ maxCoordDeg L x := by
  cases L with
  | nil => exact le_rfl
  | cons A L =>
    obtain ⟨x,z⟩ := x
    exact (A.deg_nonneg x).trans (le_max_left _ _)

theorem expect_maxCoordDeg_sq_le (L : List Factor) :
    (𝔼 x, maxCoordDeg L x ^ 2) ≤ energy L := by
  induction L with
  | nil => simp [maxCoordDeg, energy, chain]
  | cons A L ih =>
    change (𝔼 x : A.V × (chain L).V, max (A.deg x.1) (maxCoordDeg L x.2) ^ 2) ≤
      A.second + energy L
    calc
      _ ≤ 𝔼 x : A.V × (chain L).V, (A.deg x.1 ^ 2 + maxCoordDeg L x.2 ^ 2) := by
        refine expect_le_expect fun x _ => ?_
        rcases le_total (A.deg x.1) (maxCoordDeg L x.2) with h | h
        · rw [max_eq_right h]
          exact le_add_of_nonneg_left (sq_nonneg _)
        · rw [max_eq_left h]
          exact le_add_of_nonneg_right (sq_nonneg _)
      _ ≤ A.second + energy L := by
        rw [← univ_product_univ, expect_product]
        simp_rw [expect_add_distrib, Fintype.expect_const]
        exact add_le_add_right ih _

theorem expect_deg_deviation_sq_le (L : List Factor) :
    (𝔼 x, ((chain L).deg x - (chain L).mean) ^ 2) ≤ energy L := by
  simp_rw [sub_sq, expect_add_distrib, expect_sub_distrib, ← expect_mul,
    ← mul_expect, Fintype.expect_const]
  rw [← mean, ← second]
  change _ ≤ (L.map second).sum
  linarith only [second_chain_le L]

def smallWords (L : List Factor) (h : ℝ) : Finset (chain L).V :=
  univ.filter fun x => maxCoordDeg L x ≤ h

def bulkTypical (L : List Factor) (h : ℝ) : Finset (chain L).V :=
  (smallWords L h).filter fun x => (chain L).deg x ≤ (chain L).mean + h

variable {L : List Factor} {h : ℝ} {x : (chain L).V}

theorem mem_smallWords : x ∈ smallWords L h ↔ maxCoordDeg L x ≤ h := by
  simp [smallWords]

theorem mem_bulkTypical : x ∈ bulkTypical L h ↔
    maxCoordDeg L x ≤ h ∧ (chain L).deg x ≤ (chain L).mean + h := by
  rw [bulkTypical, mem_filter, mem_smallWords]

private theorem atypical_charge (hh : 0 < h) (hx : x ∉ bulkTypical L h) :
    h ^ 2 ≤ ((chain L).deg x - (chain L).mean) ^ 2 + maxCoordDeg L x ^ 2 := by
  by_cases hm : maxCoordDeg L x ≤ h
  · have hd : h ≤ (chain L).deg x - (chain L).mean := by
      have hh' : ¬ (chain L).deg x ≤ (chain L).mean + h :=
        fun he => hx (mem_bulkTypical.mpr ⟨hm, he⟩)
      linarith only [hh']
    exact (pow_le_pow_left₀ hh.le hd _).trans (le_add_of_nonneg_right (sq_nonneg _))
  · exact (pow_le_pow_left₀ hh.le (le_of_not_ge hm) _).trans
      (le_add_of_nonneg_left (sq_nonneg _))

/-- A Chebyshev bound for total degree and a simultaneous bound for every letter. -/
theorem bulkTypical_mass (L : List Factor) {h : ℝ} (hh : 0 < h) :
    1 - 2 * energy L / h ^ 2 ≤
      (𝔼 x, if x ∈ bulkTypical L h then (1 : ℝ) else 0) := by
  let D := fun x => ((chain L).deg x - (chain L).mean) ^ 2 + maxCoordDeg L x ^ 2
  have hD : (𝔼 x, D x) ≤ 2 * energy L := by
    unfold D
    rw [expect_add_distrib, two_mul]
    exact add_le_add (expect_deg_deviation_sq_le L) (expect_maxCoordDeg_sq_le L)
  calc
    _ ≤ 1 - (𝔼 x, D x) / h ^ 2 :=
      sub_le_sub_left (div_le_div_of_nonneg_right hD (sq_nonneg _)) _
    _ = 𝔼 x, (1 - D x / h ^ 2) := by
      rw [expect_sub_distrib, Fintype.expect_const, expect_div]
    _ ≤ _ := by
      refine expect_le_expect fun x _ => ?_
      by_cases hx : x ∈ bulkTypical L h
      · rw [ite_eq_left hx]
        exact sub_le_self _ (div_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _))
      · rw [ite_eq_right hx, sub_nonpos, le_div_iff₀ (by positivity), one_mul]
        exact atypical_charge hh hx

end ADCP.Mixed.Factor
