import Supplement.Hubs.Basic
import Mixed.Bounds.BulkGeometry
import Mixed.Surplus.High

/-!
# A lower bound with two different weights

A typical word with no letter in the neighborhoods of the hubs must be
covered by an ordinary center. Other typical words have weight equal
to the reciprocal of the larger of the ordinary capacity and the
largest hub degree.
-/

noncomputable section
namespace ACPD.Mixed.Hubs
open Finset Factor
open scoped Classical BigOperators

def avoids (A : Factor) (T : Finset A.V) :
    (n : ℕ) → Finset (chain (row A n)).V
  | 0 => univ
  | n+1 => Tᶜ ×ˢ avoids A T n

private theorem mass_product (A B : Factor) (S : Finset A.V) (U : Finset B.V) :
    (A.box B).mass (S ×ˢ U) = A.mass S * B.mass U := by
  unfold mass
  rw [card_box, div_mul_div_comm]
  change (((S ×ˢ U).card : ℝ) / _) = _
  rw [card_product, Nat.cast_mul, Nat.cast_mul]

theorem mass_avoids (A : Factor) (T : Finset A.V) (n : ℕ) :
    (chain (row A n)).mass (avoids A T n) = (1 - A.mass T)^n := by
  induction n with
  | zero => rw [avoids, mass_univ, pow_zero]
  | succ n ih =>
    rw [avoids, pow_succ', ← ih, ← mass_compl]
    change (A.box (chain (row A n))).mass (Tᶜ ×ˢ avoids A T n) = _
    exact mass_product _ _ _ _

variable {A : Factor} {T : Finset A.V} {h D : ℝ}

/-- A word avoiding the exceptional letters cannot be reached even by a
single change from a center above the threshold. -/
private theorem safe_center (hh : 0 ≤ h)
    (ht : ∀ x y, A.G.Adj x y → h < A.deg y → x ∈ T) (n : ℕ)
    {x y : (chain (row A n)).V} (hs : x ∈ avoids A T n)
    (hx : maxCoordDeg (row A n) x ≤ h)
    (ha : x = y ∨ (chain (row A n)).G.Adj x y) :
    maxCoordDeg (row A n) y ≤ h := by
  induction n with
  | zero => exact hh
  | succ n ih =>
    obtain ⟨x,z⟩ := x
    obtain ⟨y,t⟩ := y
    change (x,z) ∈ Tᶜ ×ˢ avoids A T n at hs
    rw [mem_product, mem_compl] at hs
    change max (A.deg x) (maxCoordDeg (row A n) z) ≤ h at hx
    change max (A.deg y) (maxCoordDeg (row A n) t) ≤ h
    change (x,z) = (y,t) ∨ (A.G □ (chain (row A n)).G).Adj (x,z) (y,t) at ha
    rw [Prod.mk.injEq, SimpleGraph.boxProd_adj] at ha
    obtain ⟨hx,hz⟩ := max_le_iff.mp hx
    rcases ha with ⟨rfl,rfl⟩ | ⟨hxy,rfl⟩ | ⟨hzt,rfl⟩
    · exact max_le hx hz
    · exact max_le (not_lt.mp fun h' => hs.1 (ht x y hxy h')) hz
    · exact max_le hx (ih hs.2 hz (Or.inr hzt))

private theorem large_size (hh : 0 ≤ h) (hD : ∀ x, A.deg x ≤ D) (n : ℕ)
    (y : (chain (row A n)).V) (hy : h < maxCoordDeg (row A n) y) :
    (((chain (row A n)).coveredTargets (bulkTypical (row A n) h) y).card : ℝ) ≤ D := by
  let L := row A n
  let U := (chain L).coveredTargets (bulkTypical L h) y
  have hs : totalSurplus L D = 0 := by
    rw [surplus_row, surplus_zero A hD, mul_zero]
  have ht : ∀ x ∈ U, maxCoordDeg L x ≤ h :=
    fun _ hx => (mem_bulkTypical.mp (mem_coveredTargets.mp hx).1).1
  have hc : (chain L).Covers U {y} :=
    fun _ hx => ⟨y, mem_singleton_self _, (mem_coveredTargets.mp hx).2⟩
  have hb := cover_high_surplus L hh ht (fun z hz => (mem_singleton.mp hz).symm ▸ hy) hc D
  simpa only [card_singleton, Nat.cast_one, mul_one, hs, zero_mul, add_zero] using hb

private theorem dual_size (hh : 0 ≤ h) (hD : ∀ x, A.deg x ≤ D)
    (ht : ∀ x y, A.G.Adj x y → h < A.deg y → x ∈ T) (n : ℕ)
    (x : (chain (row A n)).V) (hx : x ∈ bulkTypical (row A n) h)
    (y : (chain (row A n)).V) (ha : x = y ∨ (chain (row A n)).G.Adj x y) :
    (((chain (row A n)).coveredTargets (bulkTypical (row A n) h) y).card : ℝ) ≤
      if x ∈ avoids A T n then width A n + 2*h else max (width A n + 2*h) D := by
  obtain ⟨hm,hd⟩ := mem_bulkTypical.mp hx
  rcases le_or_gt (maxCoordDeg (row A n) y) h with hy | hy
  · refine (card_coveredTargets_le _ _ _).trans ?_
    have hb := deg_le_add_maxCoordDeg _ ha
    rw [← width_eq]
    split
    · linarith only [hb, hd, hy]
    · exact le_max_of_le_left (by linarith only [hb, hd, hy])
  · have hs : x ∉ avoids A T n := fun hs => hy.not_ge (safe_center hh ht n hs hm ha)
    rw [ite_eq_right hs]
    exact le_max_of_le_right (large_size hh hD n y hy)

private theorem weight_mean (A : Factor) (U V : Finset A.V) {t u v : ℝ}
    (hp : 0 < t) (hu : t ≤ u) (hv : u ≤ v) :
    A.mass V * (t/u) + (1 - A.mass V) * (t/v) -
        (1 - 𝔼 x, if x ∈ U then (1:ℝ) else 0) ≤
      t * (𝔼 x, if x ∈ U then 1 / (if x ∈ V then u else v) else 0) := by
  have hV : (𝔼 x, if x ∈ V then (1:ℝ) else 0) = A.mass V := by
    rw [Fintype.expect_eq_sum_div_card, sum_boole, filter_mem_eq_inter, univ_inter, mass]
  have hsub (W : Finset A.V) : (1 - 𝔼 x, if x ∈ W then (1:ℝ) else 0) =
      𝔼 x, (1 - if x ∈ W then (1:ℝ) else 0) := by
    rw [expect_sub_distrib, Fintype.expect_const]
  rw [← hV, hsub V, hsub U, expect_mul, expect_mul, ← expect_add_distrib,
    ← expect_sub_distrib, mul_expect]
  refine expect_le_expect fun x _ => ?_
  by_cases h₁ : x ∈ U <;> by_cases h₂ : x ∈ V <;> simp [h₁, h₂]
  · exact (div_eq_mul_inv _ _).le
  · exact (div_eq_mul_inv _ _).le
  · exact (div_le_one (hp.trans_le hu)).mpr hu
  · exact (div_le_one (hp.trans_le (hu.trans hv))).mpr (hu.trans hv)

/-- Normalized two-weight estimate. The error term pays only for
atypical words, even when a neighbor of a hub occurs with high probability. -/
theorem lower (A : Factor) (T : Finset A.V) (n : ℕ)
    (hh : 0 < h) (hD : ∀ x, A.deg x ≤ D)
    (ht : ∀ x y, A.G.Adj x y → h < A.deg y → x ∈ T) :
    let t := width A n
    let q := (1 - A.mass T)^n
    q * (t/(t+2*h)) + (1-q) * (t / max (t+2*h) D) -
      2 * (n * A.second) / h^2 ≤ normalizedDominationDensity A.G n := by
  intro t q
  let L := row A n
  let d := fun x : (chain L).V => if x ∈ avoids A T n then t+2*h else max (t+2*h) D
  have hd := (chain L).expect_weighted_targets_le (bulkTypical L h) d
    (dual_size hh.le hD ht n)
  have hp := width_pos A n
  have h₁ := weight_mean (chain L) (bulkTypical L h) (avoids A T n) hp
    (le_add_of_nonneg_right (by positivity : 0 ≤ 2*h)) (le_max_left _ D)
  have h₂ := bulkTypical_mass L hh
  rw [mass_avoids] at h₁
  rw [energy_row] at h₂
  rw [density_eq]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hd hp.le)
  refine le_trans ?_ h₁
  exact sub_le_sub le_rfl (by linarith only [h₂])

end ACPD.Mixed.Hubs
