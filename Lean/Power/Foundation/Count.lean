import Power.Foundation.Lower

/-! # The number of colors seen and missing -/

noncomputable section
namespace ADCP.Power
open Finset
open scoped BigOperators Classical

variable {V : Type} [Fintype V] [Nonempty V] {b q : ℕ}

theorem meanU_le_degree (G : SimpleGraph V) (F : Vec V b → Fin q) :
    meanU G F ≤ (b : ℝ) * averageDegree G := by
  rw [← mean_neighbors]
  exact expect_le_expect fun x _ => Nat.cast_le.mpr card_image_le

theorem missing_eq (G : SimpleGraph V) (F : Vec V b → Fin q) :
    (missing G F : ℝ) = ((q : ℝ) - meanU G F) * (Fintype.card V : ℝ)^b := by
  have h (x : Vec V b) : (univ.filter (Sees G F x)) = available G F x := by
    ext c
    simp [Sees, available]
  have hm (x : Vec V b) : ((univ.filter fun c => ¬ Sees G F x c).card : ℝ) =
      (q : ℝ) - (available G F x).card := by
    rw [← h, eq_sub_iff_add_eq, ← Nat.cast_add, add_comm,
      card_filter_add_card_filter_not, card_univ, Fintype.card_fin]
  have hv : (Fintype.card V : ℝ)^b ≠ 0 := by positivity
  rw [missing, card_filter, Fintype.sum_prod_type, Nat.cast_sum, meanU,
    Fintype.expect_eq_sum_div_card, card_vec, Nat.cast_pow, sub_mul, div_mul_cancel₀ _ hv]
  simp_rw [← card_filter, hm]
  rw [sum_sub_distrib, sum_const, card_univ, card_vec, nsmul_eq_mul, Nat.cast_pow, mul_comm]

end ADCP.Power
