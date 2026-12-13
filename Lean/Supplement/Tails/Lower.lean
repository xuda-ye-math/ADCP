import Supplement.Tails.Jump

/-!
# Lower bounds away from large neighboring degrees

A target in the restricted set can be covered only from a word whose
degree is at most the original degree plus the chosen threshold.
-/

noncomputable section
namespace ADCP.Mixed
open Factor Finset
open scoped Classical BigOperators

/-- Lower estimate for an arbitrary nonnegative threshold, with the
square of the exact probability of avoiding high-degree neighbors. -/
theorem jump_tail_lower (L : List Factor) {D : ℝ} (hD : 0 ≤ D) :
    (1 - jumpTail L D)^2 ≤ (1 + (chain L).mean + D) * (chain L).frac := by
  let T := univ.filter fun x => wordJump L x ≤ D
  have hm : ((T.card : ℝ) / Fintype.card (chain L).V) = 1 - jumpTail L D := by
    have hsum : (𝔼 x, if wordJump L x ≤ D then (1:ℝ) else 0) + jumpTail L D = 1 := by
      rw [jumpTail,← expect_add_distrib]
      refine Eq.trans ?_ (Fintype.expect_const (ι := (chain L).V) (1:ℝ))
      refine expect_congr rfl fun x _ => ?_
      rcases le_or_gt (wordJump L x) D with h|h
      · rw [ite_eq_left h,ite_eq_right h.not_gt,add_zero]
      rw [ite_eq_right h.not_ge,ite_eq_left h,zero_add]
    rw [Fintype.expect_eq_sum_div_card,sum_boole] at hsum
    exact eq_sub_of_add_eq hsum
  have hw : ∀ x ∈ T, ∀ y, x = y ∨ (chain L).G.Adj x y →
      (chain L).deg y ≤ (chain L).deg x + D := by
    intro x hx y h
    exact (deg_le_add_wordJump L h).trans (add_le_add_right (mem_filter.mp hx).2 _)
  have hp : 0 < 1 + (chain L).mean + D :=
    add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg one_pos (mean_nonneg _)) hD
  rw [← hm,mul_comm,← div_le_iff₀ hp]
  exact lower_subset _ T hD hw

/-- Linear error bound when the allowed neighbor degree is a fraction
of the total mean. No tail moment assumption enters this estimate. -/
theorem jump_tail_density (L : List Factor) {δ : ℝ} (hδ : 0 ≤ δ) :
    1 - δ - 2 * jumpTail L (δ * (chain L).mean) ≤ (chain L).density := by
  have h := jump_tail_lower L (mul_nonneg hδ (chain L).mean_nonneg)
  have hp : 0 < 1 + δ := add_pos_of_pos_of_nonneg one_pos hδ
  apply le_of_mul_le_mul_left _ hp
  rw [density]
  linarith only [h,mul_nonneg hδ (chain L).frac_nonneg,
    sq_nonneg (δ + jumpTail L (δ * (chain L).mean))]

theorem uniform_jump_tail_lower (ε : ℝ) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ L : List Factor,
      jumpTail L (δ * (chain L).mean) ≤ δ → 1 - ε < (chain L).density := by
  refine ⟨ε/4,by positivity,fun L h => ?_⟩
  linarith only [jump_tail_density L (by positivity : 0 ≤ ε/4),h,he]

end ADCP.Mixed
