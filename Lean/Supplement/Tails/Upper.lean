import Supplement.Tails.Trim
import Mixed.Results.Limit

/-!
# An upper bound from a small degree tail

The tolerated relative tail depends only on the error. After fixing
the degree threshold, the required mean is uniform in all factor lists.
-/

noncomputable section
namespace ADCP.Mixed
open Factor

private theorem density_after_trim {L M : List Factor} {δ : ℝ} (hδ : 0 ≤ δ)
    (h : (chain L).mean ≤ (chain M).mean + 2 * (δ * (chain L).mean))
    (hf : (chain L).frac ≤ (chain M).frac) :
    (1 - 2*δ) * (chain L).density ≤ (chain M).density := by
  have hm : (1 - 2*δ) * (1 + (chain L).mean) ≤ 1 + (chain M).mean := by
    linarith only [h,hδ]
  rw [density,density,← mul_assoc]
  exact mul_le_mul hm hf (chain L).frac_nonneg (add_nonneg zero_le_one (chain M).mean_nonneg)

/-- Once the mean is large enough, a fixed relative bound on the tail
suffices for all lists of any size and with arbitrary factor orders. -/
theorem uniform_degree_tail_upper (ε : ℝ) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ D : ℝ, 1 ≤ D → ∃ M : ℝ, 0 < M ∧
      ∀ L : List Factor, M ≤ (chain L).mean →
        degreeTail L D ≤ δ * (chain L).mean → (chain L).density < 1 + ε := by
  let δ := (ε/4)/(1+ε)
  have hδ : 0 < δ := by unfold δ; positivity
  have hδe : δ * (1+ε) = ε/4 := div_mul_cancel₀ _ (by positivity)
  have hsmall : 0 < 1 - 2*δ := by
    apply pos_of_mul_pos_left _ (by positivity : 0 ≤ 1+ε)
    linarith only [he,hδe]
  have hhalf : 2 * δ ≤ 1/2 := by
    apply le_of_mul_le_mul_right _ (by positivity : 0 < 1+ε)
    linarith only [hδe]
  refine ⟨δ,hδ,?_⟩
  intro D hD
  obtain ⟨M,hM,hcap⟩ := uniform_chain_density D (ε/2) hD (by positivity)
  refine ⟨2*M,by positivity,?_⟩
  intro L hm ht
  obtain ⟨K,hK,hmean,hf⟩ := trim_product L (zero_le_one.trans hD)
  have h₁ : M ≤ (chain K).mean := by
    linarith only [hmean,ht,hm,mul_le_mul_of_nonneg_right hhalf (chain L).mean_nonneg]
  have h₂ := (abs_lt.mp (hcap K hK h₁)).2
  have h₃ := density_after_trim hδ.le (by linarith only [hmean,ht]) hf
  apply lt_of_mul_lt_mul_left _ hsmall.le
  linarith only [h₂,h₃,hδe]

end ADCP.Mixed
