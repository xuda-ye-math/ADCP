import Mixed.Examples.CliqueRows
import Mixed.Product.Powers

/-!
# Sparse complete factors at a prescribed total mean

Each factor has a rational fraction of complete rows. We keep the total
mean fixed as the number of factors increases. The isolated fraction
then tends to the exponential determined by the mean and the degree cap.
The degree is constant along edges, so the lower estimate for nonisolated
targets holds with zero slack.
-/

noncomputable section
namespace ADCP.Mixed
open Factor Filter
open scoped Topology

variable {Λ : ℝ} {D n : ℕ}

/-- The finite construction works at every sufficiently large dimension,
with the desired mean exactly. -/
theorem clique_product (h : RationalRate Λ) (hD : 1 ≤ D) (hn : 0 < n)
    (hsize : Λ / D ≤ (n : ℝ)) :
    ∃ L : List Factor, (chain L).mean = Λ ∧ (∀ A ∈ L, ∀ x, A.deg x ≤ D) ∧
      (chain L).isolatedFraction = (1 - Λ / D / n)^n ∧
      ∀ A ∈ L, ∀ x y, A.G.Adj x y → A.deg y = A.deg x := by
  have hu := (h.div_nat hD).div_nat hn
  have hle : Λ / D / (n : ℝ) ≤ 1 := by rwa [div_le_iff₀ (by positivity), one_mul]
  obtain ⟨A,hm,hd,hi,ha⟩ := Clique.sparse_clique hu hle hD
  refine ⟨List.replicate n A, ?_, ?_, ?_, ?_⟩
  · rw [mean_replicate, hm]
    field_simp
  · intro B hB
    rw [(List.mem_replicate.mp hB).2]
    exact hd
  · rw [isolatedFraction_replicate, hi]
  · intro B hB
    rw [(List.mem_replicate.mp hB).2]
    exact ha

/-- Every nonnegative rational total mean occurs for a product of
matchings, allowing isolated vertices in the individual matchings. -/
theorem matching_product (h : RationalRate Λ) :
    ∃ L : List Factor, (chain L).mean = Λ ∧ ∀ A ∈ L, ∀ x, A.deg x ≤ 1 := by
  obtain ⟨n,hn⟩ := exists_nat_gt Λ
  have hn' : 0 < n := Nat.cast_pos.mp (h.nonneg.trans_lt hn)
  obtain ⟨L,hm,hd,_⟩ := clique_product h (le_refl 1) hn' (by simpa using hn.le)
  exact ⟨L,hm,by simpa only [Nat.cast_one] using hd⟩

private theorem clique_density_lower (L : List Factor)
    (h : ∀ A ∈ L, ∀ x y, A.G.Adj x y → A.deg y = A.deg x) :
    (1 + (chain L).mean) * (chain L).isolatedFraction +
      (1 - (chain L).isolatedFraction)^2 ≤ (chain L).density := by
  have hv := (chain L).lower_with_isolated (le_refl (0 : ℝ)) fun _ _ hxy =>
    deg_chain_le_add_of_adj L (fun A hA x y he => by rw [h A hA x y he, add_zero]) hxy
  have hp : 0 < 1 + (chain L).mean := add_pos_of_pos_of_nonneg one_pos (mean_nonneg _)
  rw [add_zero] at hv
  have hb := mul_le_mul_of_nonneg_left hv hp.le
  rw [mul_add, mul_div_cancel₀ _ hp.ne'] at hb
  exact hb

/-- The disjoint-clique example has zero variation along edges, which
removes the degree cap from the denominator in the second term. -/
theorem clique_extremal_strong (h : RationalRate Λ) (hD : 1 ≤ D) (δ : ℝ) (hδ : 0 < δ) :
    ∃ L : List Factor, (chain L).mean = Λ ∧ (∀ A ∈ L, ∀ x, A.deg x ≤ D) ∧
      (1 + Λ) * Real.exp (-Λ / D) + (1 - Real.exp (-Λ / D))^2 - δ ≤ (chain L).density := by
  have hz : Tendsto (fun n : ℕ => (1 - Λ / D / n)^n) atTop (𝓝 (Real.exp (-Λ / D))) := by
    simpa only [neg_div, sub_eq_add_neg] using Real.tendsto_one_add_div_pow_exp (-Λ / D)
  have ht := (hz.const_mul (1 + Λ)).add ((hz.const_sub 1).pow 2)
  have hsize : ∀ᶠ n : ℕ in atTop, Λ / D ≤ (n : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  obtain ⟨n,hn,hs,hb⟩ := ((eventually_gt_atTop (0 : ℕ)).and
    (hsize.and (ht.eventually_const_lt (sub_lt_self _ hδ)))).exists
  obtain ⟨L,hm,hd,hi,ha⟩ := clique_product h hD hn hs
  have hh := clique_density_lower L ha
  rw [hm,hi] at hh
  exact ⟨L,hm,hd,hb.le.trans hh⟩

/-- The lower estimate in the normalization for general degree-capped
products. -/
theorem clique_extremal (h : RationalRate Λ) (hD : 1 ≤ D) (δ : ℝ) (hδ : 0 < δ) :
    ∃ L : List Factor, (chain L).mean = Λ ∧ (∀ A ∈ L, ∀ x, A.deg x ≤ D) ∧
      (1 + Λ) * Real.exp (-Λ / D) + (1 + Λ) * (1 - Real.exp (-Λ / D))^2 / (1 + Λ + D) -
        δ ≤ (chain L).density := by
  obtain ⟨L,hm,hd,hl⟩ := clique_extremal_strong h hD δ hδ
  refine ⟨L,hm,hd,le_trans (sub_le_sub ?_ le_rfl) hl⟩
  have hΛ := h.nonneg
  apply add_le_add le_rfl
  rw [div_le_iff₀' (by positivity)]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (sq_nonneg _)

end ADCP.Mixed
