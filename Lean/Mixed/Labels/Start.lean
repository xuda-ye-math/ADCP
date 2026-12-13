import Mixed.Labels.StartCount

/-! # Random labels on a block with a controlled second moment -/

noncomputable section
namespace ADCP.Mixed
open Finset
open scoped Classical BigOperators

open General Tests

namespace Label
variable {H : Factor} (F : Type) [Field F] [Fintype F] [DecidableEq F] {b : ℕ} [NeZero b]

omit [DecidableEq F] in
theorem mean_spoil (x : H.V) :
    (𝔼 φ : H.V → F × Fin b, ∑ y ∈ H.neighbors x, spoil H φ x y) ≤
      H.deg x / Fintype.card F + H.deg x ^ 2 / (Fintype.card F * (b:ℝ)) := by
  have hs (y : H.V) (hy : y ∈ H.neighbors x) :
      (𝔼 φ : H.V → F × Fin b, spoil H φ x y) ≤
        1 / Fintype.card F + H.deg x * (1 / (Fintype.card F * (b:ℝ))) := by
    have hne : y ≠ x := (mem_filter.mp hy).2.ne.symm
    simp only [spoil, expect_add_distrib, samePhase hne, expect_sum_comm]
    refine add_le_add le_rfl ?_
    calc
      _ = ∑ _ ∈ (H.neighbors x).erase y, (1:ℝ) / Fintype.card (F × Fin b) := by
        exact sum_congr rfl fun z hz => sameColor (Ne.symm (mem_erase.mp hz).1)
      _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card (erase_subset _ _)))
          (by positivity)
  rw [expect_sum_comm]
  refine (sum_le_sum hs).trans_eq ?_
  rw [sum_const, nsmul_eq_mul, Factor.deg]
  ring

theorem expected_initial (H : Factor) :
    H.mean ≤ (𝔼 φ : H.V → F × Fin b, (fromPair H φ).weight) +
      (H.mean / Fintype.card F + H.second / (Fintype.card F * (b:ℝ))) := by
  have he (x : H.V) :
      H.deg x ≤ (𝔼 φ : H.V → F × Fin b, (((fromPair H φ).seen x).card:ℝ)) +
        (H.deg x / Fintype.card F + H.deg x ^ 2 / (Fintype.card F * (b:ℝ))) := by
    have hh := expect_le_expect (s := univ) (fun (φ : H.V → F × Fin b) _ => seen_spoil H φ x)
    rw [Fintype.expect_const, expect_add_distrib] at hh
    exact hh.trans (add_le_add le_rfl (mean_spoil F x))
  have h := expect_le_expect (s := univ) (fun x _ => he x)
  rw [expect_add_distrib, expect_comm, expect_add_distrib] at h
  simp only [div_eq_mul_inv, ← expect_mul] at h
  simpa only [Factor.mean, Factor.second, weight, div_eq_mul_inv] using h

/-- The loss coefficient uses ordered pairs of neighbors. -/
theorem start (ha : H.admissible b) :
    HasLabel H F b ((1 - 8 / (Fintype.card F:ℝ)) * b) := by
  obtain ⟨φ,_,hφ⟩ := exists_le_of_le_expect univ_nonempty
    (le_refl (𝔼 φ : H.V → F × Fin b, (fromPair H φ).weight))
  have h := expected_initial (b := b) F H
  obtain ⟨h₁,h₂,h₃⟩ := ha
  have hf : 0 < (Fintype.card F:ℝ) := by positivity
  have hb : 0 < (b:ℝ) := by exact_mod_cast NeZero.pos b
  have hd : H.mean / Fintype.card F + H.second / (Fintype.card F * (b:ℝ)) ≤
      8 / (Fintype.card F:ℝ) * b := by
    calc
      _ ≤ 2*b / (Fintype.card F:ℝ) + 6*(b:ℝ)^2 / (Fintype.card F * (b:ℝ)) := by gcongr
      _ = _ := by field_simp; ring
  refine ⟨fromPair H φ, ?_⟩
  linarith only [h₁,hd,h,hφ]

end Label
end ADCP.Mixed
