import Mixed.Reserve.RepairCore
import Supplement.Supremum.ClarkSuen
import Supplement.Supremum.Isolated

/-!
# Splitting one factor into two

Adjoin as many isolated vertices as there are original vertices, then
use two copies of the new factor. This keeps the total mean and sum of
second moments. Above the fraction `7/8`, the change improves domination
density strictly whenever the original factor has positive mean.
-/

noncomputable section
namespace ACPD.Mixed.Factor
open Finset
open scoped Classical

/-- Add a second copy of the vertex set, with no edges on that copy. -/
theorem exists_dilution (A : Factor) :
    ∃ B : Factor, B.mean = A.mean / 2 ∧ B.second = A.second / 2 ∧
      (∀ D : ℝ, 0 ≤ D → (∀ x, A.deg x ≤ D) → ∀ y, B.deg y ≤ D) ∧
      ∀ W : Factor, (W.box B).frac = (W.frac + (W.box A).frac) / 2 := by
  let I := ofGraph (⊥ : SimpleGraph A.V)
  have hi (x : I.V) : I.deg x = 0 := by
    have he : I.neighbors x = ∅ := by
      ext y
      exact iff_of_false (fun hy => (mem_filter.mp hy).2) (notMem_empty _)
    simp [deg,he]
  have hm : I.mean = 0 := by simp [mean,hi]
  have hs : I.second = 0 := by simp [second,hi]
  have hr : A.rightShare I = 1 / 2 := by
    change (Fintype.card A.V : ℝ) / (Fintype.card A.V + Fintype.card A.V : ℝ) = _
    field_simp
    ring
  refine ⟨A.disj I, ?_, ?_, ?_, ?_⟩
  · rw [mean_disj, hr, hm]
    ring
  · rw [second_disj, hr, hs]
    ring
  · rintro D hD h (x|x)
    · rw [deg_disj_inl]
      exact h x
    · rw [deg_disj_inr, hi]
      exact hD
  · intro W
    rw [frac_box_disj, hr, frac_box_edgeless W I (fun _ _ h => h)]
    ring

private theorem quadratic (B X : Factor) (b : ℝ)
    (h : ∀ U : Factor, (U.box B).frac = (1-b)*U.frac + b*(U.box X).frac) (W : Factor) :
    ((W.box B).box B).frac = (1-b)^2*W.frac + 2*b*(1-b)*(W.box X).frac +
        b^2*((W.box X).box X).frac := by
  have he : ((W.box B).box X).Similar ((W.box X).box B) :=
    ((box_assoc W B X).trans ((Similar.refl W).box (box_comm B X))).trans
      (box_assoc W X B).symm
  rw [h (W.box B), h W, he.frac, h (W.box X)]
  ring

private theorem positive_gap (W X : Factor) (hW : 7 / 8 < W.frac)
    (hX : ∀ x, ∃ y, X.G.Adj x y) :
    0 < W.frac - 2*(W.box X).frac + ((W.box X).box X).frac := by
  have hu := frac_box_le_right W X
  have hl := frac_box_lower (W.box X) X
  have hs := mul_le_mul_of_nonneg_left hu (frac_nonneg (W.box X))
  nlinarith only [hl, hs, hu.trans (frac_le_half X hX), hW,
    sq_nonneg ((W.box X).frac - 1/2)]

/-- The gain is `a² (F₀ - 2F₁ + F₂) / 4`, where `a` is the fraction
of nonisolated vertices of the factor being replaced. -/
theorem exists_improving_split (W A : Factor) (ha : 0 < A.mean)
    (ht : 7 / 8 < (W.box A).frac) :
    ∃ B : Factor, B.mean = A.mean / 2 ∧ B.second = A.second / 2 ∧
      (∀ D : ℝ, 0 ≤ D → (∀ x, A.deg x ≤ D) → ∀ y, B.deg y ≤ D) ∧
      (W.box A).frac < ((W.box B).box B).frac := by
  obtain ⟨X,a,hX,hpos,hf⟩ := exists_active_part A ha
  obtain ⟨B,hm,hs,hd,hb⟩ := exists_dilution A
  have hb' (U : Factor) : (U.box B).frac = (1-a/2)*U.frac + (a/2)*(U.box X).frac := by
    rw [hb, hf]
    ring
  refine ⟨B,hm,hs,hd,?_⟩
  have hg := positive_gap W X (ht.trans_le (frac_box_le_left W A)) hX
  rw [hf W, quadratic B X (a/2) hb' W]
  have h := mul_pos (sq_pos_of_pos hpos) hg
  linarith only [h]

end ACPD.Mixed.Factor
