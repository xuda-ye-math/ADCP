import Mixed.Reserve.Size

/-! # Combining a single coloring with the cost on the remaining suffix -/

noncomputable section
namespace ADCP.Mixed
open Finset
open scoped Classical BigOperators

namespace Reserve.Parameters

variable {ε : ℝ} {k : ℕ} (p : Parameters ε k) {t u w q m R C : ℝ}

theorem adjusted (ht : 0 < t) (hw : (1-3*p.θ)*t ≤ w)
    (hq : (1-2*p.η)*w ≤ q) :
    (1-4*p.θ)*t ≤ q ∧ w ≤ 2*q := by
  have ht' := p.θ_lt
  have hle := p.η_le
  have hw' : 0 ≤ w := (mul_nonneg (by linarith) ht.le).trans hw
  constructor
  · calc
      _ ≤ (1-2*p.η) * ((1-3*p.θ)*t) := by
        rw [← mul_assoc]
        apply mul_le_mul_of_nonneg_right _ ht.le
        nlinarith only [hle,mul_nonneg p.η_pos.le p.θ_pos.le]
      _ ≤ _ := (mul_le_mul_of_nonneg_left hw (by linarith)).trans hq
  · nlinarith only [hq,mul_le_mul_of_nonneg_right
      (show 1/2 ≤ 1-2*p.η by linarith) hw']

theorem scale (he : 0 < ε) (D : Demand)
    (ht : 0 < t) (hu : p.θ*t ≤ u) (hR : 0 ≤ R) (hC : 0 ≤ C)
    (hq : 0 < q) (hsize : (1-4*p.θ)*t ≤ q) :
    D.mass / q + 6*p.η*((1+ε)/u*D.mass + C*(R/u)^k*D.price) ≤
      (1+ε)/t*D.mass + C*(R/t)^k*D.price := by
  have hu' := (mul_pos p.θ_pos ht).trans_le hu
  have hm := D.mass_nn
  have hp := D.price_nn
  have ht' := p.θ_pos
  have hη := p.η_pos
  have h₁ : D.mass / q ≤ (1+ε/2)/t * D.mass := by
    rw [div_eq_inv_mul]
    refine mul_le_mul_of_nonneg_right ?_ hm
    rw [← one_div, div_le_div_iff₀ hq ht, one_mul]
    exact (one_mul t).symm.le.trans ((mul_le_mul_of_nonneg_right p.first ht.le).trans
      (by rw [mul_assoc]; gcongr))
  have h₂ : 6*p.η*((1+ε)/u*D.mass) ≤ (ε/2)/t*D.mass := by
    rw [← mul_assoc, ← mul_div_assoc]
    refine mul_le_mul_of_nonneg_right ?_ hm
    rw [div_le_div_iff₀ hu' ht]
    exact (mul_le_mul_of_nonneg_right p.rest ht.le).trans (by rw [mul_assoc]; gcongr)
  have h₃ : 6*p.η*(C*(R/u)^k*D.price) ≤ C*(R/t)^k*D.price := by
    have hs : p.θ * (R/u) ≤ R/t := by
      rw [← mul_div_assoc, div_le_div_iff₀ hu' ht]
      linarith only [mul_le_mul_of_nonneg_left hu hR]
    calc
      _ ≤ p.θ^k*(C*(R/u)^k*D.price) :=
        mul_le_mul_of_nonneg_right p.absorb (by positivity)
      _ = C*(p.θ*(R/u))^k*D.price := by rw [mul_pow]; ring
      _ ≤ _ := by gcongr
  rw [mul_add, ← add_assoc]
  refine add_le_add ((add_le_add h₁ h₂).trans_eq ?_) h₃
  ring

theorem repairStep (he : 0 < ε) (D : Demand) (A B : Factor)
    (ht : 0 < t) (hu : p.θ*t ≤ u) (hR : 0 ≤ R) (hC : 0 ≤ C)
    (hw : (1-3*p.θ)*t ≤ w)
    {Q : Type} [Fintype Q] [DecidableEq Q] [Nonempty Q] (f : A.V → Q)
    (hf : (1-2*p.η)*w ≤ A.weight f) (hsize : (Fintype.card Q:ℝ) ≤ (1+p.η)*w)
    (hbound : A.weight f ≤ Fintype.card Q)
    (hB : D.cost B ≤ (1+ε)/u*D.mass + C*(R/u)^k*D.price) :
    D.cost (A.box B) ≤ (1+ε)/t*D.mass + C*(R/t)^k*D.price := by
  have hq : 0 < (Fintype.card Q:ℝ) := by positivity
  obtain ⟨hlarge,hsmall⟩ := p.adjusted ht hw (hf.trans hbound)
  have hmiss : (Fintype.card Q:ℝ) - A.weight f ≤ 6*p.η*Fintype.card Q := by
    linarith only [hsize,hf,mul_le_mul_of_nonneg_left hsmall p.η_pos.le]
  have h := D.repair A B f
  refine le_trans ?_ (p.scale he D ht hu hR hC hq hlarge)
  rw [← mul_le_mul_iff_right₀ hq, mul_add, mul_div_cancel₀ _ hq.ne']
  refine h.trans (add_le_add le_rfl ?_)
  rw [← mul_assoc (Fintype.card Q:ℝ), mul_comm (Fintype.card Q:ℝ)]
  exact mul_le_mul hmiss hB (D.cost_nn _) (by have := p.η_pos; positivity)

end Reserve.Parameters
end ADCP.Mixed
