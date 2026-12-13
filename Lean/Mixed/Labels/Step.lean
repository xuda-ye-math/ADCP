import Mixed.Labels.Rate
import General.Actions.Parameters
import General.Policy.Supply

/-!
# A uniform step with a prescribed lower rate

Exact rational input rates allow deterministic thinning of finite laws.
Rounding the required rate down consumes half of the slack released by
the drop in the alphabet size.
-/

noncomputable section
namespace ACPD.Mixed
open Finset
open scoped Classical BigOperators

open Filter General

theorem lower_rational {x ε : ℝ} (hx : 0 < x) (he : 0 < ε) :
    ∃ t : ℝ, RationalRate t ∧ 0 < t ∧ t ≤ x ∧ x - ε ≤ t := by
  obtain ⟨b,hb⟩ := exists_nat_gt (1 / min x ε)
  have hm : 0 < min x ε := lt_min hx he
  have hb' : 0 < (b:ℝ) := (one_div_pos.mpr hm).trans hb
  have hb₀ : 0 < b := by exact_mod_cast hb'
  have h := (div_lt_iff₀ hm).mp hb
  have hx' := h.trans_le (mul_le_mul_of_nonneg_left (min_le_left _ _) hb'.le)
  have he' := h.trans_le (mul_le_mul_of_nonneg_left (min_le_right _ _) hb'.le)
  refine ⟨(⌊b*x⌋₊:ℝ) / b, ⟨_,b,hb₀,rfl⟩, ?_, ?_, ?_⟩
  · have hu := Nat.floor_pos.mpr hx'.le
    positivity
  · rw [div_le_iff₀ hb', mul_comm]
    exact Nat.floor_le (by positivity)
  · rw [le_div_iff₀ hb']
    linarith only [Nat.lt_floor_add_one ((b:ℝ)*x),he']

def Discounts (F : Type) [Field F] [Fintype F] [DecidableEq F] (σ β α : ℝ) : Prop :=
  ∀ τ : ℝ, 0 < τ → τ ≤ 1-β →
  ∃ (J : Type) (_ : Fintype J) (_ : DecidableEq J) (J' : ℕ) (t c : ℝ),
    0 < Fintype.card J ∧ 0 < J' ∧ RationalRate t ∧ t ≤ τ ∧
      τ - σ*α ≤ t-c ∧ (J':ℝ) ≤ (1-α)*Fintype.card J ∧ Ready F J J' t c

theorem discounts (F : Type) [Field F] [Fintype F] [DecidableEq F] [CharP F 2]
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hβ' : β ≤ 1) :
    ∃ h : ℝ, 0 < h ∧ h < 1 ∧ Discounts F α β h := by
  obtain ⟨C,_,hs⟩ := batch_supply F
  obtain ⟨m,hm,hpow,h,hh,hh',hcost,hsize⟩ :=
    Labels.parameters F C (show 0 < α/2 by positivity) hβ hβ'
  refine ⟨h,hh,hh',fun x hx hxb => ?_⟩
  obtain ⟨t,hr,ht,htx,hxt⟩ := lower_rational hx (show 0 < (α/2)*h by positivity)
  have ht' : t ≤ 1-β := htx.trans hxb
  obtain ⟨k,J,fJ,dJ,L,hJ,hL,hcap,hready⟩ :=
    (hs m hm hpow t ht (by linarith)).exists
  refine ⟨J,fJ,dJ,L,t,_,?_,hL,hr,htx,?_,?_,hready⟩
  · rw [hJ]; positivity
  · linarith only [hcost,hxt]
  · exact hcap.trans (mul_le_mul_of_nonneg_right
      ((hsize t ht').trans (by linarith)) (Nat.cast_nonneg _))

end ACPD.Mixed
