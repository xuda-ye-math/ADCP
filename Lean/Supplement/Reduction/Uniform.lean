import General.Actions.Parameters
import General.Policy.Supply
import Supplement.Reduction.Alphabet
import Supplement.Reduction.Grid

/-!
# One reduction for every input rate and alphabet

The row parameter fixes the discount and the cost per block. For all
rates on a finite rational grid we use the same exponent in the supply
theorem, hence the same number of input blocks. The output alphabet
is padded to one size chosen independently of the rate.
-/

noncomputable section
namespace ADCP.Mixed
open General Filter
open scoped Classical

/-- Block-compression lemma (Section 5.5, Lemma 14): `J`, `J'`, and `0 < α < 1`
with `J' ≤ (1 - α) J` are fixed before the second-label alphabet size `L ≥ 1`
and the input rate `0 < τ ≤ 1 - β`. -/
theorem uniform_reduction (F : Type) [Field F] [Fintype F] [DecidableEq F] [CharP F 2]
    {σ β : ℝ} (hσ : 0 < σ) (hβ : 0 < β) (hβ' : β < 1) :
    ∃ (J J' : ℕ) (α : ℝ), 0 < J ∧ 0 < J' ∧ 0 < α ∧ α < 1 ∧ (J':ℝ) ≤ (1-α)*J ∧
      ∀ L : ℕ, 0 < L → ∀ τ : ℝ, 0 < τ → τ ≤ 1-β →
        ∀ B : Fin J → Factor,
          (∀ j, HasLabel (B j) F L (τ * (Fintype.card Fˣ * (L:ℝ)))) →
          HasLabel (Factor.bundle B) F (J'*L)
            ((τ-σ*α) * (J * (Fintype.card Fˣ * (L:ℝ)))) := by
  obtain ⟨C,_,hs⟩ := batch_supply F
  obtain ⟨m,hm,hpow,α,hα,hα',hcost,hsize⟩ :=
    Labels.parameters F C (show 0 < σ/2 by positivity) hβ hβ'.le
  have hg := Reduction.eventually_lower_grid (show 0 < (σ/2)*α by positivity)
    (hs m hm hpow)
  have hr : 0 < 1-α := sub_pos.mpr hα'
  have hlarge := (Labels.powers_large F).eventually (eventually_ge_atTop (1 / (1-α)))
  obtain ⟨k,hk,hl⟩ := (hg.and hlarge).exists
  let J := Fintype.card F ^ k
  let J' := ⌊(1-α)*J⌋₊
  have hJ : 0 < J := by unfold J; positivity
  have hJ' : 0 < J' := by
    apply Nat.floor_pos.mpr
    rw [mul_comm]
    exact (div_le_iff₀ hr).mp hl
  refine ⟨J,J',α,hJ,hJ',hα,hα',Nat.floor_le (by positivity),?_⟩
  intro L hL τ _ hτ B hB
  by_cases ht : τ ≤ (σ/2)*α
  · apply HasLabel.of_nonpos (Nat.mul_pos hJ' hL)
    exact mul_nonpos_of_nonpos_of_nonneg
      (by linarith only [ht,mul_pos hσ hα] : τ-σ*α ≤ 0) (by positivity)
  obtain ⟨t,hrat,_,hle,hround,I,iI,dI,J₀,hI,_,hcap,hready⟩ :=
    hk τ (lt_of_not_ge ht) (hτ.trans_lt (sub_lt_self _ hβ))
  have hJ₀ : J₀ ≤ J' := by
    apply Nat.le_floor
    rw [hI] at hcap
    exact hcap.trans (mul_le_mul_of_nonneg_right
      ((hsize t (hle.trans hτ)).trans (by linarith only [hα])) (Nat.cast_nonneg _))
  exact Reduction.lift_enumerated hL hI hJ₀ hready hrat hle
    (by linarith only [hround,hcost]) B hB

end ADCP.Mixed
