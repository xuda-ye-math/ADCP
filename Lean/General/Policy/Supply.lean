import General.Probability.Realize
import General.Policy.Freeze

/-!
# The finite supply theorem

Fixing the row space first makes both offer time scales independent of the
extension degree. We then take the field degree k-l for every sufficiently
large k. This gives exactly |F|^k blocks.
-/

noncomputable section
namespace ACPD.General
open Finset Filter
open scoped Classical BigOperators

theorem batch_supply (F : Type) [Field F] [Fintype F] [DecidableEq F] [CharP F 2] :
    BatchSupply F := by
  refine ⟨fee (Fintype.card Fˣ), fee_pos _, ?_⟩
  intro m hm hm' τ ht₀ ht
  obtain ⟨l,hl⟩ := hm'
  obtain ⟨K, iK, gK, fK, dK, hK⟩ := exists_rows F l
  have he : Fintype.card K = m := hK.trans hl.symm
  clear hl
  subst m
  obtain ⟨s₁,M₀,hpack⟩ := Frame.choose_both (F := F) hm ht₀ ht (markRate_pos hm)
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    (expense_large hm ht₀ ht (Fintype.card_prod K Fˣ) s₁)
  filter_upwards [eventually_ge_atTop (l+l+1+M₀+N)] with k hk
  let n := k-l
  have hn : l < n := by unfold n; omega
  obtain ⟨𝕂,iR,aR,fR,dR,hR,⟨g⟩⟩ := exists_frame F hK hn
  have hM : n < Fintype.card 𝕂 := by
    rw [hR]
    exact Nat.lt_two_pow_self.trans_le
      (Nat.pow_le_pow_left (Nat.succ_le_of_lt Fintype.one_lt_card) _)
  have hM₀ : M₀ ≤ Fintype.card 𝕂 := by unfold n at hM; omega
  obtain ⟨hw,hcost⟩ := hN (Fintype.card 𝕂) (by unfold n at hM; omega)
  obtain ⟨W₀,W,hsub,hW,hW₀⟩ := exists_palettes 𝕂 hm ht (Fintype.card Fˣ)
  have hw' : 0 < W.card := by rwa [hW]
  refine ⟨K × 𝕂, inferInstance, inferInstance, Fintype.card K * W.card, ?_, by positivity, ?_, ?_⟩
  · rw [Fintype.card_prod, hK, hR, ← pow_add, show l+n = k by unfold n; omega]
  · have heW : (W.card:ℝ) ≤ ratio (Fintype.card K) τ * Fintype.card 𝕂 := by
      rw [hW]
      exact Nat.floor_le (mul_nonneg (ratio_pos hm ht).le (Nat.cast_nonneg _))
    rw [Fintype.card_prod]
    push_cast
    calc
      _ ≤ Fintype.card K * (ratio (Fintype.card K) τ * Fintype.card 𝕂) := by gcongr
      _ = _ := by unfold ratio; ring
  intro L _ C _ _ P hP
  obtain ⟨A,B,fA,nA,fB,nB,f,b,hf,hb⟩ := exists_coins hm (NeZero.pos L) (P (0,0)) ht (hP _)
  have hP' : ∀ j e, (𝔼 s, Tests.ind (e ∈ P j s)) = τ := by
    simpa only [Frame.ind_of_ite] using hP
  obtain ⟨t₀,t₁,htime,hh⟩ := hpack g W₀ W hM₀ hW hW₀ hf hb hP'
  obtain ⟨encode,henc⟩ := exists_encode K L (card_pos.mp hw')
  have hp := g.freeze hf hP' hW hh hsub encode henc htime
    (D := fee (Fintype.card Fˣ) / ((Fintype.card K:ℝ) - 1)^2)
    (by rw [Fintype.card_prod K 𝕂, Nat.cast_mul]; exact hcost)
  obtain ⟨π,hπ⟩ := hp
  exact ⟨State K 𝕂 L, inferInstance, inferInstance, g.moves L, π, hπ⟩

/-- The i.i.d. specialization used for a fixed graph. -/
theorem supply (F : Type) [Field F] [Fintype F] [DecidableEq F] [CharP F 2] :
    Supply F := by
  obtain ⟨C,hC,h⟩ := batch_supply F
  refine ⟨C,hC,?_⟩
  intro m hm hm' L hq A _ _ P τ ht₀ ht hP
  let _ : NeZero L := ⟨hq.ne'⟩
  filter_upwards [h m hm hm' τ ht₀ ht] with k hk
  obtain ⟨J,iJ,dJ,J',hJ,hJ',hcap,hready⟩ := hk
  obtain ⟨X,iX,nX,a,π,hπ⟩ := hready (fun _ => P) (fun _ => hP)
  refine ⟨J,X,iJ,dJ,iX,nX,hJ,a,J'*L,by positivity,π,?_,hπ⟩
  rw [Nat.cast_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hcap (Nat.cast_nonneg _)

end ACPD.General
