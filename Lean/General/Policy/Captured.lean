import General.Policy.Aggregate

/-! # Counting the outputs before a seed is fixed -/

noncomputable section
namespace ADCP.General.Frame
open Finset
open scoped Classical BigOperators

variable {F K A B C : Type} [Field F] [AddCommGroup K] [Module F K] [Fintype K] [DecidableEq K]
   [Fintype F] [DecidableEq F] [Fintype A] [Nonempty A] [Fintype B] [Nonempty B]
   [Fintype C] [Nonempty C] {L : ℕ} [NeZero L]

variable {𝕂 : Type} [Field 𝕂] [Algebra F 𝕂] [Fintype 𝕂] [DecidableEq 𝕂]
    (g : Frame F K 𝕂)
    {f : A → Prop} {b : B → Prop} {P : K × 𝕂 → C → Finset (Token F L)}
    {τ ξ : ℝ} {W₀ W : Finset 𝕂} {r t₀ t₁ s₁ : ℕ}
    (hf : (𝔼 s, Tests.ind (f s)) = markRate (Fintype.card K))
    (hP : ∀ j e, (𝔼 s, Tests.ind (e ∈ P j s)) = τ)
    (hm : 3 ≤ Fintype.card K) (ht₀ : 0 < τ) (ht : τ < 1)
    (hW : W.card = ⌊ratio (Fintype.card K) τ * Fintype.card 𝕂⌋₊)
    (hh : g.goodHistories f b P W₀ W ξ t₀ t₁)
    (hsub : W₀ ⊆ W) (encode : Paint K 𝕂 L → Fin r)
    (henc : Set.InjOn encode {z | z.2.1 ∈ W})
    (htime : t₁ ≤ s₁ * (Fintype.card K * Fintype.card (State K 𝕂 L)))

variable [CharP F 2]

include hf hP hsub henc hW hh in
theorem captured :
    τ * (Fintype.card (K × 𝕂) * (Fintype.card Fˣ * (L:ℝ))) ≤
      (𝔼 s : Trial K 𝕂 A B C, 𝔼 w₀ : History K 𝕂 L t₀, 𝔼 w₁ : History K 𝕂 L t₁, 𝔼 X,
        ((outcomes (g.moves L) (g.policy (flags f b s) W₀ W w₀ w₁ encode) X (table P s)).card : ℝ)) +
      debit (Fintype.card K) (Fintype.card Fˣ) (Fintype.card (Dir F K)) (Fintype.card 𝕂) τ ξ *
        (Fintype.card (K × 𝕂) * (Fintype.card Fˣ * (L:ℝ))) := by
  have hi := input_card (I := Place K 𝕂) (J := K × 𝕂) (A := A) (B := B) P hP
  unfold Token at hi
  rw [Fintype.card_prod Fˣ (Fin L), Fintype.card_fin, Nat.cast_mul] at hi
  have h := expect_le_expect (s := univ) (fun (s : Trial K 𝕂 A B C) _ =>
    expect_le_expect (s := univ) (fun (w₀ : History K 𝕂 L t₀) _ =>
    expect_le_expect (s := univ) (fun (w₁ : History K 𝕂 L t₁) _ =>
    expect_le_expect (s := univ) (fun X _ =>
      g.policy_record_bound (flags f b s) W₀ W w₀ w₁ (table P s) hsub encode henc X))))
  simp only [expect_add_distrib, Fintype.expect_const] at h
  rw [← hi] -- keep the factors of the loss separate below
  change (𝔼 s : Trial K 𝕂 A B C, ∑ j, ((table P s j).card:ℝ)) ≤ _
  refine h.trans ?_
  rw [add_assoc, debit, add_mul]
  exact add_le_add le_rfl (add_le_add (g.lossTotal hf hW hh)
    (g.duplicateTotal (b := b) (C := C) hf))

end ADCP.General.Frame
