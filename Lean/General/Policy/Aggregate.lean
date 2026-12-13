import General.Policy.QueriesRecord
import General.Policy.Selection
import General.Counting.Loss
import General.Policy.Expense

/-! # Aggregate unmatched arrivals and duplicate records -/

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

include hf in
theorem duplicateTotal :
    (𝔼 s : Trial K 𝕂 A B C, 𝔼 X : State K 𝕂 L, ∑ o : Report F K 𝕂 L,
        g.duplicates (flags f b s) X o) ≤
      (Fintype.card (Dir F K) : ℝ)^2 * (markRate (Fintype.card K)^2 + 1 / Fintype.card 𝕂) *
        (Fintype.card (K × 𝕂) * (Fintype.card Fˣ * (L:ℝ))) := by
  simp only [expect_sum_comm]
  refine (sum_le_sum fun o _ => g.expect_duplicates_le (C := C) (b := b) hf o).trans_eq ?_
  simp only [sum_const, nsmul_eq_mul, card_univ, Report, Paint, Fintype.card_prod,
    Fintype.card_fin, Nat.cast_mul]
  ring

variable [CharP F 2]

include hf hW hh in
theorem lossTotal :
    (𝔼 s : Trial K 𝕂 A B C, 𝔼 w₀ : History K 𝕂 L t₀, 𝔼 w₁ : History K 𝕂 L t₁,
      𝔼 X, ∑ j : K × 𝕂, ∑ c : Token F L, g.loss (flags f b s) W₀ W w₀ w₁ (table P s)
        (j.1,c.1) ((g.moves L).act j c X)) ≤
      (ξ + ξ + (Fintype.card Fˣ : ℝ) * markRate (Fintype.card K) +
        (Fintype.card (Dir F K) : ℝ) * markRate (Fintype.card K) *
          (1 - ratio (Fintype.card K) τ + 1 / Fintype.card 𝕂)) *
        (Fintype.card (K × 𝕂) * (Fintype.card Fˣ * (L:ℝ))) := by
  have he (s : Trial K 𝕂 A B C) (w₀ : History K 𝕂 L t₀) (w₁ : History K 𝕂 L t₁)
      (j : K × 𝕂) (c : Token F L) :
      (𝔼 X, g.loss (flags f b s) W₀ W w₀ w₁ (table P s)
        (j.1,c.1) ((g.moves L).act j c X)) =
      (𝔼 Y, g.loss (flags f b s) W₀ W w₀ w₁ (table P s) (j.1,c.1) Y) :=
    Fintype.expect_equiv ((g.moves L).act j c) _ _ (fun _ => rfl)
  simp only [expect_sum_comm, he]
  have hl := g.expect_loss_le hf hW hh.1 hh.2
  refine (sum_le_sum fun j _ => sum_le_sum fun c _ => hl (j.1,c.1)).trans_eq ?_
  simp only [sum_const, card_univ, nsmul_eq_mul, Token, Fintype.card_prod, Fintype.card_fin,
    Nat.cast_mul]
  ring

end ADCP.General.Frame
