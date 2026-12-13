import General.Actions.Batch
import General.Policy.Captured

/-!
# A deterministic policy with controlled total loss

We select the random seed after adding the query penalty. This avoids any
independence assumption between the number of queries and the number of
successful records.
-/

noncomputable section
namespace ACPD.General.Frame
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

private theorem subtract_cost {v u b J r x y : ℝ} (h : v ≤ u + b * (J * r))
    (hr : 0 ≤ r) (he : b * J + x ≤ y * J) :
    v - u + r * x ≤ y * (J * r) := by
  linarith only [h, mul_le_mul_of_nonneg_right he hr]

include hf hP hsub henc hW hh htime in
theorem freeze {D : ℝ}
    (hcost : debit (Fintype.card K) (Fintype.card Fˣ) (Fintype.card (Dir F K)) (Fintype.card 𝕂) τ ξ *
        (Fintype.card (K × 𝕂) : ℝ) + Real.exp (((Fintype.card (Dir F K) : ℝ) + 1) * s₁) ≤
      D * Fintype.card (K × 𝕂)) :
    ∃ π : Policy F (K × 𝕂) (State K 𝕂 L) L r,
      τ * (Fintype.card (K × 𝕂) * (Fintype.card Fˣ * (L:ℝ))) - envMean (g.moves L) π P +
        (Fintype.card Fˣ * (L:ℝ)) * queryCost π ≤
        D * (Fintype.card (K × 𝕂) * (Fintype.card Fˣ * (L:ℝ))) := by
  let m := g.moves L
  let scale := Fintype.card Fˣ * (L:ℝ)
  let V := Fintype.card (K × 𝕂) * scale
  let make (a₀ : Place K 𝕂 → A) (a₁ : Place K 𝕂 → B) (w₀ : History K 𝕂 L t₀)
      (w₁ : History K 𝕂 L t₁) := g.policy
    ⟨fun i => f (a₀ i), fun i => b (a₁ i)⟩ W₀ W w₀ w₁ encode
  let val (π : Policy F (K × 𝕂) (State K 𝕂 L) L r) (y : K × 𝕂 → C) :=
    (𝔼 X, ((outcomes m π X (fun j => P j (y j))).card : ℝ))
  let cost := fun π y => τ * V - val π y + scale * queryCost π
  have hq : (𝔼 s : Trial K 𝕂 A B C, 𝔼 w₀ : History K 𝕂 L t₀, 𝔼 w₁ : History K 𝕂 L t₁,
      queryCost (make s.1 s.2.1 w₀ w₁)) ≤
      Real.exp (((Fintype.card (Dir F K) : ℝ) + 1) * s₁) := by
    exact expect_le univ_nonempty fun s _ => expect_le univ_nonempty fun w₀ _ =>
      g.expect_queryCost_le (flags f b s) W₀ W w₀ encode htime
  have ha := g.captured hf hP hW hh hsub encode henc
  have hscale : 0 ≤ scale := by unfold scale; positivity
  have hm : (𝔼 s : Trial K 𝕂 A B C, 𝔼 w₀, 𝔼 w₁, cost (make s.1 s.2.1 w₀ w₁) s.2.2) ≤ D * V := by
    simp only [cost, expect_add_distrib, expect_sub_distrib, Fintype.expect_const, ← mul_expect]
    exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left hq hscale)).trans
      (subtract_cost ha hscale hcost)
  obtain ⟨π,hπ⟩ := fix_seed make cost hm
  refine ⟨π, ?_⟩
  simp only [cost, expect_add_distrib, expect_sub_distrib, Fintype.expect_const] at hπ
  exact hπ

end ACPD.General.Frame
