import General.Counting.LossDuplicates

/-!
# Average losses of incoming actions

The histories of the first and second matching disappear separately from
the proposal terms. A fixed direction sees a mark with the specified
marginal at every state, and its long label is uniform over all states.
-/

noncomputable section
namespace ACPD.General.Frame
open Finset Tests
open scoped Classical BigOperators

variable {F K 𝕂 A B C : Type} {L : ℕ} [Field F] [AddCommGroup K] [Module F K]
    [Field 𝕂] [Algebra F 𝕂] [Fintype K] [DecidableEq K] [Fintype 𝕂] [DecidableEq 𝕂]
    [Fintype A] [Nonempty A] [Fintype B] [Nonempty B] [Fintype C] [Nonempty C]
    (g : Frame F K 𝕂) {f : A → Prop} {b : B → Prop}
    (hf : (𝔼 s, ind (f s)) = markRate (Fintype.card K))
variable [Fintype F] [DecidableEq F] [NeZero L]

include hf

theorem expect_same_row (a : Dir F K) :
    (𝔼 s : Trial K 𝕂 A B C, 𝔼 Y : State K 𝕂 L,
      ∑ c : Dir F K, ind (c.1 = a.1 ∧ g.singleMark (flags f b s) Y c)) =
        (Fintype.card Fˣ : ℝ) * markRate (Fintype.card K) := by
  have hrow (c : Dir F K) :
      ind (c.1 = a.1) = if a.1 = c.1 then (1 : ℝ) else 0 := by
    by_cases h : a.1 = c.1
    · simp [ind, h]
    · simp [ind, h, Ne.symm h]
  rw [expect_comm]
  simp only [expect_sum_comm, ind_and, ← mul_expect, g.expect_singleMark hf,
    Fintype.expect_const, hrow]
  rw [← sum_mul, sum_boole, sameRow_card]

theorem expect_outside_palette (W : Finset 𝕂) :
    (𝔼 s : Trial K 𝕂 A B C, 𝔼 Y : State K 𝕂 L,
      ∑ c, ind (g.singleMark (flags f b s) Y c ∧ g.label c Y.2.1 ∉ W)) =
        (Fintype.card (Dir F K) : ℝ) * markRate (Fintype.card K) *
          (1 - W.card / (Fintype.card 𝕂 : ℝ)) := by
  have hout (c : Dir F K) :
      (𝔼 Y : State K 𝕂 L, ind (g.label c Y.2.1 ∉ W)) =
        1 - W.card / (Fintype.card 𝕂 : ℝ) :=
    (mean_not fun Y : State K 𝕂 L => g.label c Y.2.1 ∈ W).trans
      (congrArg (1 - ·) (g.expect_label_mem L c W))
  rw [expect_comm]
  simp only [expect_sum_comm, ind_and, ← expect_mul, g.expect_singleMark hf, ← mul_expect, hout]
  rw [sum_const, nsmul_eq_mul, card_univ, mul_assoc]

variable {t₀ t₁ : ℕ}

theorem expect_loss_eq (W₀ W : Finset 𝕂) (P : K × 𝕂 → C → Finset (Token F L)) (a : Dir F K) :
    (𝔼 s : Trial K 𝕂 A B C, 𝔼 w₀ : History K 𝕂 L t₀, 𝔼 w₁ : History K 𝕂 L t₁,
      𝔼 Y, g.loss (flags f b s) W₀ W w₀ w₁ (table P s) a Y) =
    (𝔼 s : Trial K 𝕂 A B C, 𝔼 w₀ : History K 𝕂 L t₀, 𝔼 Y,
      ind (g.primary (flags f b s) Y ∧ g.firstPick (flags f b s) W₀ w₀ Y = none)) +
    (𝔼 s : Trial K 𝕂 A B C, 𝔼 w₁ : History K 𝕂 L t₁, 𝔼 Y,
      ind (backup (flags f b s) Y ∧ g.nextPick (flags f b s) W w₁ (table P s) Y = none)) +
    (Fintype.card Fˣ : ℝ) * markRate (Fintype.card K) +
    (Fintype.card (Dir F K) : ℝ) * markRate (Fintype.card K) *
      (1 - W.card / (Fintype.card 𝕂 : ℝ)) := by
  simp only [loss, expect_add_distrib, Fintype.expect_const]
  rw [g.expect_same_row hf, g.expect_outside_palette hf]

/-- The two unmatched probabilities and the rounded size of the palette
control the expected loss uniformly over incoming directions. -/
theorem expect_loss_le {W₀ W : Finset 𝕂} {P : K × 𝕂 → C → Finset (Token F L)} {τ ξ : ℝ}
    (hW : W.card = ⌊ratio (Fintype.card K) τ * Fintype.card 𝕂⌋₊)
    (h₀ : (𝔼 s : Trial K 𝕂 A B C, 𝔼 w₀ : History K 𝕂 L t₀, 𝔼 Y,
      ind (g.primary (flags f b s) Y ∧ g.firstPick (flags f b s) W₀ w₀ Y = none)) ≤ ξ)
    (h₁ : (𝔼 s : Trial K 𝕂 A B C, 𝔼 w₁ : History K 𝕂 L t₁, 𝔼 Y,
      ind (backup (flags f b s) Y ∧ g.nextPick (flags f b s) W w₁ (table P s) Y = none)) ≤ ξ)
    (a : Dir F K) :
    (𝔼 s : Trial K 𝕂 A B C, 𝔼 w₀ : History K 𝕂 L t₀, 𝔼 w₁ : History K 𝕂 L t₁,
      𝔼 Y, g.loss (flags f b s) W₀ W w₀ w₁ (table P s) a Y) ≤
    ξ + ξ + (Fintype.card Fˣ : ℝ) * markRate (Fintype.card K) +
      (Fintype.card (Dir F K) : ℝ) * markRate (Fintype.card K) *
        (1 - ratio (Fintype.card K) τ + 1 / Fintype.card 𝕂) := by
  have hr : 1 - W.card / (Fintype.card 𝕂 : ℝ) ≤
      1 - ratio (Fintype.card K) τ + 1 / Fintype.card 𝕂 := by
    rw [hW]
    have h := Nat.lt_floor_add_one (ratio (Fintype.card K) τ * Fintype.card 𝕂)
    field_simp
    linarith only [h]
  rw [g.expect_loss_eq hf W₀ W P a]
  exact add_le_add (add_le_add (add_le_add h₀ h₁) le_rfl)
    (mul_le_mul_of_nonneg_left hr (by unfold markRate; positivity))

end ACPD.General.Frame
