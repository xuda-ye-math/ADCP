import ADCP.Binary.PaletteGain
import ADCP.Binary.RowMean
import ADCP.Binary.Estimates
import ADCP.Binary.Frozen

/-!
# Averaging the fixed-table lower bound

For each table and history, the number of matched edges is the number of
removed vertices divided by the edge size. A common row deviation controls
every matched line, even though the matching depends on the table. Only
linear averages remain after the deterministic estimate.
-/

noncomputable section
namespace ADCP.Palette
open Cone Finset ADCP.Geometry
open scoped Classical BigOperators

theorem card_matching_le {K W : Type} [Field K] [Fintype K] [DecidableEq K]
    [AddCommGroup W] [Fintype W] {t : ℕ} (S : Finset W) (B : Act K W → Bool)
    (w : Fin t → E K W) :
    (matching S B w).card ≤ Fintype.card (Point K W) := by
  have hm : 0 < Fintype.card K - 1 := Nat.sub_pos_of_lt Fintype.one_lt_card
  apply le_of_mul_le_mul_left _ hm
  calc
    _ ≤ (initial S B).card := by
      rw [← card_survivors_add_card_matching S B w]
      exact Nat.le_add_left _ _
    _ ≤ (vertices : Finset (V K W)).card := card_filter_le _ _
    _ ≤ _ := by rw [mul_comm]; exact card_vertices_le

/-- Average the deterministic estimate without any assumption of independence
between the matching and the table. -/
private lemma average_bound {D R : Type} [Fintype D] [Nonempty D] [Fintype R] [Nonempty R]
    (a b c d n : ℝ) (F I Z : D → ℝ) (U Y : R → D → ℝ)
    (h : ∀ w s, F s + a * I s - a * U w s - b - c * Z s - d ≤ n * Y w s) :
    (𝔼 s, F s) + a * (𝔼 s, I s) - a * (𝔼 w, 𝔼 s, U w s) - b - c * (𝔼 s, Z s) - d ≤
      n * (𝔼 w, 𝔼 s, Y w s) := by
  have hh := expect_le_expect (s := univ) fun w _ =>
    expect_le_expect (s := univ) fun s _ => h w s
  simpa only [expect_sub_distrib, expect_add_distrib, ← mul_expect, Fintype.expect_const] using hh

variable {K H : Type} {q : ℕ} [Field K] [Fintype K] [CharP K 2] [DecidableEq K]
  [AddCommGroup H] [Fintype H] [DecidableEq H] [NeZero q]

theorem table_bound {t : ℕ} (hH : ∀ h : H, h + h = 0)
    (S : Finset (H × Fin q)) (hS : S.Nonempty) (hm : 4 ≤ Fintype.card K)
    {τ : ℝ} (hτ : 0 < τ) (w : Fin t → E K (H × Fin q)) (T : Table (K × K × H) q) :
    let B := blocked T
    let m : ℝ := Fintype.card K
    let L : ℝ := Fintype.card (H × Fin q)
    let N : ℝ := Fintype.card (Point K (H × Fin q))
    ((firstSet S B).card : ℝ) + τ*m*L*(initial S B).card - τ*m*L*(survivors S B w).card -
      τ*m*L*N - m*N*rowCost τ B - m*N*L ≤
      N * (𝔼 x, ((frozen (ConeModel.movement K H hH q) (rule S hS w) x T).card : ℝ)) := by
  let _ : Nonempty (Point K (H × Fin q)) := ⟨⟨fun _ => false, 0, 0⟩⟩
  have hN : 0 < (Fintype.card (Point K (H × Fin q)) : ℝ) := by positivity
  have hg := frozen_lower_bound hH S hS w T _ (row_le_available τ (blocked T))
  rw [Nat.cast_sub (show 2 ≤ Fintype.card K by omega), Nat.cast_ofNat] at hg
  have hc := congrArg (Nat.cast : ℕ → ℝ) (card_survivors_add_card_matching S (blocked T) w)
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub (show 1 ≤ Fintype.card K by omega),
    Nat.cast_one] at hc
  dsimp only
  rw [Fintype.expect_eq_sum_div_card, mul_div_cancel₀ _ hN.ne']
  exact Estimates.per_table (by exact_mod_cast hm) (by positivity) hN hτ.le
    (rowCost_nonneg τ (blocked T)) (Nat.cast_le.mpr (card_matching_le S (blocked T) w)) hc hg

/-- Mean frozen yield, with separate terms for primary pairs, removed
vertices, and row deviations. The history is sampled independently of
the block inputs, and the same history defines the rule on every table. -/
theorem aggregate {A : Type} [Fintype A] [Nonempty A] (P : A → Finset (Fin q))
    (S : Finset (H × Fin q)) (hS : S.Nonempty) (hH : ∀ h : H, h + h = 0)
    (hm : 4 ≤ Fintype.card K) {τ : ℝ} (hτ : 0 < τ) (t : ℕ) :
    let m : ℝ := Fintype.card K
    let L : ℝ := Fintype.card (H × Fin q)
    let N : ℝ := Fintype.card (Point K (H × Fin q))
    let F := 𝔼 s : K × K × H → A, ((firstSet S (sampled K H P s)).card : ℝ)
    let I := 𝔼 s : K × K × H → A, ((initial S (sampled K H P s)).card : ℝ)
    let U := 𝔼 w : Fin t → E K (H × Fin q), 𝔼 s : K × K × H → A,
      ((survivors S (sampled K H P s) w).card : ℝ)
    let Z := 𝔼 s : K × K × H → A, rowCost τ (sampled K H P s)
    let Y := 𝔼 w : Fin t → E K (H × Fin q),
      meanFrozen (ConeModel.movement K H hH q) (rule S hS w) P
    F + τ*m*L*I - τ*m*L*U - τ*m*L*N - m*N*Z - m*N*L ≤ N*Y := by
  let _ : Nonempty (E K (H × Fin q)) := ⟨(⟨fun _ => false, 0, 0⟩, 0)⟩
  dsimp only [meanFrozen]
  apply average_bound
  intro w s
  exact table_bound hH S hS hm hτ w (fun j => P (s j))

end ADCP.Palette
