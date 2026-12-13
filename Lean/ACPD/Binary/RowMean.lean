import ACPD.Binary.First
import ACPD.Foundation.Blocks
import ACPD.Binary.Degree.Tests

/-!
# Row deviations for the sampled palette table

The variance bound allows all cyclic labels of one block to be dependent.
Cauchy–Schwarz turns the second moment of one row into a bound on the
expected sum of absolute deviations, without a union bound over rows.
-/

noncomputable section
namespace ACPD.Palette
open Cone Finset
open scoped BigOperators

section Rows
variable {K W : Type} [Fintype K] [Fintype W]

/-- Sum of absolute deviations from the target action count in each row. -/
def rowCost (τ : ℝ) (B : Act K W → Bool) : ℝ :=
  ∑ i : K, |((Cone.available B i).card : ℝ) - τ * Fintype.card K * Fintype.card W|

theorem rowCost_nonneg (τ : ℝ) (B : Act K W → Bool) : 0 ≤ rowCost τ B :=
  sum_nonneg fun _ _ => abs_nonneg _

/-- The same error term works for every row, including rows chosen from the table. -/
theorem row_le_available (τ : ℝ) (B : Act K W → Bool) (i : K) :
    τ * Fintype.card K * Fintype.card W - rowCost τ B ≤ ((Cone.available B i).card : ℝ) := by
  have hi : |((Cone.available B i).card : ℝ) - τ * Fintype.card K * Fintype.card W| ≤
      rowCost τ B := by
    exact single_le_sum
      (f := fun j : K => |((Cone.available B j).card : ℝ) - τ * Fintype.card K * Fintype.card W|)
      (fun _ _ => abs_nonneg _) (mem_univ i)
  linarith only [(abs_le.mp hi).1]

end Rows

private lemma mean_abs_le_sqrt {I : Type} [Fintype I] [Nonempty I] (g : I → ℝ)
    {r : ℝ} (h : (𝔼 i, (g i)^2) ≤ r) : (𝔼 i, |g i|) ≤ Real.sqrt r := by
  apply Real.le_sqrt_of_sq_le
  have hs := expect_mul_sq_le_sq_mul_sq univ (fun i => |g i|) (fun _ => (1 : ℝ))
  exact le_trans (by simpa only [mul_one, one_pow, sq_abs, Fintype.expect_const] using hs) h

/-- A row has `m L` possible actions split into independent blocks of size
`q`. Their within-block dependence costs a factor of at most `q` in variance. -/
theorem expect_rowCost_le {K H A : Type} {q : ℕ} {τ : ℝ}
    [Fintype K] [DecidableEq K] [Fintype H] [DecidableEq H] [Fintype A] [Nonempty A]
    (P : A → Finset (Fin q))
    (hP : ∀ c : Fin q, (𝔼 a : A, if c ∈ P a then (1 : ℝ) else 0) = τ) :
    (𝔼 s : K × K × H → A, rowCost τ (sampled K H P s)) ≤
      (Fintype.card K : ℝ) * Real.sqrt ((Fintype.card K : ℝ) * Fintype.card (H × Fin q) * q) := by
  unfold rowCost
  rw [expect_sum_comm]
  let r := (Fintype.card K : ℝ) * Fintype.card (H × Fin q) * q
  calc
    _ ≤ ∑ _i : K, Real.sqrt r := by
      refine sum_le_sum fun i _ => mean_abs_le_sqrt _ ?_
      simp only [mul_assoc τ]
      exact expect_row_sq_le P hP i
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]

end ACPD.Palette
