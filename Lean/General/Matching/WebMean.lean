import General.Matching.WebPick

/-!
# The initial error as local averages

The root of a line occurs exactly once for every line parameter in the
point sum. Dividing out this multiplicity leaves |K| times the point
count as the number of colored lines in each direction.
-/

noncomputable section
namespace ADCP.General.Web
open Finset
open scoped Classical BigOperators

variable {X D K 𝕂 : Type} [Zero 𝕂] [Fintype X] [Fintype K] [Fintype 𝕂] [DecidableEq X]
variable (W : Web X D 𝕂)

theorem sum_root_shades (a : D) (f : X → Shade K 𝕂 → ℝ) :
    (∑ y ∈ univ.filter (fun x => W.root a x = x), ∑ z, f y z) =
      (↑(Fintype.card K * Fintype.card X) : ℝ) * (𝔼 y, 𝔼 z, f (W.root a y) z) := by
  apply mul_left_cancel₀ (show (Fintype.card 𝕂 : ℝ) ≠ 0 by positivity)
  rw [← nsmul_eq_mul, ← W.sum_root]
  calc
    _ = ∑ y, (Fintype.card (Shade K 𝕂) : ℝ) * (𝔼 z, f (W.root a y) z) :=
      sum_congr rfl fun _ _ => (Fintype.card_mul_expect _).symm
    _ = _ := by
      rw [← mul_sum, ← Fintype.card_mul_expect]
      simp only [Shade, Fintype.card_prod, Nat.cast_mul]
      ring

variable [Fintype D] [DecidableEq K]
variable (P : X → Prop) (Q : D → X → Shade K 𝕂 → Prop)

theorem sum_live {A : Type*} [AddCommMonoid A] (f : Vertex X D K 𝕂 → A) :
    (∑ v ∈ W.live P Q, f v) =
      (∑ y : X, if P y then f (.inl y) else 0) +
        ∑ a : D, ∑ y ∈ univ.filter (fun x => W.root a x = x),
          ∑ z : Shade K 𝕂, if Q a y z then f (.inr (a, y, z)) else 0 := by
  rw [live, sum_filter, W.sum_vertices]
  rfl

variable [Zero K] [DecidableEq D] [DecidableEq 𝕂]

theorem deg_point {y : X} (hy : P y) :
    (W.system K).deg (W.live P Q) (.inl y) = (univ.filter (W.pass Q y)).card := by
  refine (W.card_point_offers (fun e => W.pins e ⊆ W.live P Q) y).trans ?_
  congr 1
  ext z
  simp only [mem_filter, W.pins_subset_live_iff, hy, true_and]

theorem deg_line (a : D) (y : X) (z : Shade K 𝕂) :
    (W.system K).deg (W.live P Q) (.inr (a, W.root a y, z)) =
      (univ.filter fun t => P (W.step a y t) ∧ W.pass Q (W.step a y t) z).card := by
  refine (W.card_line_offers (fun e => W.pins e ⊆ W.live P Q) a y z).trans ?_
  congr 1
  ext t
  simp only [mem_filter, W.pins_subset_live_iff]

/-- The two local tests give the exact initial squared error. -/
theorem err_eq (D₀ : ℝ) :
    (W.system K).err (W.live P Q) D₀ =
      (Fintype.card X : ℝ) * (𝔼 y, W.pointCost P Q D₀ y) +
        ∑ a, (↑(Fintype.card K * Fintype.card X) : ℝ) *
          (𝔼 y, 𝔼 z, W.lineCost P Q D₀ a y z) := by
  rw [Packing.System.err, W.sum_live, Fintype.card_mul_expect]
  congr 1
  · apply sum_congr rfl
    intro y _
    by_cases hy : P y
    · simp only [pointCost, hy, ite_true, W.deg_point P Q hy]
    · simp only [pointCost, hy, ite_false]
  · apply sum_congr rfl
    intro a _
    rw [W.sum_root_shades]
    simp only [lineCost, W.deg_line]

section Average
variable {S : Type} [Fintype S]
variable (p : S → X → Prop) (l : S → D → X → Shade K 𝕂 → Prop)

theorem expect_err_eq (D₀ : ℝ) :
    (𝔼 σ : S, (W.system K).err (W.live (p σ) (l σ)) D₀) =
      (Fintype.card X : ℝ) * (𝔼 y, 𝔼 σ, W.pointCost (p σ) (l σ) D₀ y) +
        ∑ a, (↑(Fintype.card K * Fintype.card X) : ℝ) *
          (𝔼 y, 𝔼 z, 𝔼 σ, W.lineCost (p σ) (l σ) D₀ a y z) := by
  simp only [W.err_eq, expect_add_distrib, expect_sum_comm, ← mul_expect]
  congr 1
  · rw [expect_comm]
  · apply sum_congr rfl
    intro a _
    rw [expect_comm]
    congr 1
    exact expect_congr rfl fun _ _ => expect_comm _ _ _

/-- Uniform linear bounds for the local mean errors suffice for the
initial energy hypothesis of the sequential packing theorem. -/
theorem expect_err_le {C D₀ : ℝ}
    (hp : (𝔼 y, 𝔼 σ, W.pointCost (p σ) (l σ) D₀ y) ≤ C * Fintype.card 𝕂)
    (hl : ∀ a, (𝔼 y, 𝔼 z, 𝔼 σ, W.lineCost (p σ) (l σ) D₀ a y z) ≤
      C * Fintype.card 𝕂) :
    (𝔼 σ, (W.system K).err (W.live (p σ) (l σ)) D₀) ≤
      (↑(Fintype.card D + 1) : ℝ) * C * ↑(Fintype.card K * Fintype.card X) *
        ↑(Fintype.card K * Fintype.card 𝕂) := by
  have hCM : 0 ≤ C * Fintype.card 𝕂 := by
    refine le_trans ?_ hp
    exact expect_nonneg fun _ _ => expect_nonneg fun _ _ => by
      unfold pointCost
      split <;> positivity
  have hC : 0 ≤ C := nonneg_of_mul_nonneg_left hCM (by positivity)
  have hX : (Fintype.card X : ℝ) ≤ ↑(Fintype.card K * Fintype.card X) :=
    Nat.cast_le.mpr (Nat.le_mul_of_pos_left _ Fintype.card_pos)
  have hR : (Fintype.card 𝕂 : ℝ) ≤ ↑(Fintype.card K * Fintype.card 𝕂) :=
    Nat.cast_le.mpr (Nat.le_mul_of_pos_left _ Fintype.card_pos)
  rw [W.expect_err_eq]
  calc
    _ ≤ (↑(Fintype.card K * Fintype.card X) : ℝ) * (C * Fintype.card 𝕂) +
          ∑ _a : D, (↑(Fintype.card K * Fintype.card X) : ℝ) * (C * Fintype.card 𝕂) := by
      apply add_le_add
      · exact (mul_le_mul_of_nonneg_left hp (by positivity)).trans
          (mul_le_mul_of_nonneg_right hX hCM)
      · exact sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hl a) (by positivity)
    _ = (↑(Fintype.card D + 1) : ℝ) * C * ↑(Fintype.card K * Fintype.card X) *
          Fintype.card 𝕂 := by
      rw [sum_const, nsmul_eq_mul, card_univ, Nat.cast_add, Nat.cast_one]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hR (by positivity)

end Average
end ADCP.General.Web
