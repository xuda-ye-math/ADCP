import General.Geometry.StarsCount
import General.Matching.WebPacking

/-!
# Packing when one part in M may be exceptional

A point with zero first sum or a target equal to the label of the line
can have a large error. Their exact frequency allows a quadratic bound.
-/

noncomputable section
namespace ACPD.General
open Finset
open scoped Classical BigOperators

private theorem cost_cap {X : Type} [Fintype X] (S : Finset X)
    {m M : ℕ} (h : Fintype.card X ≤ m * M) (c : ℝ) :
    ((S.card : ℝ) - c * M)^2 ≤ (((m:ℝ) + |c|) * M)^2 := by
  have hs : (S.card:ℝ) ≤ m * (M:ℝ) := by exact_mod_cast (card_le_univ S).trans h
  rw [← sq_abs]
  refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
  calc
    _ ≤ |(S.card:ℝ)| + |c * M| := abs_sub _ _
    _ ≤ _ := by
      rw [abs_of_nonneg (Nat.cast_nonneg _), abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) M), add_mul]
      exact add_le_add_left hs _

private theorem discard {X S : Type} [Fintype X] [Nonempty X] [Fintype S] [Nonempty S]
    {C A : ℝ} {M : ℕ} (hM : 0 < M) (p : X → Prop)
    (hp : (𝔼 x, Tests.ind (p x)) = 1 / (M:ℝ)) (E : X → S → ℝ)
    (hC : 0 ≤ C)
    (h : ∀ x, ¬p x → (𝔼 s, E x s) ≤ C * M)
    (hcap : ∀ x s, E x s ≤ (A * M)^2) :
    (𝔼 x, 𝔼 s, E x s) ≤ (C + A^2) * M := by
  calc
    _ ≤ 𝔼 x, (C * M + Tests.ind (p x) * (A * M)^2) := by
      refine expect_le_expect fun x _ => ?_
      by_cases hx : p x
      · simp only [Tests.ind, ite_eq_left hx, one_mul]
        exact (expect_le univ_nonempty (fun s _ => hcap x s)).trans
          (le_add_of_nonneg_left (by positivity))
      · simpa only [Tests.ind, ite_eq_right hx, zero_mul, add_zero] using h x hx
    _ = _ := by
      rw [expect_add_distrib, Fintype.expect_const, ← expect_mul, hp]
      have hpos : 0 < (M:ℝ) := by positivity
      field_simp

namespace Frame

variable {F K 𝕂 S : Type} [Field F] [AddCommGroup K] [Module F K] [Field 𝕂] [Algebra F 𝕂]
    [Fintype K] [DecidableEq K] [Fintype 𝕂] [Fintype S] [Nonempty S]
    {L : ℕ} [NeZero L] (g : Frame F K 𝕂)
    (P : S → State K 𝕂 L → Prop)
    (Q : S → Dir F K → State K 𝕂 L → Shade K 𝕂 → Prop)
    {c C : ℝ}

theorem pointAverage (hC : 0 ≤ C)
    (h : ∀ Y : State K 𝕂 L, sum₁ Y.2.1 ≠ 0 →
      (𝔼 s, (g.web L).pointCost (P s) (Q s) (c * Fintype.card 𝕂) Y) ≤ C * Fintype.card 𝕂) :
    (𝔼 Y, 𝔼 s, (g.web L).pointCost (P s) (Q s) (c * Fintype.card 𝕂) Y) ≤
      (C + ((Fintype.card K:ℝ) + |c|)^2) * Fintype.card 𝕂 := by
  refine discard (X := State K 𝕂 L) (S := S) (M := Fintype.card 𝕂) Fintype.card_pos
    (fun Y => sum₁ Y.2.1 = 0) (expect_sx_zero K 𝕂 L)
    (fun Y s => (g.web L).pointCost (P s) (Q s) (c * Fintype.card 𝕂) Y) hC h ?_
  intro Y s
  unfold Web.pointCost
  split
  · exact cost_cap _ (le_of_eq (Fintype.card_prod K 𝕂)) _
  · positivity

theorem lineAverage (hC : 0 ≤ C) (a : Dir F K)
    (h : ∀ (Y : State K 𝕂 L) (z : Shade K 𝕂), z.2 ≠ g.label a Y.2.1 →
      (𝔼 s, (g.web L).lineCost (P s) (Q s) (c * Fintype.card 𝕂) a Y z) ≤ C * Fintype.card 𝕂) :
    (𝔼 Y, 𝔼 z, 𝔼 s, (g.web L).lineCost (P s) (Q s) (c * Fintype.card 𝕂) a Y z) ≤
      (C + ((Fintype.card K:ℝ) + |c|)^2) * Fintype.card 𝕂 := by
  refine expect_le univ_nonempty fun Y _ => ?_
  have he : (𝔼 z : Shade K 𝕂, Tests.ind (z.2 = g.label a Y.2.1)) = 1 / Fintype.card 𝕂 := by
    rw [← univ_product_univ, expect_product]
    have he' : (𝔼 w : 𝕂, Tests.ind (w = g.label a Y.2.1)) = 1 / Fintype.card 𝕂 := by
      rw [Fintype.expect_eq_sum_div_card]
      simp [Tests.ind]
    simp only [he', Fintype.expect_const]
  refine discard Fintype.card_pos (fun z => z.2 = g.label a Y.2.1) he _ hC (h Y) ?_
  intro z s
  unfold Web.lineCost
  split
  · exact cost_cap _ (Nat.le_mul_of_pos_left _ Fintype.card_pos) _
  · positivity

theorem state_ge (K 𝕂 : Type) [AddCommGroup K] [Field 𝕂] [Fintype K] [Fintype 𝕂]
    [DecidableEq K] (L : ℕ) [NeZero L] :
    Fintype.card 𝕂 ≤ Fintype.card (State K 𝕂 L) :=
  Fintype.card_le_of_injective (fun x => (0, fun _ => (x,0), 0)) (fun _ _ h =>
    congrArg (fun Y : State K 𝕂 L => (Y.2.1 0).1) h)

end Frame
end ACPD.General
