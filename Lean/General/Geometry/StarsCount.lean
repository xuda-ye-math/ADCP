import General.Geometry.StarsMate
import General.Probability.Tests

/-!
# Regular pairs `(z, w)` and uniform row sums (Section 5.2, Lemma 6)

A pair `(z, w) ∈ Z × 𝕂` is regular when `Σ₁ z ≠ 0` and `w ≠ f_g(z)` for every
direction `g ∈ A`. Translating a single row makes `Σ₁ z` and each `f_g(z)`
uniform in `𝕂`.
-/

noncomputable section
namespace ADCP.General.Frame
open Finset
open scoped Classical BigOperators

variable {F K 𝕂 : Type} [Field F] [AddCommGroup K] [Module F K]
    [Field 𝕂] [Algebra F 𝕂] [Fintype K]
variable (g : Frame F K 𝕂)

def regular (z : Plane K 𝕂) (w : 𝕂) : Prop :=
  sum₁ z ≠ 0 ∧ ∀ a, w ≠ g.label a z

section Exceptions
variable [Fintype F] [DecidableEq F]

theorem card_irregular_target_le {z : Plane K 𝕂} (hz : sum₁ z ≠ 0) (W : Finset 𝕂) :
    (W.filter fun w => ¬ g.regular z w).card ≤ Fintype.card (Dir F K) := by
  refine le_trans (b := (univ.image fun a => g.label a z).card)
    (card_le_card fun w hw => ?_) (card_image_le.trans_eq card_univ)
  by_contra h
  exact (mem_filter.mp hw).2 ⟨hz, fun a ha => h (mem_image.mpr ⟨a, mem_univ _, ha.symm⟩)⟩

variable [DecidableEq K]

/-- The tested direction cannot attain the exceptional label. Use its
slot in the image for the parameter at which the first sum vanishes. -/
theorem card_irregular_line_le_dirs {a : Dir F K} {z : Plane K 𝕂} {w : 𝕂}
    (hw : w ≠ g.label a z) (T : Finset 𝕂) :
    (T.filter fun t => ¬ g.regular (z + g.axis a t) w).card ≤ Fintype.card (Dir F K) := by
  let exc := fun b : Dir F K => if b = a then -sum₁ z else g.dist b a z w
  refine le_trans (b := (univ.image exc).card) (card_le_card fun t ht => ?_)
    (card_image_le.trans_eq card_univ)
  by_contra hn
  apply (mem_filter.mp ht).2
  constructor
  · rw [sx_add_axis]
    intro he
    exact hn (mem_image.mpr ⟨a, mem_univ _, by simpa [exc] using
      (eq_neg_of_add_eq_zero_right he).symm⟩)
  · intro b he
    by_cases hb : b = a
    · subst b
      exact hw (by simpa only [label_add_axis_same] using he)
    exact hn (mem_image.mpr ⟨b, mem_univ _, by simpa only [exc, ite_eq_right hb] using
      ((g.label_add_axis_eq_iff hb).mp he.symm).symm⟩)

theorem card_irregular_line_le {a : Dir F K} {z : Plane K 𝕂} {w : 𝕂}
    (hw : w ≠ g.label a z) (T : Finset 𝕂) :
    (T.filter fun t => ¬ g.regular (z + g.axis a t) w).card ≤ Fintype.card (Dir F K) + 1 :=
  (g.card_irregular_line_le_dirs hw T).trans (Nat.le_succ _)

end Exceptions

private theorem expect_by_translation {X : Type} [AddCommGroup X] [Fintype X] [Fintype 𝕂]
    (f : X → 𝕂) (v : 𝕂 → X) (hf : ∀ x t, f (x + v t) = f x + t) (u : 𝕂 → ℝ) :
    (𝔼 x, u (f x)) = 𝔼 t, u t := by
  calc
    _ = 𝔼 _t : 𝕂, 𝔼 x, u (f x) := (Fintype.expect_const _).symm
    _ = 𝔼 t : 𝕂, 𝔼 x, u (f x + t) := by
      refine expect_congr rfl fun t _ => ?_
      exact (Fintype.expect_equiv (Equiv.addRight (v t)) (fun x => u (f x + t))
        (fun x => u (f x)) fun x => congrArg u (hf x t).symm).symm
    _ = 𝔼 x, 𝔼 t : 𝕂, u (f x + t) := expect_comm _ _ _
    _ = 𝔼 _x : X, 𝔼 t : 𝕂, u t := by
      exact expect_congr rfl fun x _ => Fintype.expect_equiv (Equiv.addLeft (f x)) _ _ fun _ => rfl
    _ = _ := Fintype.expect_const _

section Row
variable [DecidableEq K]
omit [AddCommGroup K]

@[simp] theorem sx_single (i : K) (x y : 𝕂) :
    sum₁ (Pi.single i (x, y) : Plane K 𝕂) = x := by
  unfold sum₁
  rw [sum_eq_single i]
  · simp
  · intro k _ hk
    simp [Pi.single_eq_of_ne hk]
  · simp

@[simp] theorem sy_single (i : K) (x y : 𝕂) :
    sum₂ (Pi.single i (x, y) : Plane K 𝕂) = y := by
  unfold sum₂
  rw [sum_eq_single i]
  · simp
  · intro k _ hk
    simp [Pi.single_eq_of_ne hk]
  · simp

end Row

variable [Fintype 𝕂] [DecidableEq K]

theorem expect_sx (K : Type) [AddCommGroup K] [Fintype K] [DecidableEq K] (L : ℕ)
    [NeZero L] (u : 𝕂 → ℝ) :
    (𝔼 Y : State K 𝕂 L, u (sum₁ Y.2.1)) = 𝔼 t, u t := by
  apply expect_by_translation (fun Y : State K 𝕂 L => sum₁ Y.2.1)
    (fun t => (0, Pi.single 0 (t, 0), 0))
  intro Y t
  simp only [Prod.snd_add, Prod.fst_add, sx_add, sx_single]

theorem expect_sx_zero (K 𝕂 : Type) [AddCommGroup K] [Field 𝕂] [Fintype K] [Fintype 𝕂]
    [DecidableEq K] (L : ℕ) [NeZero L] :
    (𝔼 Y : State K 𝕂 L, Tests.ind (sum₁ Y.2.1 = 0)) = 1 / Fintype.card 𝕂 := by
  rw [expect_sx K L (fun t : 𝕂 => Tests.ind (t = 0)), Fintype.expect_eq_sum_div_card]
  simp [Tests.ind]

theorem expect_label (L : ℕ) [NeZero L] (a : Dir F K) (u : 𝕂 → ℝ) :
    (𝔼 Y : State K 𝕂 L, u (g.label a Y.2.1)) = 𝔼 t, u t := by
  apply expect_by_translation (fun Y : State K 𝕂 L => g.label a Y.2.1)
    (fun t => (0, Pi.single a.1 (0, t), 0))
  intro Y t
  simp only [Prod.snd_add, Prod.fst_add, label, sx_add, sy_add, sx_single, sy_single, add_zero]
  ring

theorem expect_label_mem (L : ℕ) [NeZero L] (a : Dir F K) (W : Finset 𝕂) :
    (𝔼 Y : State K 𝕂 L, Tests.ind (g.label a Y.2.1 ∈ W)) = W.card / (Fintype.card 𝕂 : ℝ) := by
  rw [g.expect_label L a (fun t => Tests.ind (t ∈ W)), Fintype.expect_eq_sum_div_card]
  have he (x : 𝕂) : Tests.ind (x ∈ W) = if x ∈ W then (1 : ℝ) else 0 := by
    by_cases h : x ∈ W <;> simp [Tests.ind, h]
  simp_rw [he]
  rw [sum_boole, filter_mem_eq_inter, univ_inter]

end ADCP.General.Frame
