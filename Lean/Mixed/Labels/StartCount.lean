import Mixed.Labels.Label
import General.Probability.Tests

/-! # Collisions under a uniform joint labeling -/

noncomputable section
namespace ACPD.Mixed
open Finset
open scoped Classical BigOperators

open General Tests

section Random
variable {X F : Type} [Fintype X] [DecidableEq X]

private theorem resample {E : Type} [Fintype E] [AddCommGroup E] {x y : X} (h : x ≠ y)
    (f : E → E → ℝ) (p : ℝ) (hf : ∀ v, (𝔼 u, f u v) = p) :
    (𝔼 φ : X → E, f (φ x) (φ y)) = p := by
  have hu (t : E) : (𝔼 φ : X → E, f (φ x + t) (φ y)) =
      𝔼 φ : X → E, f (φ x) (φ y) := by
    refine Fintype.expect_equiv (Equiv.addRight (Pi.single x t)) _ _ fun φ => ?_
    simp [Pi.single_eq_of_ne h.symm]
  have hv (φ : X → E) : (𝔼 t, f (φ x + t) (φ y)) = p :=
    (Fintype.expect_equiv (Equiv.addLeft (φ x)) _ (fun u => f u (φ y))
      (fun _ => rfl)).trans (hf _)
  rw [← Fintype.expect_const (ι := E) (𝔼 φ : X → E, f (φ x) (φ y))]
  conv_lhs => arg 2; ext t; rw [← hu t]
  rw [expect_comm]
  simp_rw [hv, Fintype.expect_const]

theorem sameColor {E : Type} [Fintype E] [AddCommGroup E] {x y : X} (h : x ≠ y) :
    (𝔼 φ : X → E, ind (φ x = φ y)) = 1 / Fintype.card E := by
  refine resample h (fun u v => ind (u = v)) _ ?_
  intro v
  rw [Fintype.expect_eq_sum_div_card]
  simp [ind]

theorem samePhase [Field F] [Fintype F] {x y : X} (h : x ≠ y) {b : ℕ} [NeZero b] :
    (𝔼 φ : X → F × Fin b, ind ((φ x).1 = (φ y).1)) = 1 / Fintype.card F := by
  refine resample h (fun u v : F × Fin b => ind (u.1 = v.1)) _ ?_
  intro v
  rw [← univ_product_univ, expect_product]
  simp only [Fintype.expect_const]
  rw [Fintype.expect_eq_sum_div_card]
  simp [ind]

end Random

namespace Label
variable {H : Factor} {F : Type} [Field F] [Fintype F] [DecidableEq F] {b : ℕ}

def fromPair (H : Factor) (φ : H.V → F × Fin b) : Label H F b :=
  ⟨fun x => (φ x).1, fun x => (φ x).2⟩

def spoil (H : Factor) (φ : H.V → F × Fin b) (x y : H.V) : ℝ :=
  ind ((φ y).1 = (φ x).1) + ∑ z ∈ (H.neighbors x).erase y, ind (φ y = φ z)

theorem seen_spoil (H : Factor) (φ : H.V → F × Fin b) (x : H.V) :
    H.deg x ≤ (((fromPair H φ).seen x).card : ℝ) +
      ∑ y ∈ H.neighbors x, spoil H φ x y := by
  let nice := fun y => (φ y).1 ≠ (φ x).1 ∧
    ∀ z ∈ (H.neighbors x).erase y, φ y ≠ φ z
  let G := (H.neighbors x).filter nice
  have hc : G.card ≤ ((fromPair H φ).seen x).card := by
    let act := fun y : H.V => if h : (φ y).1 ≠ (φ x).1 then
      (Units.mk0 ((φ y).1 - (φ x).1) (sub_ne_zero.mpr h), (φ y).2)
      else (1, (φ y).2)
    apply card_le_card_of_injOn act
    · intro y hy
      obtain ⟨hy,hd⟩ := mem_filter.mp hy
      refine (Label.mem_seen (fromPair H φ)).mpr ⟨y,(mem_filter.mp hy).2,?_,?_⟩
      · simp [fromPair, act, hd.1]
      · simp [fromPair, act, hd.1]
    · intro y hy z hz he
      obtain ⟨_,hd⟩ := mem_filter.mp hy
      obtain ⟨hz,hz'⟩ := mem_filter.mp hz
      by_contra hn
      apply hd.2 z (mem_erase.mpr ⟨Ne.symm hn,hz⟩)
      simp only [act, dite_eq_left hd.1, dite_eq_left hz'.1, Prod.mk.injEq] at he
      have hphase : (φ y).1 - (φ x).1 = (φ z).1 - (φ x).1 :=
        congrArg Units.val he.1
      exact Prod.ext (sub_left_inj.mp hphase) he.2
  have hu (y : H.V) :
      (1:ℝ) ≤ (if nice y then 1 else 0) + spoil H φ x y := by
    unfold spoil
    have hd := sum_nonneg (s := (H.neighbors x).erase y) fun z _ =>
      ind_nonneg (φ y = φ z)
    split_ifs with h
    · exact le_add_of_nonneg_right (add_nonneg (ind_nonneg _) hd)
    · rw [zero_add]
      by_cases he : (φ y).1 = (φ x).1
      · simp only [ind, he, ite_true] at hd ⊢
        exact le_add_of_nonneg_right hd
      have hn : ¬ ∀ z ∈ (H.neighbors x).erase y, φ y ≠ φ z := fun ha => h ⟨he,ha⟩
      push Not at hn
      obtain ⟨z,hz,heq⟩ := hn
      have hs := single_le_sum (f := fun z => ind (φ y = φ z)) (fun z _ => ind_nonneg _) hz
      have hi : ind (φ y = φ z) = 1 := by simp [ind, heq]
      exact hi.symm.le.trans (hs.trans (le_add_of_nonneg_left (ind_nonneg _)))
  have hs := sum_le_sum (s := H.neighbors x) fun y _ => hu y
  rw [sum_add_distrib, sum_boole, sum_const, nsmul_eq_mul, mul_one] at hs
  exact hs.trans (add_le_add (Nat.cast_le.mpr hc) le_rfl)

end Label
end ACPD.Mixed
