import ADCP.Foundation.Blocks
import ADCP.P3.Masked

/-!
# Splitting a masked input into blocks

All coordinates, whether ternary letters, binary labels, or mask bits, use the
same indexing equivalence. The sample space of a long word and binary input
is equivalent to a family of independent samples, one for each block.
-/

noncomputable section
namespace ADCP.Blocks
open Finset
open scoped BigOperators

section Coordinates
variable (J : Type) [Fintype J] (b : ℕ)

@[simp] theorem split_endB (w : Word (Fintype.card J * b)) (ν : J) :
    split J b (endB w) ν = endB (split J b w ν) := rfl

@[simp] theorem split_endA (w : Word (Fintype.card J * b)) (ν : J) :
    split J b (endA w) ν = endA (split J b w ν) := rfl

/-- A flip inside the distinguished block is the corresponding local flip. -/
@[simp] theorem split_flip_same (x : Bits (Fintype.card J * b)) (ν : J) (i : Fin b) :
    split J b (flip x (coord J b (ν, i))) ν = flip (split J b x ν) i := by
  funext k
  by_cases h : k = i
  · subst k
    simp [split_apply, flip]
  · have h' : coord J b (ν, k) ≠ coord J b (ν, i) := by simp [h]
    simp [split_apply, flip, h, h']

/-- A flip in block `ν` leaves every other block unchanged. -/
@[simp] theorem split_flip_ne (x : Bits (Fintype.card J * b)) {ν μ : J} (i : Fin b)
    (h : μ ≠ ν) :
    split J b (flip x (coord J b (ν, i))) μ = split J b x μ := by
  funext k
  have h' : coord J b (μ, k) ≠ coord J b (ν, i) := by simp [h]
  simp [split_apply, flip, h']

/-- A flip acts on the family of blocks by updating a single block. -/
theorem split_flip [DecidableEq J] (x : Bits (Fintype.card J * b)) (ν : J) (i : Fin b) :
    split J b (flip x (coord J b (ν, i))) =
      Function.update (split J b x) ν (flip (split J b x ν) i) := by
  funext μ
  by_cases h : μ = ν
  · subst μ
    simp
  · simp [h]

/-- Pair each block of the ternary word with the matching binary block. -/
def splitPair :
    (Word (Fintype.card J * b) × Bits (Fintype.card J * b)) ≃ (J → Word b × Bits b) :=
  ((split J b).prodCongr (split J b)).trans
    (Equiv.arrowProdEquivProdArrow J (fun _ => Word b) (fun _ => Bits b)).symm

@[simp] theorem splitPair_apply (p : Word (Fintype.card J * b) × Bits (Fintype.card J * b))
    (ν : J) : splitPair J b p ν = (split J b p.1 ν, split J b p.2 ν) := rfl

end Coordinates

section Averages
variable (J : Type) [Fintype J] [DecidableEq J] (b : ℕ)

/-- Reindex the full input double sum by independent block samples. -/
theorem sum_split_pair {M : Type*} [AddCommMonoid M] (g : (J → Word b × Bits b) → M) :
    (∑ w : Word (Fintype.card J * b), ∑ x : Bits (Fintype.card J * b),
      g (fun ν => (split J b w ν, split J b x ν))) = ∑ y, g y := by
  have h := (splitPair J b).sum_comp g
  rw [Fintype.sum_prod_type] at h
  exact h

/-- The normalization used by `meanU` and `meanI` is the uniform expectation
on the space of pairs. -/
theorem mean_eq_expect (g : Word b → Bits b → ℝ) :
    (∑ w, ∑ x, g w x) / (3 ^ b * 2 ^ b) = 𝔼 p : Word b × Bits b, g p.1 p.2 := by
  rw [Fintype.expect_eq_sum_div_card, Fintype.sum_prod_type, Fintype.card_prod, card_word]
  simp [Bits, ZMod.card]

/-- The joint law of the blocks is uniform on the entire product. -/
theorem mean_split (g : (J → Word b × Bits b) → ℝ) :
    (∑ w : Word (Fintype.card J * b), ∑ x : Bits (Fintype.card J * b),
      g (fun ν => (split J b w ν, split J b x ν))) /
        (3 ^ (Fintype.card J * b) * 2 ^ (Fintype.card J * b)) = 𝔼 y, g y := by
  rw [mean_eq_expect]
  exact Fintype.expect_equiv (splitPair J b) _ _ (fun _ => rfl)

/-- For any statistic on one binary input and mask, restricting a uniform
long input to one block gives exactly its original mean. -/
theorem mean_block (ν : J) (f : Bits b → Bits b → ℝ) :
    (∑ w : Word (Fintype.card J * b), ∑ x : Bits (Fintype.card J * b),
      f (split J b x ν) (split J b (endB w) ν)) /
        (3 ^ (Fintype.card J * b) * 2 ^ (Fintype.card J * b)) =
    (∑ w : Word b, ∑ x : Bits b, f x (endB w)) / (3 ^ b * 2 ^ b) := by
  let g := fun p : Word b × Bits b => f p.2 (endB p.1)
  exact (mean_split J b (fun y => g (y ν))).trans
    ((expect_eval J ν g).trans (mean_eq_expect b (fun w x => f x (endB w))).symm)

/-- The mean of a sum of identical block statistics scales with the block count. -/
theorem mean_blocks (f : Bits b → Bits b → ℝ) :
    (∑ w : Word (Fintype.card J * b), ∑ x : Bits (Fintype.card J * b),
      ∑ ν : J, f (split J b x ν) (split J b (endB w) ν)) /
        (3 ^ (Fintype.card J * b) * 2 ^ (Fintype.card J * b)) =
    (Fintype.card J : ℝ) * ((∑ w : Word b, ∑ x : Bits b, f x (endB w)) / (3 ^ b * 2 ^ b)) := by
  let g := fun p : Word b × Bits b => f p.2 (endB p.1)
  refine (mean_split J b (fun y => ∑ ν, g (y ν))).trans ?_
  rw [expect_sum_comm]
  simp_rw [expect_eval J _ g]
  rw [sum_const, card_univ, nsmul_eq_mul, mean_eq_expect]

/-- The expected total number of available inner labels, counting each block
separately, is the block count times `meanU F`. -/
theorem mean_available {q : ℕ} (F : Coloring b q) :
    (∑ w : Word (Fintype.card J * b), ∑ x : Bits (Fintype.card J * b),
      ∑ ν : J, ((available F (split J b x ν) (split J b (endB w) ν)).card : ℝ)) /
        (3 ^ (Fintype.card J * b) * 2 ^ (Fintype.card J * b)) =
    (Fintype.card J : ℝ) * meanU F :=
  mean_blocks J b (fun x B => (available F x B).card)

/-- The expected number of mask bits changing their inner label is the
block count times `meanI F`. -/
theorem mean_sensitive {q : ℕ} (F : Coloring b q) :
    (∑ w : Word (Fintype.card J * b), ∑ x : Bits (Fintype.card J * b),
      ∑ ν : J, ((sensitive F (split J b x ν) (split J b (endB w) ν)).card : ℝ)) /
        (3 ^ (Fintype.card J * b) * 2 ^ (Fintype.card J * b)) =
    (Fintype.card J : ℝ) * meanI F :=
  mean_blocks J b (fun x B => (sensitive F x B).card)

end Averages
end ADCP.Blocks
