import ACPD.Binary.Permutations
import ACPD.P3.Masked

/-!
# Local permutation codes for the binary lift

A binary flip changes the parity of one block. The two parities use separate
permutations of the labels. Translating the output of the other permutation
shifts all increments by the same amount while preserving the current label.
-/

noncomputable section
open Finset
namespace ACPD.LocalCode

variable {b q : ℕ}

def parity (x : Bits b) : ZMod 2 := ∑ i, x i

lemma parity_flip (x : Bits b) (i : Fin b) : parity (flip x i) = parity x + 1 := by
  unfold parity flip
  rw [sum_update_of_mem (mem_univ i), ← univ.sum_erase_add x (mem_univ i),
    sdiff_singleton_eq_erase]
  abel

def label (F : Coloring b q) (π : Code q) (x B : Bits b) : Fin q :=
  π (parity x) (F x B)

lemma label_eq_of_eq (F : Coloring b q) (π : Code q) (x B B' : Bits b)
    (h : F x B = F x B') : label F π x B = label F π x B' :=
  congrArg (π (parity x)) h

lemma label_flip_eq (F : Coloring b q) (π : Code q) (x B : Bits b) (i : Fin b)
    (h : F x (flip B i) = F x B) : label F π x (flip B i) = label F π x B :=
  label_eq_of_eq F π x (flip B i) B h

def moves (F : Coloring b q) (π : Code q) (x B : Bits b) : Finset (Fin q) :=
  (available F x B).image (fun c => π (parity x + 1) c - label F π x B)

/-- Every permitted increment can be realized by an allowed binary flip, and conversely. -/
theorem mem_moves_iff (F : Coloring b q) (π : Code q) (x B : Bits b) (c : Fin q) :
    c ∈ moves F π x B ↔
      ∃ i, B i = 0 ∧ label F π (flip x i) B - label F π x B = c := by
  simp [moves, available, image_image, label, parity_flip]

theorem card_moves [NeZero q] (F : Coloring b q) (π : Code q) (x B : Bits b) :
    (moves F π x B).card = (available F x B).card := by
  apply card_image_of_injective
  intro a d h
  exact (π (parity x + 1)).injective (sub_left_inj.mp h)

abbrev BlockSeed (b q : ℕ) := Word b × Bits b × Code q

def seedMoves (F : Coloring b q) (s : BlockSeed b q) : Finset (Fin q) :=
  moves F s.2.2 s.2.1 (endB s.1)

variable [NeZero q]

lemma mem_translate_iff (F : Coloring b q) (π : Code q) (x B : Bits b) (c t : Fin q) :
    c + t ∈ moves F (translate (parity x) t π) x B ↔ c ∈ moves F π x B := by
  simp only [moves, mem_image, label, translate_here, translate_there, add_sub_right_comm,
    add_left_inj]

lemma counts_eq (F : Coloring b q) (x B : Bits b) (c d : Fin q) :
    (∑ π : Code q, if c ∈ moves F π x B then 1 else 0) =
      ∑ π : Code q, if d ∈ moves F π x B then 1 else 0 := by
  refine Fintype.sum_equiv (translate (parity x) (d - c)) _ _ (fun π => ?_)
  have h := mem_translate_iff F π x B c (d - c)
  rw [add_sub_cancel] at h
  simp only [h]

/-- Double count pairs consisting of a code and one of its permitted increments. -/
theorem sum_mem_moves (F : Coloring b q) (x B : Bits b) (c : Fin q) :
    (∑ π : Code q, if c ∈ moves F π x B then 1 else 0) * q =
      Fintype.card (Code q) * (available F x B).card := by
  calc
    _ = ∑ _d : Fin q, ∑ π : Code q, if c ∈ moves F π x B then 1 else 0 := by
      rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
    _ = ∑ d : Fin q, ∑ π : Code q, if d ∈ moves F π x B then 1 else 0 :=
      sum_congr rfl fun d _ => counts_eq F x B c d
    _ = _ := by
      rw [sum_comm]
      simp only [← card_filter, filter_mem_eq_inter, univ_inter, card_moves, sum_const,
        card_univ, smul_eq_mul]

lemma sum_mem_moves_real (F : Coloring b q) (x B : Bits b) (c : Fin q) :
    (∑ π : Code q, if c ∈ moves F π x B then (1 : ℝ) else 0) * q =
      (Fintype.card (Code q) : ℝ) * (available F x B).card := by
  have h := congrArg (Nat.cast : ℕ → ℝ) (sum_mem_moves F x B c)
  push_cast at h
  exact h

theorem sum_mem_seedMoves (F : Coloring b q) (c : Fin q) :
    (∑ s : BlockSeed b q, if c ∈ seedMoves F s then (1 : ℝ) else 0) * q =
      (Fintype.card (BlockSeed b q) : ℝ) * meanU F := by
  simp only [BlockSeed, Fintype.sum_prod_type]
  change (∑ w : Word b, ∑ x : Bits b, ∑ π : Code q,
    if c ∈ moves F π x (endB w) then (1 : ℝ) else 0) * q = _
  trans ∑ w : Word b, ∑ x : Bits b,
    (Fintype.card (Code q) : ℝ) * (available F x (endB w)).card
  · rw [sum_mul]
    refine sum_congr rfl fun w _ => ?_
    rw [sum_mul]
    exact sum_congr rfl fun x _ => sum_mem_moves_real F x (endB w) c
  simp_rw [← mul_sum]
  have hc : Fintype.card (Bits b) = 2 ^ b := by simp [Bits, ZMod.card]
  rw [Fintype.card_prod, Fintype.card_prod, card_word, hc, meanU]
  push_cast
  field_simp

/-- A uniform block seed permits each fixed increment with probability `meanU F / q`. -/
theorem mean_mem_seedMoves (F : Coloring b q) (c : Fin q) :
    (∑ s : BlockSeed b q, if c ∈ seedMoves F s then (1 : ℝ) else 0) /
      Fintype.card (BlockSeed b q) = meanU F / q := by
  have hcard : 0 < Fintype.card (BlockSeed b q) := Fintype.card_pos
  have hq : 0 < q := NeZero.pos q
  rw [div_eq_div_iff (by positivity) (by positivity), sum_mem_seedMoves, mul_comm]

end ACPD.LocalCode
