import Supplement.Bridge.Binomial
import Supplement.Bridge.Powers

/-!
# Splitting the disjoint union according to clique positions

Deleting the joining edge gives a graph with two equal parts.
Successively splitting them gives a binomial average. The term for
words with no clique positions keeps the full path covering cost.
-/

noncomputable section
namespace ADCP.Mixed.Bridge
open Factor

variable (m : ℕ) [NeZero m]

def parts := (clique m).disj (path m)

theorem half_order : rightShare (clique m) (path m) = 1/2 := by
  have hm : (m:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  rw [rightShare, clique_order, ← two_mul]
  field_simp

private def block (n j k : ℕ) :=
  (copies (parts m) n).box ((copies (clique m) j).box (copies (path m) k))

private theorem split_block (n j k : ℕ) :
    (block m (n+1) j k).frac =
      ((block m n j (k+1)).frac + (block m n (j+1) k).frac)/2 := by
  let X := copies (parts m) n
  let A := copies (clique m) j
  let B := copies (path m) k
  let W := X.box (A.box B)
  have h₁ : (block m (n+1) j k).Similar (W.box (parts m)) := by
    rw [block, copies_succ]
    exact (box_assoc _ _ _).trans (box_comm _ _)
  have h₂ : (W.box (clique m)).Similar (block m n (j+1) k) := by
    rw [block, copies_succ]
    exact (box_assoc X (A.box B) (clique m)).trans
      ((Factor.Similar.refl _).box ((box_comm _ _).trans (box_assoc _ _ _).symm))
  have h₃ : (W.box (path m)).Similar (block m n j (k+1)) := by
    rw [block, copies_succ]
    exact (box_assoc X (A.box B) (path m)).trans
      ((Factor.Similar.refl _).box ((box_assoc _ _ _).trans ((Factor.Similar.refl _).box (box_comm _ _))))
  rw [h₁.frac, parts, frac_box_disj, half_order, h₂.frac, h₃.frac]
  ring

private lemma initial_block (f : ℕ → ℝ) (hz : 0 ≤ f 0)
    (h : ∀ j : ℕ, 0 < j → (copies (clique m) j).frac ≤ f j) (j k : ℕ) :
    (block m 0 j k).frac ≤ f j + (if j = 0 then (copies (path m) k).frac else 0) := by
  rw [block, copies_zero, (unit_box _).frac]
  split
  · subst j
    rw [copies_zero, (unit_box _).frac]
    exact le_add_of_nonneg_left hz
  · rename_i hj
    rw [add_zero]
    exact (frac_box_le_left _ _).trans (h j (Nat.pos_of_ne_zero hj))

private theorem block_bound (f : ℕ → ℝ) (hz : 0 ≤ f 0)
    (h : ∀ j : ℕ, 0 < j → (copies (clique m) j).frac ≤ f j) (n j k : ℕ) :
    (block m n j k).frac ≤ avg n (fun i => f (j+i)) +
      (if j = 0 then (copies (path m) (n+k)).frac / 2^n else 0) := by
  induction n generalizing j k with
  | zero =>
    simpa only [avg_zero, Nat.zero_add, Nat.add_zero, pow_zero, div_one]
      using initial_block m f hz h j k
  | succ n ih =>
    rw [split_block, avg_succ]
    have hp := ih j (k+1)
    have hc := ih (j+1) k
    rw [ite_eq_right (Nat.succ_ne_zero _), add_zero] at hc
    simp_rw [show ∀ i : ℕ, j+1+i = j+(i+1) from fun i => by omega] at hc
    rw [show n+1+k = n+(k+1) by omega, pow_succ]
    by_cases hj : j = 0
    · rw [ite_eq_left hj, ← div_div]
      rw [ite_eq_left hj] at hp
      linarith
    · rw [ite_eq_right hj]
      rw [ite_eq_right hj] at hp
      linarith

theorem positions (f : ℕ → ℝ) (hz : 0 ≤ f 0)
    (h : ∀ j : ℕ, 0 < j → (copies (clique m) j).frac ≤ f j) (n : ℕ) :
    (words (letterGraph m) n).frac ≤ avg n f + (words (path m) n).frac / 2^n := by
  have le : (words (letterGraph m) n).frac ≤ (words (parts m) n).frac :=
    frac_compare (contains_sum m) n
  apply le.trans
  rw [(words_copies _ _).frac, (words_copies _ _).frac]
  have bound := block_bound m f hz h n 0 0
  have he : (block m n 0 0).Similar (copies (parts m) n) :=
    ((Factor.Similar.refl _).box (box_unit unit)).trans (box_unit _)
  rw [he.frac] at bound
  simpa only [Nat.zero_add, Nat.add_zero, ite_true] using bound

end ADCP.Mixed.Bridge
