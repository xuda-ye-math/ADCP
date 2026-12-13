import Supplement.Bridge.Powers

/-!
# Words at distance at least three from the path power

Give each clique letter weight one half and each path letter weight
one. A word has weight 2 to the negative number of clique letters.
The weight changes by a factor of at most two across an edge.
-/

noncomputable section
namespace ACPD.Mixed.Bridge
open Factor Finset
open scoped Classical BigOperators

abbrev Tuple (m n : ℕ) := Fin n → Letter m

variable {m n : ℕ}

def score : Letter m → ℝ
  | .inl _ => 1/2
  | .inr _ => 1

def weight (x : Tuple m n) := ∏ i, score (x i)

lemma score_pos (x : Letter m) : 0 < score x := by
  cases x <;> norm_num [score]

theorem weight_pos (x : Tuple m n) : 0 < weight x :=
  prod_pos fun i _ => score_pos (x i)

theorem weight_close {x y : Tuple m n}
    (h : x = y ∨ Power.Adj (joined m) x y) : weight x ≤ 2 * weight y := by
  rcases h with rfl | ⟨i,_,he⟩
  · linarith [weight_pos x]
  have hprod : ∏ j ∈ univ.erase i, score (x j) = ∏ j ∈ univ.erase i, score (y j) :=
    prod_congr rfl fun j hj => congrArg score (he _ (mem_erase.mp hj).1)
  have hxy : score (x i) ≤ 2 * score (y i) := by
    cases x i <;> cases y i <;> norm_num [score]
  unfold weight
  rw [← mul_prod_erase _ (fun j => score (x j)) (mem_univ i),
    ← mul_prod_erase _ (fun j => score (y j)) (mem_univ i), hprod, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hxy (prod_nonneg fun _ _ => (score_pos _).le)

theorem weight_mean (m n : ℕ) :
    ∑ x : Tuple m n, weight x = (3/4:ℝ)^n * (2*(m:ℝ))^n := by
  unfold weight Tuple
  rw [← Fintype.sum_pow score n, Fintype.sum_sum_type]
  simp only [score, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← mul_pow]
  congr 1
  ring

def far (m n : ℕ) : Finset (Tuple m n) :=
  univ.filter fun x => weight x < 1/4

theorem far_fraction (m : ℕ) [NeZero m] (n : ℕ) :
    1 - 4 * (3/4:ℝ)^n ≤ ((far m n).card : ℝ) / Fintype.card (words (letterGraph m) n).V := by
  have bound : (((far m n)ᶜ.card) : ℝ) ≤ 4 * ((3/4:ℝ)^n * (2*(m:ℝ))^n) := by
    rw [← weight_mean]
    calc
      _ = ∑ _x ∈ (far m n)ᶜ, (1:ℝ) := by simp
      _ ≤ ∑ x ∈ (far m n)ᶜ, 4 * weight x := by
        apply sum_le_sum
        intro x hx
        have h : ¬ weight x < 1/4 := fun hw => (mem_compl.mp hx) (mem_filter.mpr ⟨mem_univ _,hw⟩)
        linarith
      _ ≤ ∑ x, 4 * weight x := sum_le_sum_of_subset_of_nonneg (subset_univ _)
        (fun i _ _ => mul_nonneg (by norm_num) (weight_pos i).le)
      _ = _ := (mul_sum _ _ _).symm
  have size : ((far m n).card : ℝ) + ((far m n)ᶜ.card : ℝ) = (2*(m:ℝ))^n := by
    rw [← Nat.cast_add, card_add_card_compl]
    change (Fintype.card (words (letterGraph m) n).V : ℝ) = _
    rw [words_card, letter_order, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat]
  rw [le_div_iff₀ (by positivity), words_card, letter_order, Nat.cast_pow, Nat.cast_mul,
    Nat.cast_ofNat]
  linarith

end ACPD.Mixed.Bridge
