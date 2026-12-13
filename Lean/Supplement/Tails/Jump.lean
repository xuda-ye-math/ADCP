import Supplement.Tails.Basic
import Mixed.Product.Lower

/-!
# Controlling the degree of a possible center

Changing one letter increases the degree by at most the largest neighbor
degree seen from the original word. The probability of exceeding a given
threshold is bounded by the expected number of moves to such letters.
-/

noncomputable section
namespace ACPD.Mixed.Factor
open Finset
open scoped Classical BigOperators

variable {D : ℝ}

private theorem indicator_le_count (A : Factor) (hD : 0 ≤ D) (x : A.V) :
    (if D < A.neighborMax x then (1:ℝ) else 0) ≤ (A.highNeighbors D x).card := by
  split
  · rename_i h
    have ht := h.not_ge
    rw [neighborMax_le_iff hD] at ht
    push Not at ht
    obtain ⟨y,hy,hgt⟩ := ht
    have hn : (A.highNeighbors D x).Nonempty := ⟨y,mem_filter.mpr ⟨hy,hgt⟩⟩
    exact_mod_cast one_le_card.mpr hn
  exact Nat.cast_nonneg _

theorem jumpTail_le_degreeTail (L : List Factor) (hD : 0 ≤ D) :
    jumpTail L D ≤ degreeTail L D := by
  induction L with
  | nil => simp [jumpTail,wordJump,degreeTail,not_lt.mpr hD]
  | cons A L ih =>
    change (𝔼 x : A.V × (chain L).V,
      if D < max (A.neighborMax x.1) (wordJump L x.2) then (1:ℝ) else 0) ≤
        A.letterTail D + degreeTail L D
    calc
      _ ≤ 𝔼 x : A.V × (chain L).V, (((A.highNeighbors D x.1).card : ℝ) +
          if D < wordJump L x.2 then (1:ℝ) else 0) := by
        refine expect_le_expect fun x _ => ?_
        by_cases h : D < wordJump L x.2
        · rw [ite_eq_left (h.trans_le (le_max_right _ _)),ite_eq_left h]
          exact le_add_of_nonneg_left (Nat.cast_nonneg _)
        simp only [lt_max_iff,h,or_false,ite_false,add_zero]
        exact indicator_le_count A hD x.1
      _ ≤ _ := by
        rw [← univ_product_univ,expect_product]
        simp_rw [expect_add_distrib,Fintype.expect_const,expect_highNeighbors]
        exact add_le_add le_rfl (expect_le univ_nonempty fun _ _ => ih)

theorem wordJump_nonneg (L : List Factor) (x : (chain L).V) : 0 ≤ wordJump L x := by
  induction L with
  | nil => exact le_rfl
  | cons A L ih =>
    obtain ⟨x,z⟩ := x
    exact (ih z).trans (le_max_right _ _)

theorem deg_le_add_wordJump (L : List Factor) {x y : (chain L).V}
    (h : x = y ∨ (chain L).G.Adj x y) :
    (chain L).deg y ≤ (chain L).deg x + wordJump L x := by
  rcases h with rfl|h
  · exact le_add_of_nonneg_right (wordJump_nonneg L _)
  induction L with
  | nil => exact False.elim h
  | cons A L ih =>
    obtain ⟨x,z⟩ := x
    obtain ⟨y,t⟩ := y
    change (A.G □ (chain L).G).Adj (x,z) (y,t) at h
    change (A.box (chain L)).deg (y,t) ≤ (A.box (chain L)).deg (x,z) +
      max (A.neighborMax x) (wordJump L z)
    rw [deg_box,deg_box]
    rcases SimpleGraph.boxProd_adj.mp h with ⟨hx,rfl⟩|⟨hz,rfl⟩
    · have hy : A.deg y ≤ A.neighborMax x := by
        exact le_max' _ _ (mem_insert_of_mem (mem_image_of_mem A.deg
          (show y ∈ A.neighbors x from mem_filter.mpr ⟨mem_univ _,hx⟩)))
      linarith only [hy,A.deg_nonneg x,le_max_left (A.neighborMax x) (wordJump L z)]
    linarith only [ih hz,le_max_right (A.neighborMax x) (wordJump L z)]

end ACPD.Mixed.Factor
