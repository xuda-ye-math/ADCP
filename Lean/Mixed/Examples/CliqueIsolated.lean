import Mixed.Product.Lower

/-!
# Isolated vertices in a product

An isolated vertex must itself be a center, and it cannot cover any other
vertex. We count these centers exactly before applying a lower bound to
the remaining targets.
-/

noncomputable section
namespace ACPD.Mixed.Factor
open Finset
open scoped Classical BigOperators

def isolated (A : Factor) : Finset A.V := univ.filter fun x => A.deg x = 0

def isolatedFraction (A : Factor) : ℝ := A.isolated.card / (Fintype.card A.V : ℝ)

theorem mem_isolated {A : Factor} {x : A.V} : x ∈ A.isolated ↔ A.deg x = 0 := by
  simp [isolated]

theorem not_adj_of_isolated {A : Factor} {x y : A.V} (hx : x ∈ A.isolated) : ¬ A.G.Adj x y := by
  intro h
  have hm : y ∈ A.neighbors x := mem_filter.mpr ⟨mem_univ _, h⟩
  have hp : 0 < A.deg x := Nat.cast_pos.mpr (card_pos.mpr ⟨y,hm⟩)
  exact hp.ne' (mem_isolated.mp hx)

theorem isolated_box (A B : Factor) :
    (A.box B).isolated = A.isolated ×ˢ B.isolated := by
  ext ⟨x,y⟩
  refine (mem_isolated (A := A.box B) (x := (x,y))).trans ?_
  rw [deg_box]
  exact (add_eq_zero_iff_of_nonneg (A.deg_nonneg x) (B.deg_nonneg y)).trans
    ((and_congr mem_isolated.symm mem_isolated.symm).trans (mem_product (p := (x,y))).symm)

theorem isolatedFraction_box (A B : Factor) :
    (A.box B).isolatedFraction = A.isolatedFraction * B.isolatedFraction := by
  unfold isolatedFraction
  have hc : (A.box B).isolated.card = A.isolated.card * B.isolated.card :=
    (congrArg Finset.card (isolated_box A B)).trans (card_product _ _)
  rw [hc, card_box, Nat.cast_mul, Nat.cast_mul, mul_div_mul_comm]

theorem isolatedFraction_replicate (A : Factor) (n : ℕ) :
    (chain (List.replicate n A)).isolatedFraction = A.isolatedFraction ^ n := by
  induction n with
  | zero =>
    have h : unit.isolated = univ := by ext x; simp [mem_isolated, deg_unit]
    rw [List.replicate_zero, chain, isolatedFraction, h, card_univ, div_self (by positivity),
      pow_zero]
  | succ n ih => rw [List.replicate_succ, chain, isolatedFraction_box, ih, pow_succ']

theorem isolated_add_cover_le (A : Factor) :
    A.isolatedFraction + A.coverFraction A.isolatedᶜ ≤ A.frac := by
  obtain ⟨S,hS,hcard⟩ := dominationNumber_spec A.G
  rw [isDominatingSet_iff] at hS
  have hi : A.isolated ⊆ S := by
    intro x hx
    obtain ⟨y,hy,hxy⟩ := hS x
    rwa [hxy.resolve_right (not_adj_of_isolated hx)]
  have hT : A.Covers A.isolatedᶜ (S \ A.isolated) := by
    intro x hx
    obtain ⟨y,hy,hxy⟩ := hS x
    refine ⟨y,mem_sdiff.mpr ⟨hy,?_⟩,hxy⟩
    intro h
    rcases hxy with rfl | hxy
    · exact mem_compl.mp hx h
    · exact not_adj_of_isolated h hxy.symm
  refine (add_le_add le_rfl (coverFraction_le hT)).trans_eq ?_
  rw [add_comm, isolatedFraction, ← add_div, ← Nat.cast_add, card_sdiff_add_card_eq_card hi,
    hcard, frac]

/-- Isolated centers give an extra term in the lower bound. The degree
variation hypothesis is needed only on edges, so it may be zero even
for a graph with varying degrees across different components. -/
theorem lower_with_isolated (A : Factor) {R : ℝ} (hR : 0 ≤ R)
    (h : ∀ x y, A.G.Adj x y → A.deg y ≤ A.deg x + R) :
    A.isolatedFraction + (1 - A.isolatedFraction)^2 / (1 + A.mean + R) ≤ A.frac := by
  have hn := A.mean_nonneg
  have hc : 1 - A.isolatedFraction = (A.isolatedᶜ.card : ℝ) / Fintype.card A.V := by
    rw [isolatedFraction, one_sub_div (by positivity), card_compl,
      Nat.cast_sub (card_le_univ _)]
  refine le_trans (add_le_add le_rfl ?_) A.isolated_add_cover_le
  rw [hc, div_le_iff₀' (by positivity)]
  apply lower_partial A _ hR
  rintro x _ y (rfl | hxy)
  · exact le_add_of_nonneg_right hR
  · exact h x y hxy

end ACPD.Mixed.Factor
