import Mixed.Product.Lower

/-!
# Weights adapted to a partial demand

A center can spend its unit of weight only on the requested targets in
its closed neighborhood. The reciprocal denominator may therefore use
the size of that intersection, even when the full degree is very large.
-/

noncomputable section
namespace ADCP.Mixed.Factor
open Finset
open scoped Classical BigOperators

variable {A : Factor} {T U : Finset A.V} {x y : A.V}

/-- The part of the demand covered by one center. -/
def coveredTargets (A : Factor) (T : Finset A.V) (y : A.V) : Finset A.V :=
  T.filter fun x => x = y ∨ A.G.Adj x y

theorem mem_coveredTargets :
    x ∈ A.coveredTargets T y ↔ x ∈ T ∧ (x = y ∨ A.G.Adj x y) :=
  mem_filter

theorem coveredTargets_mono (h : T ⊆ U) (y : A.V) :
    A.coveredTargets T y ⊆ A.coveredTargets U y :=
  filter_subset_filter _ h

theorem card_coveredTargets_le (A : Factor) (T : Finset A.V) (y : A.V) :
    ((A.coveredTargets T y).card : ℝ) ≤ 1 + A.deg y := by
  have h : A.coveredTargets T y ⊆ insert y (A.neighbors y) := by
    intro x hx
    rcases (mem_coveredTargets.mp hx).2 with rfl | hxy
    · exact mem_insert_self _ _
    · exact mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _, hxy.symm⟩)
  have hy : y ∉ A.neighbors y := by simp [neighbors]
  simpa only [card_insert_of_notMem hy, Nat.cast_add, Nat.cast_one, deg, add_comm] using
    (Nat.cast_le (α := ℝ)).mpr (card_le_card h)

private theorem weight_coveredTargets_le {d : A.V → ℝ}
    (h : ∀ x ∈ T, ∀ y, x = y ∨ A.G.Adj x y → ((A.coveredTargets T y).card : ℝ) ≤ d x)
    (y : A.V) : (∑ x ∈ A.coveredTargets T y, 1 / d x) ≤ 1 := by
  by_cases hn : (A.coveredTargets T y).Nonempty
  · have hp : 0 < ((A.coveredTargets T y).card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr hn)
    calc
      _ ≤ ∑ _x ∈ A.coveredTargets T y, 1 / ((A.coveredTargets T y).card : ℝ) := by
        refine sum_le_sum fun x hx => one_div_le_one_div_of_le hp ?_
        obtain ⟨hx, hxy⟩ := mem_coveredTargets.mp hx
        exact h x hx y hxy
      _ = 1 := by rw [sum_const, nsmul_eq_mul, mul_one_div, div_self hp.ne']
  · simp [not_nonempty_iff_eq_empty.mp hn]

/-- The denominator for a requested target need only dominate the number
of requested targets seen by each center that covers it. -/
theorem lower_weighted_targets (A : Factor) (T : Finset A.V) (d : A.V → ℝ)
    (h : ∀ x ∈ T, ∀ y, x = y ∨ A.G.Adj x y → ((A.coveredTargets T y).card : ℝ) ≤ d x) :
    (∑ x ∈ T, 1 / d x) ≤ A.coverNumber T := by
  obtain ⟨S, hS, hs⟩ := A.coverNumber_spec T
  calc
    _ ≤ ∑ x ∈ T, ∑ y ∈ S, if x = y ∨ A.G.Adj x y then 1 / d x else 0 := by
      refine sum_le_sum fun x hx => ?_
      obtain ⟨y, hy, hxy⟩ := hS x hx
      have hd := (Nat.cast_nonneg _).trans (h x hx y hxy)
      have hn (z : A.V) (_ : z ∈ S) : 0 ≤ if x = z ∨ A.G.Adj x z then 1 / d x else 0 :=
        ite_nonneg (one_div_nonneg.mpr hd) le_rfl
      simpa only [ite_eq_left hxy] using single_le_sum hn hy
    _ = ∑ y ∈ S, ∑ x ∈ A.coveredTargets T y, 1 / d x := by
      rw [sum_comm]
      simp only [coveredTargets, sum_filter]
    _ ≤ ∑ _y ∈ S, (1 : ℝ) := sum_le_sum fun y _ => weight_coveredTargets_le h y
    _ = _ := by simp [hs]

theorem expect_weighted_targets_le (A : Factor) (T : Finset A.V) (d : A.V → ℝ)
    (h : ∀ x ∈ T, ∀ y, x = y ∨ A.G.Adj x y → ((A.coveredTargets T y).card : ℝ) ≤ d x) :
    (𝔼 x, if x ∈ T then 1 / d x else 0) ≤ A.frac := by
  rw [Fintype.expect_eq_sum_div_card, ← sum_filter, filter_mem_eq_inter, univ_inter]
  refine le_trans ?_ ((coverFraction_mono (A := A) (subset_univ T)).trans_eq
    (coverFraction_univ A))
  exact div_le_div_of_nonneg_right (A.lower_weighted_targets T d h) (by positivity)

end ADCP.Mixed.Factor
