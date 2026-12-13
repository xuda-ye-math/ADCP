import Power.Path

/-!
# Uniform lower bounds for grids

A closed neighborhood in a grid has size at most `1 + 2n`. It also has size at most
`2 + deg x` for each vertex `x` it contains, since a move changes at most one degree
summand, by at most one. The two estimates give errors tending to zero with the
side length and with the dimension, respectively.
-/

noncomputable section
namespace ADCP.Power

open Finset SimpleGraph
open scoped BigOperators Classical

/-- Assign each word to a dominating center. If `w x` bounds the size of any closed
neighborhood containing `x`, then the sum of the squared fiber sizes is at most the
sum of the weights. Cauchy–Schwarz gives a bound in terms of the mean weight. -/
private theorem density_lower_of_weight {V : Type} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) (n : ℕ) (w : Vec V n → ℝ) {a : ℝ} (ha : 0 < a)
    (hm : (𝔼 x, w x) = a)
    (hw : ∀ x y, Touch G x y → ((univ.filter (Adj G y)).card : ℝ) + 1 ≤ w x) :
    (1 + n * averageDegree G) / a ≤ normalizedDominationDensity G n := by
  obtain ⟨S, hS, hc⟩ := gamma_spec G n
  choose f hf ht using hS
  let T (y : Vec V n) := univ.filter fun x => f x = y
  have hf' : ∀ x ∈ univ, f x ∈ S := fun x _ => hf x
  have hsum : ∑ y ∈ S, ((T y).card : ℝ) = (Fintype.card V : ℝ)^n := by
    simpa [T] using sum_fiberwise_of_maps_to hf' (fun _ => (1 : ℝ))
  have hs : ∑ y ∈ S, ((T y).card : ℝ)^2 ≤ ∑ x, w x := by
    rw [← sum_fiberwise_of_maps_to hf' w]
    refine sum_le_sum fun y _ => ?_
    have hsub : T y ⊆ insert y (univ.filter (Adj G y)) := by
      intro x hx
      have h : Touch G x y := (mem_filter.mp hx).2 ▸ ht x
      rcases h with rfl | h
      · exact mem_insert_self _ _
      · exact mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _, (graph G n).adj_symm h⟩)
    have hcard := (card_le_card hsub).trans (card_insert_le _ _)
    calc
      _ = ∑ _x ∈ T y, ((T y).card : ℝ) := by rw [sum_const, nsmul_eq_mul, sq]
      _ ≤ _ := by
        refine sum_le_sum fun x hx => le_trans ?_ (hw x y ((mem_filter.mp hx).2 ▸ ht x))
        exact_mod_cast hcard
  have hbound : (Fintype.card V : ℝ)^n ≤ gamma G n * a := by
    rw [← hc, ← hm, Fintype.expect_eq_sum_div_card, card_vec, Nat.cast_pow,
      ← mul_div_assoc, le_div_iff₀ (by positivity), ← sq, ← hsum]
    exact sq_sum_le_card_mul_sum_sq.trans (mul_le_mul_of_nonneg_left hs (by positivity))
  rw [density_eq, density, div_le_div_iff₀ ha (by positivity), mul_assoc]
  exact mul_le_mul_of_nonneg_left hbound (by unfold averageDegree; positivity)

/-- The sphere bound is uniform in the dimension, including dimension zero. -/
theorem grid_lower (m : ℕ) (hm : 2 ≤ m) (n : ℕ) :
    1 - 1 / (m : ℝ) ≤ normalizedDominationDensity (pathGraph m) n := by
  have : Nontrivial (Fin m) := Fin.nontrivial_iff_two_le.mpr hm
  have hm' : 0 < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  refine le_trans ?_ (density_lower_of_weight (pathGraph m) n
    (fun _ => 1 + 2 * (n : ℝ)) (by positivity) (Fintype.expect_const _) ?_)
  · rw [path_average_degree, Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
    field_simp
    linarith
  · intro _ y _
    have h := sum_le_card_nsmul univ (fun i => (pathGraph m).degree (y i)) 2
      (fun i _ => path_degree_le_two (y i))
    rw [card_neighbors, add_comm, mul_comm]
    simp only [card_univ, Fintype.card_fin, smul_eq_mul] at h
    exact add_le_add_right (by exact_mod_cast h) _

/-- A complementary bound independent of the side length in its additive degree error. -/
theorem grid_lower_degree (m : ℕ) (hm : 2 ≤ m) (n : ℕ) :
    1 - 1 / (2 + n * averageDegree (pathGraph m)) ≤
      normalizedDominationDensity (pathGraph m) n := by
  have : Nontrivial (Fin m) := Fin.nontrivial_iff_two_le.mpr hm
  have hμ := averageDegree_pos (path_no_isolates hm)
  have ha : 0 < 2 + n * averageDegree (pathGraph m) := by positivity
  refine le_trans ?_ (density_lower_of_weight (pathGraph m) n
    (fun x => 2 + ((univ.filter (Adj (pathGraph m) x)).card : ℝ)) ha ?_ ?_)
  · field_simp
    linarith
  · rw [expect_add_distrib, Fintype.expect_const, mean_neighbors]
  · intro x y h
    rw [card_neighbors, card_neighbors]
    suffices ∑ j, (pathGraph m).degree (y j) + 1 ≤ 2 + ∑ j, (pathGraph m).degree (x j) by
      exact_mod_cast this
    rcases h with rfl | ⟨i, _, heq⟩
    · omega
    rw [← univ.sum_erase_add (fun j => (pathGraph m).degree (y j)) (mem_univ i),
      ← univ.sum_erase_add (fun j => (pathGraph m).degree (x j)) (mem_univ i)]
    have hs : (∑ j ∈ univ.erase i, (pathGraph m).degree (y j)) =
        ∑ j ∈ univ.erase i, (pathGraph m).degree (x j) :=
      sum_congr rfl fun j hj => by rw [heq j (mem_erase.mp hj).1]
    have hy := path_degree_le_two (y i)
    have hx := ((pathGraph m).degree_pos_iff_exists_adj (x i)).mpr (path_no_isolates hm _)
    omega

end ADCP.Power
