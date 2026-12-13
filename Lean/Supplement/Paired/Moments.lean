import Supplement.Paired.Graph

/-!
# First and second moments for the paired graphs

The parameter d is half the number of hubs. Express the estimates in
terms of the mass of the 2dl private leaves and the order of the graph.
-/

noncomputable section
namespace ACPD.Mixed.Paired
open Finset SimpleGraph Factor
open scoped Classical BigOperators

variable {d l p : ℕ}

def size (d l p : ℕ) : ℝ := 2*d + (2*l + 2*(d*(l:ℝ))) + (p+1)

theorem size_eq (d l p : ℕ) (c : Bool) :
    (Fintype.card (model d l p c).V : ℝ) = size d l p := by
  rw [order, size]
  push_cast
  rfl

theorem size_pos (d l p : ℕ) : 0 < size d l p := by
  unfold size; positivity

theorem split_sum (f : V d l p → ℝ) :
    (∑ x, f x) = (∑ i : Hub d, f (hub i)) +
      ((∑ i : Common l, f (shared i)) + ∑ i : Leaf d l, f (leaf i)) +
      ∑ i : Fin (p+1), f (spine i) := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]

theorem total_spine (d l p : ℕ) (c : Bool) :
    (∑ i : Fin (p+1), (model d l p c).deg (spine i)) = 2 * d + 2 * (p:ℝ) := by
  refine (PathJoin.sum_right (internal d l c) isHub p).trans ?_
  rw [sum_hubs]

theorem sum_deg (d l p : ℕ) (c : Bool) :
    (∑ x, (model d l p c).deg x) = 8 * d * l + 4 * d + 2 * (p:ℝ) := by
  change (∑ x : V d l p, (model d l p c).deg x) = _
  rw [split_sum (fun x : V d l p => (model d l p c).deg x), total_spine]
  simp_rw [hub_deg, share_deg, leaf_deg]
  simp [Hub, Common, Leaf]
  ring

theorem mean_model (d l p : ℕ) (c : Bool) :
    (model d l p c).mean =
      2 + 2 * (2*(d:ℝ)*l / size d l p) - 2 * ((2*l+1) / size d l p) := by
  rw [mean, Fintype.expect_eq_sum_div_card, sum_deg, size_eq]
  have h := size_pos d l p
  field_simp
  unfold size
  ring

theorem spine_bound (d l p : ℕ) (c : Bool) (i : Fin (p+1)) :
    (model d l p c).deg (spine i) ≤ 2 * d + 2 := by
  rw [spine_deg]
  refine add_le_add (by split; exact le_rfl; positivity) ?_
  exact_mod_cast Power.path_degree_le_two i

theorem ordinary_bound (c : Bool) {x : V d l p} (h : ∀ i : Hub d, x ≠ hub i) :
    (model d l p c).deg x ≤ 2 * d + 2 := by
  rcases x with ((i | (i | i)) | i)
  · exact (h i rfl).elim
  · rw [share_deg]; linarith only [Nat.cast_nonneg d (α := ℝ)]
  · rw [leaf_deg]; linarith only [Nat.cast_nonneg d (α := ℝ)]
  · exact spine_bound d l p c i

private theorem spine_second (d l p : ℕ) (c : Bool) :
    (∑ i : Fin (p+1), (model d l p c).deg (spine i)^2) ≤
      (p+1:ℝ)*4 + (2*d+2:ℝ)^2 := by
  calc
    _ ≤ ∑ i : Fin (p+1), ((4:ℝ) + if i = 0 then (2*d+2:ℝ)^2 else 0) := by
      refine sum_le_sum fun i _ => ?_
      by_cases hi : i = 0
      · rw [ite_eq_left hi]
        exact (pow_le_pow_left₀ ((model d l p c).deg_nonneg _)
          (spine_bound d l p c i) 2).trans (le_add_of_nonneg_left (by norm_num))
      · rw [spine_deg, ite_eq_right hi, zero_add, ite_eq_right hi, add_zero]
        have hb : ((pathGraph (p+1)).degree i : ℝ) ≤ 2 := by
          exact_mod_cast Power.path_degree_le_two i
        exact (pow_le_pow_left₀ (Nat.cast_nonneg _) hb 2).trans_eq (by norm_num)
    _ = _ := by rw [sum_add_distrib]; simp

private theorem sum_second (d l p : ℕ) (c : Bool) :
    (∑ x, (model d l p c).deg x ^ 2) ≤ 4 * size d l p +
      (2*(d:ℝ)*(2*l+1)^2 + (2*l+1)*(2*d+2)^2) := by
  change (∑ x : V d l p, (model d l p c).deg x ^ 2) ≤ _
  rw [split_sum (fun x : V d l p => (model d l p c).deg x ^ 2)]
  simp_rw [hub_deg, share_deg, leaf_deg]
  refine (add_le_add le_rfl (spine_second d l p c)).trans ?_
  simp only [sum_const, nsmul_eq_mul, card_univ, Hub, Common, Leaf,
    Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat]
  unfold size
  have hd := Nat.cast_nonneg d (α := ℝ)
  have hl := Nat.cast_nonneg l (α := ℝ)
  linarith only [hd, hl, mul_nonneg hd hl, mul_nonneg (sq_nonneg (d:ℝ)) hl]

private theorem scale_second {x y : ℝ} (hx : 1 ≤ x) (hy : x ≤ y) :
    2*x*(2*y+1)^2 + (2*y+1)*(2*x+2)^2 ≤ 33*y*(2*x*y) := by
  have hx' : 0 < x := by linarith
  have hy' := hx'.trans_le hy
  calc
    _ ≤ 2*x*(3*y)^2 + (3*y)*(4*x)^2 := by
      have h : 2*y+1 ≤ 3*y := by linarith
      have h' : 2*x+2 ≤ 4*x := by linarith
      gcongr
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_left hy (by positivity : 0 ≤ x*y)]

theorem second_model (hd : 1 ≤ d) (hl : d ≤ l) (p : ℕ) (c : Bool) :
    (model d l p c).second ≤ 4 + 33*l*(2*(d:ℝ)*l / size d l p) := by
  have hh := scale_second (x := (d:ℝ)) (y := (l:ℝ)) (by exact_mod_cast hd) (by exact_mod_cast hl)
  rw [second, Fintype.expect_eq_sum_div_card, size_eq, div_le_iff₀ (size_pos d l p),
    add_mul, mul_assoc (33 * _), div_mul_cancel₀ _ (size_pos d l p).ne']
  exact (sum_second d l p c).trans (add_le_add le_rfl hh)

end ACPD.Mixed.Paired
