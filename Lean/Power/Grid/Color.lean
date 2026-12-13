import Power.Path

/-!
# A prefix coloring for long paths

A weighted sum modulo `2 * b + 1` distinguishes all neighbors of each grid
point. The mean number of missing colors is `1 + 2 * b / m`, accounting for
the center color and the moves blocked at the ends of the path.
-/

noncomputable section
namespace ADCP.Power
open Finset SimpleGraph
open scoped Classical

variable {m b : ℕ}

private def gridColor (x : Vec (Fin m) b) : ZMod (2 * b + 1) :=
  ∑ i, ((i.val + 1 : ℕ) : ZMod (2 * b + 1)) * (x i).val

private theorem gridColor_forward {x y : Vec (Fin m) b} {i : Fin b}
    (hi : (x i).val + 1 = (y i).val) (he : ∀ j, j ≠ i → x j = y j) :
    gridColor y - gridColor x = ↑(i.val + 1) := by
  unfold gridColor
  rw [← sum_sub_distrib, sum_eq_single_of_mem i (mem_univ i)]
  · rw [← hi, Nat.cast_add (x i).val, Nat.cast_one, mul_add, mul_one, add_sub_cancel_left]
  · intro j _ hj
    rw [he j hj, sub_self]

/-- Forward moves have residues in `1, …, b`, backward moves in `b+1, …, 2b`. -/
private theorem gridColor_step {x y : Vec (Fin m) b} (h : Adj (pathGraph m) x y) :
    ∃ i : Fin b, (∀ j, j ≠ i → x j = y j) ∧
      ((x i).val + 1 = (y i).val ∧ (gridColor y - gridColor x).val = i.val + 1 ∨
       (y i).val + 1 = (x i).val ∧ (gridColor y - gridColor x).val = 2 * b - i.val) := by
  obtain ⟨i, hi, he⟩ := h
  refine ⟨i, he, ?_⟩
  rcases pathGraph_adj.mp hi with h | h
  · refine Or.inl ⟨h, ?_⟩
    rw [gridColor_forward h he, ZMod.val_natCast_of_lt (by omega)]
  · refine Or.inr ⟨h, ?_⟩
    have hneg : (-↑(i.val + 1) : ZMod (2 * b + 1)) = ↑(2 * b - i.val) := by
      rw [neg_eq_iff_add_eq_zero, ← Nat.cast_add,
        show i.val + 1 + (2 * b - i.val) = 2 * b + 1 by omega, ZMod.natCast_self]
    rw [← neg_sub (gridColor x), gridColor_forward h (fun j hj => (he j hj).symm),
      hneg, ZMod.val_natCast_of_lt (by omega)]

private theorem gridColor_inj {x y z : Vec (Fin m) b}
    (hy : Adj (pathGraph m) x y) (hz : Adj (pathGraph m) x z)
    (h : gridColor y = gridColor z) : y = z := by
  obtain ⟨i, hi, hyi⟩ := gridColor_step hy
  obtain ⟨j, hj, hzj⟩ := gridColor_step hz
  rw [h] at hyi
  have hij : i = j := by omega
  subst j
  funext k
  by_cases hk : k = i
  · subst k
    exact Fin.ext (by omega)
  exact (hi k hk).symm.trans (hj k hk)

/-- A uniform prefix bound when the number of vertices and the number
of coordinates both meet explicit thresholds depending only on `ε`. -/
theorem grid_prefix {m b : ℕ} (hm : 2 ≤ m) {ε : ℝ} (hε : 0 < ε)
    (hb : 2 ≤ ε * b) (hl : 4 ≤ ε * m) : GoodPrefix (pathGraph m) b ε := by
  let F : Vec (Fin m) b → Fin (2 * b + 1) := gridColor
  have : Nontrivial (Fin m) := Fin.nontrivial_iff_two_le.mpr hm
  have hmean : meanU (pathGraph m) F = (b : ℝ) * averageDegree (pathGraph m) := by
    rw [← mean_neighbors, meanU]
    refine expect_congr rfl fun x _ => congrArg Nat.cast (card_image_iff.mpr ?_)
    intro y hy z hz h
    exact gridColor_inj (mem_filter.mp hy).2 (mem_filter.mp hz).2 h
  have hm' : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hd : ((2 * b + 1 : ℕ) : ℝ) - b * averageDegree (pathGraph m) = 1 + 2 * b / m := by
    rw [path_average_degree, Nat.cast_sub (by omega : 1 ≤ m)]
    push_cast
    field_simp
    ring
  refine ⟨2 * b + 1, by omega, F, ?_, ?_⟩
  · linarith only [hd, show 0 ≤ 2 * (b : ℝ) / m by positivity,
      mul_nonneg hε.le (Nat.cast_nonneg b)]
  · rw [missing_eq, hmean, hd]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have h : 2 * (b : ℝ) / m ≤ ε * b / 2 := by
      apply (div_le_iff₀ hm').mpr
      linarith only [mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg b)]
    linarith only [hb, h]

end ADCP.Power
