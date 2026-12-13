import Supplement.Sum.Basic
import Mixed.Product.Powers
import Power.Foundation.Paths

/-!
# A clique and a path joined by one edge

Both parts have order m. Only their vertices of index zero are adjacent
across the two parts.
-/

noncomputable section
namespace ADCP.Mixed.Bridge
open Factor Finset SimpleGraph
open scoped BigOperators Classical

abbrev Letter (m : ℕ) := Fin m ⊕ Fin m

private def step {m : ℕ} : Letter m → Letter m → Prop
  | .inl i, .inl j => i ≠ j
  | .inr i, .inr j => (pathGraph m).Adj i j
  | .inl i, .inr j => i.val = 0 ∧ j.val = 0
  | .inr i, .inl j => i.val = 0 ∧ j.val = 0

def joined (m : ℕ) : SimpleGraph (Letter m) where
  Adj := step
  symm.symm := by
    rintro (x|x) (y|y) h
    · exact Ne.symm h
    · exact And.symm h
    · exact And.symm h
    · exact SimpleGraph.Adj.symm h
  loopless.irrefl := by
    rintro (x | x) h
    · exact h rfl
    · exact (pathGraph m).loopless.irrefl x h

variable (m : ℕ) [NeZero m]

abbrev clique : Factor := ⟨Fin m, ⊤⟩
abbrev path : Factor := ⟨Fin m, pathGraph m⟩
abbrev letterGraph : Factor := ⟨Letter m, joined m⟩

theorem letter_order : Fintype.card (letterGraph m).V = 2*m := by
  change Fintype.card (Fin m ⊕ Fin m) = _
  rw [Fintype.card_sum, Fintype.card_fin, two_mul]

theorem clique_order : Fintype.card (clique m).V = m := Fintype.card_fin m

theorem path_order : Fintype.card (path m).V = m := Fintype.card_fin m

omit [NeZero m] in
theorem contains_sum : ((⊤ : SimpleGraph (Fin m)) ⊕g pathGraph m) ≤ joined m := by
  rintro (x | x) (y | y) h
  · exact fun he => h.ne (congrArg Sum.inl he)
  · simp at h
  · simp at h
  · simpa [joined, step] using h

theorem connected : (joined m).Connected := by
  let hom : pathGraph m →g joined m := ⟨Sum.inr, fun h => h⟩
  have h (x) : (joined m).Reachable x (.inl 0) := by
    cases x with
    | inl i =>
      by_cases hi : i = 0
      · subst i
        exact .rfl
      · exact SimpleGraph.Adj.reachable (show (joined m).Adj (.inl i) (.inl 0) from hi)
    | inr i =>
      apply ((pathGraph_preconnected m i 0).map hom).trans
      exact SimpleGraph.Adj.reachable (show (joined m).Adj (.inr 0) (.inl 0) from ⟨rfl,rfl⟩)
  exact ⟨fun x y => (h x).trans (h y).symm⟩

def endpoint (i : Fin m) : Finset (Fin m) := if i = 0 then {0} else ∅

theorem mem_endpoint (i j : Fin m) :
    j ∈ endpoint m i ↔ i.val = 0 ∧ j.val = 0 := by
  by_cases hi : i = 0 <;> simp [endpoint, hi]

theorem endpoint_size (i : Fin m) :
    ((endpoint m i).card : ℝ) = if i = 0 then 1 else 0 := by
  unfold endpoint
  split <;> simp

theorem deg_clique (x : Fin m) :
    (letterGraph m).deg (.inl x) = (m:ℝ)-1 + if x = 0 then 1 else 0 := by
  have h : (letterGraph m).neighbors (.inl x) =
      ((clique m).neighbors x).disjSum (endpoint m x) := by
    change univ.filter ((joined m).Adj (.inl x)) = _
    ext (y|y) <;> simp only [neighbors, mem_filter, mem_univ, true_and,
      inl_mem_disjSum, inr_mem_disjSum]
    · exact Iff.rfl
    · exact (mem_endpoint _ _ _).symm
  have hc : ((letterGraph m).neighbors (.inl x)).card =
      ((clique m).neighbors x).card + (endpoint m x).card :=
    (congrArg Finset.card h).trans (card_disjSum _ _)
  rw [Factor.deg, hc, Nat.cast_add, endpoint_size]
  exact congrArg (· + if x = 0 then 1 else 0)
    ((deg_complete (A := clique m) rfl x).trans (by rw [clique_order]))

theorem deg_path (x : Fin m) :
    (letterGraph m).deg (.inr x) = (path m).deg x + if x = 0 then 1 else 0 := by
  have h : (letterGraph m).neighbors (.inr x) =
      (endpoint m x).disjSum ((path m).neighbors x) := by
    change univ.filter ((joined m).Adj (.inr x)) = _
    ext (y|y) <;> simp only [neighbors, mem_filter, mem_univ, true_and,
      inl_mem_disjSum, inr_mem_disjSum]
    · exact (mem_endpoint _ _ _).symm
    · exact Iff.rfl
  have hc : ((letterGraph m).neighbors (.inr x)).card =
      (endpoint m x).card + ((path m).neighbors x).card :=
    (congrArg Finset.card h).trans (card_disjSum _ _)
  rw [Factor.deg, hc, Nat.cast_add, endpoint_size, add_comm]
  rfl

theorem path_bound (x : Fin m) : (path m).deg x ≤ 2 := by
  rw [deg_eq_degree]
  change ((pathGraph m).degree x : ℝ) ≤ 2
  exact_mod_cast Power.path_degree_le_two x

theorem degree_le (hm : 3 ≤ m) (x : (letterGraph m).V) : (letterGraph m).deg x ≤ m := by
  have hm' : (3 : ℝ) ≤ m := by exact_mod_cast hm
  cases x with
  | inl i => rw [deg_clique]; split <;> linarith
  | inr i => rw [deg_path]; split <;> linarith [path_bound m i]

theorem sum_path_deg :
    ∑ x : Fin m, (path m).deg x = 2 * ((m:ℝ) - 1) := by
  have h := mean_eq_average (path m)
  rw [mean, Fintype.expect_eq_sum_div_card, path_order] at h
  change _ = ADCP.averageDegree (pathGraph m) at h
  rw [Power.path_average_degree, Nat.cast_sub (NeZero.one_le : 1 ≤ m), Nat.cast_one] at h
  exact (div_left_inj' (Nat.cast_ne_zero.mpr (NeZero.ne m) : (m:ℝ) ≠ 0)).mp h

theorem mean_eq : (letterGraph m).mean = ((m:ℝ)+1)/2 := by
  rw [mean, Fintype.expect_eq_sum_div_card, letter_order]
  change (∑ x : Fin m ⊕ Fin m, (letterGraph m).deg x) / _ = _
  rw [Fintype.sum_sum_type]
  simp only [deg_clique, deg_path, sum_add_distrib, sum_path_deg]
  simp [sum_const, nsmul_eq_mul]
  have hm : (m:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  field_simp
  ring

theorem average_eq : ADCP.averageDegree (joined m) = ((m:ℝ)+1)/2 :=
  (mean_eq_average (letterGraph m)).symm.trans (mean_eq m)

end ADCP.Mixed.Bridge
