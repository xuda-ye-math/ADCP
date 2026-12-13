import Supplement.Hubs.Join
import Supplement.Hubs.Basic

/-!
# A star joined to a path

Use a path of length p, with the initial vertex as the distinguished
center and the other p vertices as the path in the statement. All l
additional leaves are joined to the distinguished center.
-/

noncomputable section
namespace ACPD.Mixed.Broom
open Finset Factor SimpleGraph
open scoped Classical BigOperators

abbrev base (l p : ℕ) : Factor :=
  PathJoin.factor (⊥ : SimpleGraph (Fin l)) (fun _ => True) p

def root (l p : ℕ) : (base l p).V := Sum.inr 0

theorem order (l p : ℕ) : Fintype.card (base l p).V = l + (p+1) := by
  rw [base, PathJoin.order, Fintype.card_fin]

theorem leaf_deg (l p : ℕ) (x : Fin l) : (base l p).deg (.inl x) = 1 := by
  rw [PathJoin.deg_left (⊥ : SimpleGraph (Fin l)) (fun _ => True) p x]
  simp

theorem center_deg (l p : ℕ) (hp : 0 < p) :
    (base l p).deg (root l p) = l + 1 := by
  rw [root, PathJoin.deg_right (⊥ : SimpleGraph (Fin l)) (fun _ => True) p 0,
    PathJoin.degree_root p hp]
  simp

theorem ordinary_deg (l p : ℕ) (x : (base l p).V) (hx : x ≠ root l p) :
    (base l p).deg x ≤ 2 := by
  change Fin l ⊕ Fin (p+1) at x
  cases x with
  | inl x => rw [leaf_deg]; norm_num
  | inr y =>
    have hy : y ≠ 0 := fun h => hx (congrArg Sum.inr h)
    rw [PathJoin.deg_right (⊥ : SimpleGraph (Fin l)) (fun _ => True) p y,
      ite_eq_right hy, zero_add]
    exact_mod_cast Power.path_degree_le_two y

theorem sum_deg (l p : ℕ) :
    (∑ x, (base l p).deg x) = 2 * ((l:ℝ) + p) := by
  change (∑ x : Fin l ⊕ Fin (p+1), (base l p).deg x) = _
  rw [Fintype.sum_sum_type (fun x : Fin l ⊕ Fin (p+1) => (base l p).deg x)]
  simp_rw [leaf_deg]
  rw [PathJoin.sum_right (⊥ : SimpleGraph (Fin l)) (fun _ => True)]
  simp
  ring

theorem mean_base (l p : ℕ) : (base l p).mean =
    2 - 2 / Fintype.card (base l p).V := by
  rw [mean, Fintype.expect_eq_sum_div_card, sum_deg, order, Nat.cast_add,
    Nat.cast_add, Nat.cast_one]
  field_simp
  ring

theorem base_isTree (l p : ℕ) : (base l p).G.IsTree := by
  refine isTree_iff_connected_and_card.mpr
    ⟨PathJoin.connected _ _ _ (fun _ => Or.inl trivial), ?_⟩
  have hm := mean_eq_average (base l p)
  rw [mean, Fintype.expect_eq_sum_div_card, sum_deg, averageDegree,
    div_left_inj' (by positivity)] at hm
  have he : (base l p).G.edgeSet.ncard = l+p := by
    have h : ((base l p).G.edgeSet.ncard : ℝ) = (l:ℝ) + p := by linarith only [hm]
    exact_mod_cast h
  rw [Nat.card_coe_set_eq, he, Nat.card_eq_fintype_card, order, Nat.add_assoc]

/-- The construction with an m-vertex star and total order N. Truncated
subtraction just provides a tree for the initial exceptional indices. -/
def tree (m N : ℕ) : Factor := base (m-1) (N-m)

def center (m N : ℕ) : (tree m N).V := root (m-1) (N-m)

theorem isTree (m N : ℕ) : (tree m N).G.IsTree := base_isTree _ _

variable {m N : ℕ}

theorem card_tree (hm : 1 ≤ m) (hN : m < N) :
    Fintype.card (tree m N).V = N := by
  rw [tree, order]; omega

theorem mean_tree (hm : 1 ≤ m) (hN : m < N) :
    (tree m N).mean = 2 - 2 / (N:ℝ) := by
  refine (mean_base (m-1) (N-m)).trans ?_
  rw [show Fintype.card (base (m-1) (N-m)).V = N from card_tree hm hN]

theorem center_tree (hm : 1 ≤ m) (hN : m < N) :
    (tree m N).deg (center m N) = m := by
  change (base (m-1) (N-m)).deg (root (m-1) (N-m)) = _
  rw [center_deg _ _ (by omega), Nat.cast_sub hm, Nat.cast_one,
    sub_add_cancel]

theorem small_tree (x : (tree m N).V) (hx : x ≠ center m N) :
    (tree m N).deg x ≤ 2 := ordinary_deg _ _ x hx

theorem max_tree (hm : 2 ≤ m) (hN : m < N) (x : (tree m N).V) :
    (tree m N).deg x ≤ m := by
  by_cases hx : x = center m N
  · rw [hx, center_tree (by omega) hN]
  exact (small_tree x hx).trans (by exact_mod_cast hm)

theorem second_tree (hm : 1 ≤ m) (hN : m < N) :
    (tree m N).second ≤ 4 + (m:ℝ)^2 / N := by
  let A := tree m N
  have hs : A.second ≤ 𝔼 x : A.V, ((4:ℝ) + if x = center m N then (m:ℝ)^2 else 0) := by
    refine expect_le_expect fun x _ => ?_
    by_cases hx : x = center m N
    · rw [ite_eq_left hx, hx, center_tree hm hN]
      exact le_add_of_nonneg_left (by norm_num)
    rw [ite_eq_right hx, add_zero]
    exact (pow_le_pow_left₀ (A.deg_nonneg x) (small_tree x hx) 2).trans_eq (by norm_num)
  refine hs.trans_eq ?_
  rw [expect_add_distrib, Fintype.expect_const, Fintype.expect_eq_sum_div_card,
    card_tree hm hN]
  simp

theorem mass_center (hm : 1 ≤ m) (hN : m < N) :
    (tree m N).mass {center m N} = 1 / N := by
  rw [mass, card_tree hm hN, card_singleton, Nat.cast_one]

theorem mass_neighbors (hm : 1 ≤ m) (hN : m < N) :
    (tree m N).mass ((tree m N).openSet {center m N}) = (m:ℝ) / N := by
  rw [mass, card_tree hm hN]
  simp only [openSet, singleton_biUnion]
  exact congrArg (fun x : ℝ => x / N) (center_tree hm hN)

end ACPD.Mixed.Broom
