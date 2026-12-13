import Mixed.Product.Moments
import Power.Foundation.Paths

/-!
# Attaching a graph to one endpoint of a path

The distinguished vertices of the left graph are joined to the initial
vertex of a path of length p. The left graph is allowed to be empty.
-/

noncomputable section
namespace ADCP.Mixed.PathJoin
open Finset SimpleGraph Factor
open scoped Classical BigOperators

variable {V : Type} (G : SimpleGraph V) (R : V → Prop) (p : ℕ)

def graph : SimpleGraph (V ⊕ Fin (p+1)) where
  Adj x y := match x, y with
    | .inl a, .inl b => G.Adj a b
    | .inl a, .inr b => R a ∧ b = 0
    | .inr a, .inl b => R b ∧ a = 0
    | .inr a, .inr b => (pathGraph (p+1)).Adj a b
  symm.symm x y := by
    cases x <;> cases y
    · exact fun h => h.symm
    · exact fun h => h
    · exact fun h => h
    · exact fun h => h.symm
  loopless.irrefl x := by
    cases x <;> exact fun h => h.ne rfl

theorem connected (h : ∀ x, R x ∨ ∃ y, G.Adj x y ∧ R y) : (graph G R p).Connected := by
  let f : pathGraph (p+1) →g graph G R p := ⟨Sum.inr, fun h => h⟩
  have ha (x) (hx : R x) : (graph G R p).Adj (.inl x) (.inr 0) := ⟨hx, rfl⟩
  have hr (z) : (graph G R p).Reachable z (.inr 0) := by
    cases z with
    | inl x =>
      rcases h x with hx | ⟨y,hxy,hy⟩
      · exact (ha x hx).reachable
      have hg : (graph G R p).Adj (.inl x) (.inl y) := hxy
      exact hg.reachable.trans (ha y hy).reachable
    | inr y => exact Reachable.map f ((pathGraph_connected p).preconnected y 0)
  exact ⟨fun x y => (hr x).trans (hr y).symm⟩

variable [Fintype V]

def factor : Factor := ofGraph (graph G R p)

theorem order : Fintype.card (factor G R p).V = Fintype.card V + (p+1) := by
  change Fintype.card (V ⊕ Fin (p+1)) = _
  rw [Fintype.card_sum, Fintype.card_fin]

theorem deg_sum (A : Factor) (x : A.V) :
    A.deg x = ∑ y, if A.G.Adj x y then (1:ℝ) else 0 := by
  rw [sum_boole]
  rfl

theorem deg_left (x : V) : (factor G R p).deg (.inl x) =
    (∑ y, if G.Adj x y then (1:ℝ) else 0) + if R x then 1 else 0 := by
  rw [deg_sum (factor G R p) (.inl x)]
  change (∑ y : V ⊕ Fin (p+1), if (graph G R p).Adj (.inl x) y then (1:ℝ) else 0) = _
  rw [Fintype.sum_sum_type]
  congr 1
  by_cases h : R x <;> simp [graph, h]

theorem deg_right (x : Fin (p+1)) : (factor G R p).deg (.inr x) =
    (if x = 0 then ∑ y, if R y then (1:ℝ) else 0 else 0) +
      ((pathGraph (p+1)).degree x : ℝ) := by
  rw [deg_sum (factor G R p) (.inr x)]
  change (∑ y : V ⊕ Fin (p+1), if (graph G R p).Adj (.inr x) y then (1:ℝ) else 0) = _
  rw [Fintype.sum_sum_type]
  congr 1
  · by_cases h : x = 0 <;> simp [graph, h]
  · exact (deg_sum (ofGraph (pathGraph (p+1))) x).symm.trans
      (deg_eq_degree (ofGraph (pathGraph (p+1))) x)

theorem degree_root (hp : 0 < p) : (pathGraph (p+1)).degree 0 = 1 := by
  let t : Fin (p+1) := ⟨1, by omega⟩
  have h : (pathGraph (p+1)).neighborFinset 0 = {t} := by
    ext x
    rw [mem_neighborFinset, pathGraph_adj, mem_singleton, Fin.ext_iff]
    simp [t, eq_comm]
  rw [← card_neighborFinset_eq_degree, h, card_singleton]

theorem path_sum :
    (∑ x : Fin (p+1), ((pathGraph (p+1)).degree x : ℝ)) = 2 * (p:ℝ) := by
  have h := averageDegree_eq_mean (pathGraph (p+1))
  rw [Fintype.expect_eq_sum_div_card, Power.path_average_degree, Fintype.card_fin,
    Nat.add_sub_cancel, div_left_inj' (by positivity)] at h
  exact h.symm

theorem sum_right :
    (∑ x : Fin (p+1), (factor G R p).deg (.inr x)) =
      (∑ y, if R y then (1:ℝ) else 0) + 2 * (p:ℝ) := by
  simp_rw [deg_right]
  rw [sum_add_distrib, path_sum]
  simp

end ADCP.Mixed.PathJoin
