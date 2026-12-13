import Supplement.Infimum.Basic
import Supplement.Sum.Components

/-!
# Counting vertices and edges over connected components

The component vertex types are the fibers of the quotient map. All
neighbors stay in the same fiber, so the degree sum splits as well.
-/

noncomputable section
namespace ACPD.Mixed.Factor.Min
open Finset
open scoped Classical BigOperators

abbrev order (A : Factor) := Fintype.card A.V
abbrev edges (A : Factor) := A.G.edgeSet.ncard

variable (A : Factor)

private def partsEquiv : (Σ C : A.G.ConnectedComponent, (A.component C).V) ≃ A.V :=
  Equiv.sigmaFiberEquiv A.G.connectedComponentMk

theorem sum_orders : ∑ C : A.G.ConnectedComponent, order (A.component C) = order A := by
  unfold order
  rw [← Fintype.card_sigma]
  exact Fintype.card_congr (partsEquiv A)

theorem component_degree (C : A.G.ConnectedComponent) (x : C) :
    (A.component C).G.degree x = A.G.degree x.val := by
  have hx : A.G.neighborSet x.val ⊆ C.supp :=
    fun _ h => C.mem_supp_of_adj_mem_supp x.prop h
  exact SimpleGraph.degree_induce_of_neighborSet_subset (v := (x : C.supp)) hx

private theorem sum_degrees (T : Factor) :
    ∑ x, T.G.degree x = 2 * edges T := by
  rw [T.G.sum_degrees_eq_twice_card_edges,SimpleGraph.edgeFinset_card,
    ← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]

theorem sum_edges : ∑ C : A.G.ConnectedComponent, edges (A.component C) = edges A := by
  have h : ∑ C : A.G.ConnectedComponent, ∑ x, (A.component C).G.degree x =
      ∑ x, A.G.degree x := by
    let f := fun p : (Σ C : A.G.ConnectedComponent, (A.component C).V) =>
      (A.component p.1).G.degree p.2
    refine (Fintype.sum_sigma f).symm.trans ?_
    exact Fintype.sum_equiv (partsEquiv A) _ _ fun p => component_degree A p.1 p.2
  simp_rw [sum_degrees] at h
  rw [← mul_sum] at h
  omega

theorem component_order_le (C : A.G.ConnectedComponent) :
    order (A.component C) ≤ edges (A.component C) + 1 := by
  have h : (A.component C).G.Connected := C.connected_toSimpleGraph
  have he := h.card_vert_le_card_edgeSet_add_one
  rw [Nat.card_eq_fintype_card,Nat.card_coe_set_eq] at he
  exact he

theorem order_le :
    order A ≤ edges A + Fintype.card A.G.ConnectedComponent := by
  have h := sum_le_sum (s := univ) (fun C _ => component_order_le A C)
  rw [sum_add_distrib,sum_orders,sum_edges,sum_const,smul_eq_mul,mul_one,card_univ] at h
  exact h

theorem tree_of_order_eq
    (h : order A = edges A + Fintype.card A.G.ConnectedComponent)
    (C : A.G.ConnectedComponent) : (A.component C).G.IsTree := by
  have hs : ∑ c : A.G.ConnectedComponent, order (A.component c) =
      ∑ c : A.G.ConnectedComponent, (edges (A.component c) + 1) := by
    rw [sum_add_distrib,sum_orders,sum_edges,sum_const,smul_eq_mul,mul_one,card_univ]
    exact h
  have hc := (sum_eq_sum_iff_of_le (fun c _ => component_order_le A c)).mp hs C (mem_univ _)
  refine SimpleGraph.isTree_iff_connected_and_card.mpr ⟨C.connected_toSimpleGraph,?_⟩
  rw [Nat.card_coe_set_eq,Nat.card_eq_fintype_card]
  exact hc.symm

end ACPD.Mixed.Factor.Min
