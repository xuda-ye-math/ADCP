import Supplement.Infimum.Components
import Supplement.Infimum.Comparison
import Supplement.Infimum.Projection

/-!
# Structure of a locally minimizing factor

Counting projections and counting edges give successive lower bounds.
Comparison with stars forces both bounds to be equalities on every component.
-/

noncomputable section
namespace ACPD.Mixed.Factor.Min
open Finset
open scoped Classical BigOperators

variable {W A : Factor}

theorem sum_gamma (W A : Factor) :
    gamma (W.box A) = ∑ c : A.G.ConnectedComponent, gamma (W.box (A.component c)) :=
  domination_box_components W A

private theorem gamma_lower (W A : Factor) :
    Fintype.card A.G.ConnectedComponent * gamma W ≤ gamma (W.box A) := by
  rw [sum_gamma]
  simpa only [sum_const, card_univ, smul_eq_mul] using
    (sum_le_sum (s := univ) (fun c _ => gamma_le_box W (A.component c)))

private theorem LocalMinimum.gamma_upper (h : LocalMinimum W A) :
    gamma (W.box A) + edges A * gamma W ≤ order A * gamma W := by
  have hf := h.frac_le
  rw [frac,card_box,frac,mean_eq_average,averageDegree,Nat.cast_mul] at hf
  field_simp at hf
  have h' : (gamma (W.box A) : ℝ) + (edges A : ℝ) * gamma W ≤
      (order A : ℝ) * gamma W := by
    unfold gamma edges order
    linarith only [hf]
  exact_mod_cast h'

theorem LocalMinimum.counts (h : LocalMinimum W A) :
    order A = edges A + Fintype.card A.G.ConnectedComponent ∧
    gamma (W.box A) = Fintype.card A.G.ConnectedComponent * gamma W := by
  have hu := h.gamma_upper
  have hl := gamma_lower W A
  have hs := Nat.mul_le_mul_right (gamma W) (order_le A)
  rw [add_mul] at hs
  refine ⟨Nat.eq_of_mul_eq_mul_right (gamma_pos W) ?_,by omega⟩
  rw [add_mul]
  omega

theorem LocalMinimum.projection_eq (h : LocalMinimum W A) (c : A.G.ConnectedComponent) :
    gamma (W.box (A.component c)) = gamma W := by
  have hs := h.counts.2.symm
  rw [sum_gamma] at hs
  have hs' : (∑ _ : A.G.ConnectedComponent, gamma W) =
      ∑ c : A.G.ConnectedComponent, gamma (W.box (A.component c)) := by
    rw [sum_const,card_univ,smul_eq_mul]
    exact hs
  exact ((sum_eq_sum_iff_of_le (fun c _ => gamma_le_box W (A.component c))).mp
    hs' c (mem_univ _)).symm

private theorem complete_tree_small {T : Factor} (ht : T.G.IsTree) (hc : T.G = ⊤) :
    order T ≤ 2 := by
  by_contra! h
  let : Nontrivial T.V := Fintype.one_lt_card_iff_nontrivial.mp (lt_trans (by decide : 1 < 2) h)
  obtain ⟨x,hx⟩ := ht.exists_vert_degree_one_of_nontrivial
  have hdeg := deg_complete hc x
  rw [deg_eq_degree,hx,Nat.cast_one] at hdeg
  have hv : (2 : ℝ) < Fintype.card T.V := by exact_mod_cast h
  linarith only [hdeg,hv]

/-- Every component is either a single vertex or a single edge. -/
def Matching (A : Factor) : Prop :=
  ∀ c : A.G.ConnectedComponent,
    (A.component c).G = ⊤ ∧ order (A.component c) ≤ 2

theorem LocalMinimum.matching (h : LocalMinimum W A) (hW : 0 < W.mean) :
    Matching A := by
  intro c
  have hc := complete_of_projection hW (h.projection_eq c)
  exact ⟨hc, complete_tree_small (tree_of_order_eq A h.counts.1 c) hc⟩

theorem Matching.deg_le (h : Matching A) (x : A.V) : A.deg x ≤ 1 := by
  let c := A.G.connectedComponentMk x
  let v : c := ⟨x,rfl⟩
  obtain ⟨ht,hsize⟩ := h c
  have hdeg := deg_complete ht v
  rw [deg_eq_degree (A.component c) v,component_degree A c v] at hdeg
  have hv : (Fintype.card (A.component c).V : ℝ) ≤ 2 := by exact_mod_cast hsize
  rw [deg_eq_degree]
  change (A.G.degree x : ℝ) = _ at hdeg
  linarith only [hdeg,hv]

theorem Matching.mean_le (h : Matching A) : A.mean ≤ 1 :=
  mean_le_of_deg_le h.deg_le

end ACPD.Mixed.Factor.Min
