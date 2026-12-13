import Mixed.Connected.Basic
import Mixed.Product.Groups

/-!
# Reserving two groups of factors for connectivity

Each group of mean degree at least w has at least w vertices. Two such
groups give a product with at least w² vertices, so one joining layer
costs at most 1/w² of the whole graph.
-/

noncomputable section
namespace ACPD.Mixed.Factor
open Finset
open scoped Classical BigOperators

def connectedFrac (A : Factor) : ℝ :=
  connectedDominationNumber A.G / (Fintype.card A.V : ℝ)

def connectedDensity (A : Factor) : ℝ := (1 + A.mean) * A.connectedFrac

variable {A B : Factor}

theorem Similar.connected (h : A.Similar B) (hc : A.G.Connected) : B.G.Connected := by
  obtain ⟨e⟩ := h
  exact e.connected_iff.mp hc

theorem Similar.connectedFrac (h : A.Similar B) : A.connectedFrac = B.connectedFrac := by
  obtain ⟨e⟩ := h
  unfold Factor.connectedFrac
  rw [connectedDominationNumber_eq_of_iso e, Fintype.card_congr e.toEquiv]

theorem Similar.connectedDensity (h : A.Similar B) :
    A.connectedDensity = B.connectedDensity := by
  unfold Factor.connectedDensity
  rw [h.mean, h.connectedFrac]

theorem connected_chain {L : List Factor} (h : ∀ A ∈ L, A.G.Connected) :
    (chain L).G.Connected := by
  induction L with
  | nil =>
    change (⊥ : SimpleGraph Unit).Connected
    exact SimpleGraph.Connected.of_subsingleton
  | cons A L ih =>
    exact (h A List.mem_cons_self).boxProd (ih fun B hB => h B (List.mem_cons_of_mem _ hB))

theorem connectedFrac_le_one (h : A.G.Connected) : A.connectedFrac ≤ 1 := by
  rw [connectedFrac, div_le_one (by positivity)]
  have hc := connectedDominationNumber_le (IsConnectedDominatingSet.univ h)
  rw [card_univ] at hc
  exact Nat.cast_le.mpr hc

theorem density_le_connectedDensity (h : A.G.Connected) : A.density ≤ A.connectedDensity :=
  mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (dominationNumber_le_connected h)) (Nat.cast_nonneg _))
    (add_nonneg zero_le_one A.mean_nonneg)

theorem connectedFrac_box_le (hA : A.G.Connected) (hB : B.G.Connected) :
    (A.box B).connectedFrac ≤ A.frac + 1 / (Fintype.card B.V : ℝ) := by
  rw [connectedFrac, card_box, Nat.cast_mul, frac]
  refine (div_le_div_of_nonneg_right (Nat.cast_le.mpr
    (connectedDominationNumber_box_le hA hB)) (by positivity)).trans_eq ?_
  push_cast
  field_simp

private theorem mean_le_order (A : Factor) : A.mean ≤ (Fintype.card A.V : ℝ) :=
  mean_le_of_deg_le fun _ => Nat.cast_le.mpr (card_le_univ _)

/-- Set aside two consecutive groups of mean degree between w and 2w.
The remaining factors only have to be dominated in the ordinary sense. -/
theorem connectedFrac_sublist {L : List Factor} {w : ℝ}
    (hc : ∀ A ∈ L, A.G.Connected) (hm : ∀ A ∈ L, A.mean ≤ w)
    (hw : 1 ≤ w) (ht : 8 * w ≤ 1 + (chain L).mean) :
    ∃ X : List Factor, X.Sublist L ∧ (chain L).mean ≤ (chain X).mean + 4 * w ∧
      (chain L).connectedFrac ≤ (chain X).frac + 1 / w^2 := by
  have hw' := zero_lt_one.trans_le hw
  obtain ⟨U,J,hL,hu,hu'⟩ := take_group hm hw' (by linarith only [hw,ht])
  have hmJ : ∀ A ∈ J, A.mean ≤ w := by
    intro A ha
    exact hm A (hL.symm ▸ List.mem_append_right U ha)
  have hsum : (chain L).mean = (chain U).mean + (chain J).mean := by
    rw [hL, mean_append]
  obtain ⟨Y,X,hJ,hy,hy'⟩ := take_group hmJ hw' (by linarith only [hw,ht,hsum,hu'])
  let B := (chain U).box (chain Y)
  have hi : (chain L).Similar ((chain X).box B) := by
    rw [hL, hJ, ← List.append_assoc]
    exact (chain_append _ _).trans ((box_comm _ _).trans
      ((Similar.refl _).box (chain_append _ _)))
  have hb : w^2 ≤ (Fintype.card B.V : ℝ) := by
    unfold B
    rw [card_box, Nat.cast_mul, sq]
    exact mul_le_mul (hu.trans (mean_le_order _)) (hy.trans (mean_le_order _))
      hw'.le (Nat.cast_nonneg _)
  have hbox : ((chain X).G □ B.G).Connected := hi.connected (connected_chain hc)
  refine ⟨X, ?_, ?_, ?_⟩
  · rw [hL, hJ]
    exact (List.sublist_append_right _ _).trans (List.sublist_append_right _ _)
  · rw [hJ, mean_append] at hsum
    linarith only [hsum,hu',hy']
  · rw [hi.connectedFrac]
    exact (connectedFrac_box_le hbox.ofBoxProdLeft hbox.ofBoxProdRight).trans
      (add_le_add_right (one_div_le_one_div_of_le (by positivity) hb) _)

end ACPD.Mixed.Factor
