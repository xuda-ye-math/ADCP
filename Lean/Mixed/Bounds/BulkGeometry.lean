import Mixed.Bounds.BulkTypical
import Mixed.Bounds.BulkWeight

/-!
# How many typical targets can use a given center?

If the center has a letter above the threshold, every typical target
it covers must differ at that letter. Such a center covers at most that
letter's degree of typical targets, regardless of its other coordinates.
-/

noncomputable section
namespace ACPD.Mixed.Factor
open Finset
open scoped Classical BigOperators

theorem deg_le_add_maxCoordDeg (L : List Factor) {x y : (chain L).V}
    (h : x = y ∨ (chain L).G.Adj x y) :
    (chain L).deg y ≤ (chain L).deg x + maxCoordDeg L y := by
  rcases h with rfl | h
  · exact le_add_of_nonneg_right (maxCoordDeg_nonneg L _)
  induction L with
  | nil => exact False.elim h
  | cons A L ih =>
    obtain ⟨x,z⟩ := x
    obtain ⟨y,t⟩ := y
    change (A.G □ (chain L).G).Adj (x,z) (y,t) at h
    change (A.box (chain L)).deg (y,t) ≤ (A.box (chain L)).deg (x,z) +
      max (A.deg y) (maxCoordDeg L t)
    rw [deg_box, deg_box]
    rcases SimpleGraph.boxProd_adj.mp h with ⟨_, rfl⟩ | ⟨hz, rfl⟩
    · linarith only [le_max_left (A.deg y) (maxCoordDeg L z), A.deg_nonneg x]
    · linarith only [ih hz, le_max_right (A.deg x) (maxCoordDeg L t)]

variable {A : Factor} {L : List Factor} {h : ℝ}
    {x y : A.V} {z t : (chain L).V}

private theorem touch_large_head (hx : A.deg x ≤ h) (hy : h < A.deg y)
    (ha : (x,z) = (y,t) ∨ (A.G □ (chain L).G).Adj (x,z) (y,t)) :
    A.G.Adj x y ∧ z = t := by
  have hne : x ≠ y := fun he => (hx.trans_lt hy).ne (congrArg A.deg he)
  rw [SimpleGraph.boxProd_adj] at ha
  rcases ha with he | he | ⟨_, he⟩
  · exact (hne (Prod.mk.inj he).1).elim
  · exact he
  · exact (hne he).elim

private theorem touch_large_tail (hz : maxCoordDeg L z ≤ h) (ht : h < maxCoordDeg L t)
    (ha : (x,z) = (y,t) ∨ (A.G □ (chain L).G).Adj (x,z) (y,t)) :
    (chain L).G.Adj z t ∧ x = y := by
  have hne : z ≠ t := fun he => (hz.trans_lt ht).ne (congrArg (maxCoordDeg L) he)
  rw [SimpleGraph.boxProd_adj] at ha
  rcases ha with he | ⟨_, he⟩ | he
  · exact (hne (Prod.mk.inj he).2).elim
  · exact (hne he).elim
  · exact he

private theorem smallWords_large_head (hy : h < A.deg y) (t : (chain L).V) :
    (((chain (A :: L)).coveredTargets (smallWords (A :: L) h) (y,t)).card : ℝ) ≤ A.deg y := by
  have hs : (chain (A :: L)).coveredTargets (smallWords (A :: L) h) (y,t) ⊆
      A.neighbors y ×ˢ ({t} : Finset (chain L).V) := by
    rintro ⟨x,z⟩ hx
    obtain ⟨hx, ha⟩ := mem_coveredTargets.mp hx
    have hm : max (A.deg x) (maxCoordDeg L z) ≤ h := mem_smallWords.mp hx
    obtain ⟨hxy, hzt⟩ := touch_large_head (L := L) (max_le_iff.mp hm).1 hy ha
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, hxy.symm⟩, mem_singleton.mpr hzt⟩
  have hc : (A.neighbors y ×ˢ ({t} : Finset (chain L).V)).card = (A.neighbors y).card := by
    rw [card_product, card_singleton, mul_one]
  exact Nat.cast_le.mpr ((card_le_card hs).trans_eq hc)

private theorem smallWords_large_tail (ht : h < maxCoordDeg L t) (y : A.V) :
    ((chain (A :: L)).coveredTargets (smallWords (A :: L) h) (y,t)).card ≤
      ((chain L).coveredTargets (smallWords L h) t).card := by
  have hs : (chain (A :: L)).coveredTargets (smallWords (A :: L) h) (y,t) ⊆
      ({y} : Finset A.V) ×ˢ (chain L).coveredTargets (smallWords L h) t := by
    rintro ⟨x,z⟩ hx
    obtain ⟨hx, ha⟩ := mem_coveredTargets.mp hx
    have hm : max (A.deg x) (maxCoordDeg L z) ≤ h := mem_smallWords.mp hx
    have hz := (max_le_iff.mp hm).2
    obtain ⟨hzt, hxy⟩ := touch_large_tail (A := A) hz ht ha
    exact mem_product.mpr ⟨mem_singleton.mpr hxy,
      mem_coveredTargets.mpr ⟨mem_smallWords.mpr hz, Or.inr hzt⟩⟩
  have hc : (({y} : Finset A.V) ×ˢ (chain L).coveredTargets (smallWords L h) t).card =
      ((chain L).coveredTargets (smallWords L h) t).card := by
    rw [card_product, card_singleton, one_mul]
  exact (card_le_card hs).trans_eq hc

theorem card_smallWords_large (L : List Factor) {h : ℝ} {x y : (chain L).V}
    (hx : maxCoordDeg L x ≤ h) (hy : h < maxCoordDeg L y)
    (ha : x = y ∨ (chain L).G.Adj x y) :
    (((chain L).coveredTargets (smallWords L h) y).card : ℝ) ≤ 1 + wordExcess L x := by
  induction L with
  | nil => exact (not_lt_of_ge hx hy).elim
  | cons A L ih =>
    obtain ⟨x,z⟩ := x
    obtain ⟨y,t⟩ := y
    change max (A.deg x) (maxCoordDeg L z) ≤ h at hx
    change h < max (A.deg y) (maxCoordDeg L t) at hy
    change (x,z) = (y,t) ∨ (A.G □ (chain L).G).Adj (x,z) (y,t) at ha
    rw [wordExcess]
    rcases lt_max_iff.mp hy with h₁ | h₂
    · obtain ⟨hxy, _⟩ := touch_large_head (L := L) (max_le_iff.mp hx).1 h₁ ha
      refine (smallWords_large_head (L := L) h₁ t).trans ?_
      linarith only [deg_le_one_add_neighborExcess hxy, wordExcess_nonneg L z]
    · have hz := (max_le_iff.mp hx).2
      obtain ⟨hzt, _⟩ := touch_large_tail (A := A) hz h₂ ha
      refine (Nat.cast_le.mpr (smallWords_large_tail (A := A) h₂ y)).trans ?_
      linarith only [ih hz h₂ (Or.inr hzt), A.neighborExcess_nonneg x]

/-- Each center that can cover a typical word sees at most this many
typical words. The bound is expressed in terms of the target alone. -/
theorem card_bulkTypical_le (L : List Factor) {h : ℝ} {x y : (chain L).V}
    (hx : x ∈ bulkTypical L h) (ha : x = y ∨ (chain L).G.Adj x y) :
    (((chain L).coveredTargets (bulkTypical L h) y).card : ℝ) ≤
      max (1 + (chain L).mean + 2*h) (1 + wordExcess L x) := by
  obtain ⟨hm, hd⟩ := mem_bulkTypical.mp hx
  rcases le_or_gt (maxCoordDeg L y) h with hy | hy
  · refine (card_coveredTargets_le _ _ _).trans (le_max_of_le_left ?_)
    linarith only [deg_le_add_maxCoordDeg L ha, hd, hy]
  · have hsub : bulkTypical L h ⊆ smallWords L h := filter_subset _ _
    refine le_max_of_le_right ?_
    exact (Nat.cast_le.mpr (card_le_card (coveredTargets_mono hsub y))).trans
      (card_smallWords_large L hm hy ha)

end ACPD.Mixed.Factor
