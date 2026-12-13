import Mixed.Surplus.Count
import Mixed.Bounds.BulkTypical

/-!
# Centers with a large coordinate

Assign each center to its first letter of degree above the threshold.
Every small target covered by such a center agrees with it on all
other letters. In a fiber we can thus bound the union of all covered
targets by a single open neighborhood.
-/

noncomputable section
namespace ACPD.Mixed.Factor
open Finset SurplusCount
open scoped Classical BigOperators

variable {A B : Factor} {T S : Finset (A.V × B.V)}

private theorem cover_left_surplus (h : (A.box B).Covers T S)
    (hsep : ∀ u ∈ T, ∀ v ∈ S, u.1 ≠ v.1) (r : ℝ) :
    (T.card : ℝ) ≤ r * S.card + A.surplus r * Fintype.card (A.box B).V := by
  refine sum_left (A := A) (B := B) fun z => ?_
  have hs : leftFiber T z ⊆ A.openSet (leftFiber S z) := by
    intro x hx
    have hu := mem_leftFiber.mp hx
    obtain ⟨⟨y,t⟩, hy, ha⟩ := h (x,z) hu
    have hne : x ≠ y := hsep (x,z) hu (y,t) hy
    change (x,z) = (y,t) ∨ (A.G □ B.G).Adj (x,z) (y,t) at ha
    rw [SimpleGraph.boxProd_adj] at ha
    rcases ha with he | ⟨ha, rfl⟩ | ⟨_, he⟩
    · exact (hne (Prod.mk.inj he).1).elim
    · exact mem_openSet.mpr ⟨y, mem_leftFiber.mpr hy, ha⟩
    · exact (hne he).elim
  exact (Nat.cast_le.mpr (card_le_card hs)).trans (A.card_openSet_le_surplus r _)

private theorem cover_right_fiber (h : (A.box B).Covers T S)
    (hsep : ∀ u ∈ T, ∀ v ∈ S, u.2 ≠ v.2) (x : A.V) :
    B.Covers (rightFiber T x) (rightFiber S x) := by
  intro z hz
  have hu := mem_rightFiber.mp hz
  obtain ⟨⟨y,t⟩, hy, ha⟩ := h (x,z) hu
  have hne : z ≠ t := hsep (x,z) hu (y,t) hy
  change (x,z) = (y,t) ∨ (A.G □ B.G).Adj (x,z) (y,t) at ha
  rw [SimpleGraph.boxProd_adj] at ha
  rcases ha with he | ⟨_, he⟩ | ⟨ha, rfl⟩
  · exact (hne (Prod.mk.inj he).2).elim
  · exact (hne he).elim
  · exact ⟨t, mem_rightFiber.mpr hy, Or.inr ha⟩

/-- For any demand with small letters and any cover consisting exclusively
of centers with a large letter, the loss over the linear bound is at
most one normalized surplus per coordinate. The price is arbitrary. -/
theorem cover_high_surplus (L : List Factor) {T S : Finset (chain L).V} {h : ℝ}
    (hh : 0 ≤ h) (hT : ∀ x ∈ T, maxCoordDeg L x ≤ h)
    (hS : ∀ y ∈ S, h < maxCoordDeg L y) (hC : (chain L).Covers T S) (r : ℝ) :
    (T.card : ℝ) ≤ r * S.card + totalSurplus L r * Fintype.card (chain L).V := by
  induction L with
  | nil =>
    have hs : S = ∅ := eq_empty_iff_forall_notMem.mpr fun y hy => (not_lt_of_ge hh) (hS y hy)
    have ht : T = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr fun x hx => ?_
      obtain ⟨y, hy, _⟩ := hC x hx
      simp [hs] at hy
    simp [ht, hs, totalSurplus]
  | cons A L ih =>
    rw [totalSurplus_cons]
    refine SurplusCount.split hC (fun y : A.V × (chain L).V => h < A.deg y.1)
      r (A.surplus r) (totalSurplus L r) ?_ ?_
    · intro U hU W _ hW hcov
      refine cover_left_surplus (A := A) (B := chain L) hcov ?_ r
      rintro ⟨x,z⟩ hx ⟨y,t⟩ hy
      have hm : max (A.deg x) (maxCoordDeg L z) ≤ h := hT (x,z) (hU hx)
      have hn : A.deg x < A.deg y := (max_le_iff.mp hm).1.trans_lt (hW (y,t) hy)
      exact fun he => hn.ne (congrArg A.deg he)
    · intro U hU W hWS hW hcov
      have hu (x : A.V) (z : (chain L).V) (hz : (x,z) ∈ U) : maxCoordDeg L z ≤ h := by
        have hm : max (A.deg x) (maxCoordDeg L z) ≤ h := hT (x,z) (hU hz)
        exact (max_le_iff.mp hm).2
      have hw (y : A.V) (t : (chain L).V) (ht : (y,t) ∈ W) : h < maxCoordDeg L t := by
        have hm : h < max (A.deg y) (maxCoordDeg L t) := hS (y,t) (hWS ht)
        exact (lt_max_iff.mp hm).resolve_left (hW (y,t) ht)
      refine sum_right (A := A) (B := chain L) (T := U) (S := W) fun x => ?_
      refine ih (T := rightFiber U x) (S := rightFiber W x)
        (fun z hz => hu x z (mem_rightFiber.mp hz))
        (fun t ht => hw x t (mem_rightFiber.mp ht)) ?_
      refine cover_right_fiber (A := A) (B := chain L) hcov ?_ x
      rintro ⟨a,z⟩ hz ⟨b,t⟩ ht
      exact fun he => ((hu a z hz).trans_lt (hw b t ht)).ne (congrArg (maxCoordDeg L) he)

end ACPD.Mixed.Factor
