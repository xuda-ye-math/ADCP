import Mixed.Reserve.RepairCore
import Mixed.Reserve.Demand

/-!
# Partial covers as demands for recursive repair

The target condition refers only to the last coordinate. Changing the
prefix by a graph isomorphism or reassociating the product preserves it.
-/

noncomputable section
namespace ACPD.Mixed
open Finset
open scoped Classical BigOperators

namespace Factor

variable {A B : Factor}

private theorem coverNumber_le_map (e : A.G ≃g B.G) {T : Finset A.V} {U : Finset B.V}
    (h : ∀ x, e x ∈ U → x ∈ T) : B.coverNumber U ≤ A.coverNumber T := by
  obtain ⟨S, hS, hs⟩ := A.coverNumber_spec T
  have hc : B.Covers U (S.map e.toEquiv.toEmbedding) := by
    intro z hz
    obtain ⟨x, rfl⟩ := e.surjective z
    obtain ⟨y, hy, hxy⟩ := hS x (h x hz)
    exact ⟨e y, mem_map.mpr ⟨y, hy, rfl⟩, hxy.imp (congrArg e) e.map_adj_iff.mpr⟩
  simpa only [card_map, hs] using coverNumber_le hc

theorem coverFraction_iso (e : A.G ≃g B.G) {T : Finset A.V} {U : Finset B.V}
    (h : ∀ x, x ∈ T ↔ e x ∈ U) : A.coverFraction T = B.coverFraction U := by
  have hc : A.coverNumber T = B.coverNumber U := by
    refine le_antisymm (coverNumber_le_map e.symm ?_) (coverNumber_le_map e fun x => (h x).mpr)
    intro y hy
    simpa using (h (e.symm y)).mp hy
  unfold coverFraction
  rw [hc, Fintype.card_congr e.toEquiv]

theorem Similar.coverFraction_box (h : A.Similar B) (C : Factor) (T : Finset C.V) :
    (A.box C).coverFraction (univ ×ˢ T) = (B.box C).coverFraction (univ ×ˢ T) := by
  obtain ⟨e⟩ := h
  let d : (A.box C).G ≃g (B.box C).G := {
    toEquiv := Equiv.prodCongr e.toEquiv (Equiv.refl C.V)
    map_rel_iff' := by
      rintro ⟨x,y⟩ ⟨x',y'⟩
      change (B.G □ C.G).Adj (e x,y) (e x',y') ↔ (A.G □ C.G).Adj (x,y) (x',y')
      simp only [SimpleGraph.boxProd_adj, e.map_adj_iff, e.injective.eq_iff]
  }
  refine coverFraction_iso d ?_
  rintro ⟨x,y⟩
  change (x,y) ∈ (univ : Finset A.V) ×ˢ T ↔ (e x,y) ∈ univ ×ˢ T
  simp

theorem coverFraction_box_assoc (A B C : Factor) (T : Finset C.V) :
    ((A.box B).box C).coverFraction (univ ×ˢ T) =
      (A.box (B.box C)).coverFraction (univ ×ˢ (univ ×ˢ T)) := by
  refine coverFraction_iso (A := (A.box B).box C) (B := A.box (B.box C))
    (SimpleGraph.boxProdAssoc A.G B.G C.G) ?_
  rintro ⟨⟨x,y⟩,z⟩
  change ((x,y),z) ∈ univ ×ˢ T ↔ (x,y,z) ∈ univ ×ˢ (univ ×ˢ T)
  simp

end Factor

/-- Keep the suffix graph and its requested vertices fixed while the
prefix varies throughout the recursion. -/
def reserve (B : Factor) (T : Finset B.V) : Demand where
  cost A := (A.box B).coverFraction (univ ×ˢ T)
  mass := (T.card : ℝ) / Fintype.card B.V
  price := B.coverFraction T
  cost_nn A := (A.box B).coverFraction_nonneg _
  mass_nn := by positivity
  price_nn := B.coverFraction_nonneg T
  base A := A.coverFraction_box_le_right B T
  similar h := h.coverFraction_box B T
  repair A C _ _ _ _ f := by
    rw [Factor.coverFraction_box_assoc]
    have he : ((univ : Finset C.V) ×ˢ T).card / (Fintype.card (C.box B).V : ℝ) =
        (T.card : ℝ) / Fintype.card B.V := by
      rw [card_product, card_univ, Factor.card_box, Nat.cast_mul, Nat.cast_mul,
        mul_div_mul_left _ _ (by positivity)]
    rw [← he]
    exact Factor.repair_partial (B := C.box B) f (univ ×ˢ T)

@[simp] theorem reserve_cost_univ (A B : Factor) : (reserve B univ).cost A = (A.box B).frac := by
  change (A.box B).coverFraction (univ ×ˢ (univ : Finset B.V)) = _
  rw [univ_product_univ]
  exact (A.box B).coverFraction_univ

@[simp] theorem reserve_price_univ (B : Factor) : (reserve B univ).price = B.frac :=
  B.coverFraction_univ

@[simp] theorem reserve_mass_univ (B : Factor) : (reserve B univ).mass = 1 := by
  change ((univ : Finset B.V).card : ℝ) / Fintype.card B.V = 1
  rw [card_univ, div_self (by positivity)]

end ACPD.Mixed
