import Mixed.Surplus.ResidualMass
import Mixed.Reserve.Repair

/-!
# Covering the selected letters and lifting a residual cover

A move into the selected centers S covers every letter in the open
neighborhood of S. On the remaining letters it is enough to keep any
subgraph of the induced graph. The prefix and suffix are unrestricted
and the same set of requested reserve vertices is used at each step.
-/

noncomputable section
namespace ACPD.Mixed.Factor
open Finset
open scoped Classical BigOperators

theorem frac_open_full (A : Factor) (S : Finset A.V) (h : A.mass (A.openSet S) = 1)
    (P Q Z : Factor) (T : Finset Z.V) :
    (reserve Z T).cost (P.box (A.box Q)) ≤ A.mass S := by
  have hU := (A.mass_eq_one_iff _).mp h
  have hS : IsDominatingSet A.G S := by
    refine isDominatingSet_iff.mpr fun x => ?_
    obtain ⟨y, hy, hxy⟩ := mem_openSet.mp (show x ∈ A.openSet S from hU.symm ▸ mem_univ x)
    exact ⟨y, hy, Or.inr hxy⟩
  let F := P.box (A.box Q)
  have hm : (reserve Z T).cost F ≤ (F.box Z).frac :=
    (coverFraction_mono (A := F.box Z) (subset_univ _)).trans_eq (F.box Z).coverFraction_univ
  refine (hm.trans (F.frac_box_le_left Z)).trans ?_
  refine (P.frac_box_le_right (A.box Q)).trans ((A.frac_box_le_left Q).trans ?_)
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (dominationNumber_le hS)) (by positivity)

namespace Residual

private theorem box_map {A B : Factor} (e : B.V → A.V)
    (he : ∀ x y, B.G.Adj x y → A.G.Adj (e x) (e y)) (Q : Factor)
    {x y : B.V} {z t : Q.V} (h : (B.box Q).G.Adj (x,z) (y,t)) :
    (A.box Q).G.Adj (e x,z) (e y,t) := by
  change (B.G □ Q.G).Adj (x,z) (y,t) at h
  change (A.G □ Q.G).Adj (e x,z) (e y,t)
  rw [SimpleGraph.boxProd_adj] at h ⊢
  exact h.imp (fun hh => ⟨he _ _ hh.1, hh.2⟩) (fun hh => ⟨hh.1, congrArg e hh.2⟩)

private theorem cover_box (A B : Factor) (S : Finset A.V) (e : B.V → A.V)
    (he : ∀ x y, B.G.Adj x y → A.G.Adj (e x) (e y))
    (hr : ∀ x, x ∉ A.openSet S → ∃ y, e y = x)
    (hn : (Fintype.card B.V : ℝ) / Fintype.card A.V = 1 - A.mass (A.openSet S))
    (Q : Factor) (T : Finset Q.V) :
    (A.box Q).coverFraction (univ ×ˢ T) ≤ A.mass S +
      (1 - A.mass (A.openSet S)) * (B.box Q).coverFraction (univ ×ˢ T) := by
  obtain ⟨C, hC, hc⟩ := (B.box Q).coverNumber_spec (univ ×ˢ T)
  let j := fun w : B.V × Q.V => (e w.1, w.2)
  let D : Finset (A.V × Q.V) := S ×ˢ univ ∪ C.image j
  have hD : (A.box Q).Covers (univ ×ˢ T) D := by
    rintro ⟨x,z⟩ hz
    by_cases hx : x ∈ A.openSet S
    · obtain ⟨y, hy, hxy⟩ := mem_openSet.mp hx
      have hm : (y,z) ∈ D := mem_union_left _ (mem_product.mpr ⟨hy, mem_univ _⟩)
      exact ⟨(y,z), hm, Or.inr (SimpleGraph.boxProd_adj_left.mpr hxy)⟩
    · obtain ⟨v, rfl⟩ := hr x hx
      obtain ⟨⟨y,t⟩, hy, hxy⟩ := hC (v,z)
        (mem_product.mpr ⟨mem_univ _, (mem_product.mp hz).2⟩)
      have hm : (e y,t) ∈ D := mem_union_right _ (mem_image_of_mem j hy)
      exact ⟨(e y,t), hm, hxy.imp (congrArg j) (box_map e he Q)⟩
  have hc' : (A.box Q).coverNumber (univ ×ˢ T) ≤
      S.card * Fintype.card Q.V + (B.box Q).coverNumber (univ ×ˢ T) := by
    refine (coverNumber_le hD).trans ?_
    change D.card ≤ _
    refine (card_union_le _ _).trans ?_
    rw [card_product, card_univ, ← hc]
    exact Nat.add_le_add_left card_image_le _
  rw [← hn]
  unfold coverFraction
  rw [mass, card_box, card_box, Nat.cast_mul, Nat.cast_mul]
  refine (div_le_div_of_nonneg_right ((Nat.cast_le (α := ℝ)).mpr hc') (by positivity)).trans_eq ?_
  rw [Nat.cast_add, Nat.cast_mul]
  field_simp

private theorem swap_first (P A Q : Factor) :
    (P.box (A.box Q)).Similar (A.box (P.box Q)) :=
  (box_assoc P A Q).symm.trans
    (((box_comm P A).box (Similar.refl Q)).trans (box_assoc A P Q))

theorem cover (A : Factor) (S : Finset A.V)
    [Nonempty ↥((A.openSet S)ᶜ : Finset A.V)]
    (G : SimpleGraph ↥((A.openSet S)ᶜ : Finset A.V))
    (hG : ∀ x y, G.Adj x y → A.G.Adj x.val y.val) (P Q Z : Factor) (T : Finset Z.V) :
    (reserve Z T).cost (P.box (A.box Q)) ≤ A.mass S +
      (1 - A.mass (A.openSet S)) * (reserve Z T).cost (P.box ((ofGraph G).box Q)) := by
  rw [(reserve Z T).similar (swap_first P A Q),
    (reserve Z T).similar (swap_first P (ofGraph G) Q)]
  change ((A.box (P.box Q)).box Z).coverFraction (univ ×ˢ T) ≤ A.mass S +
    (1 - A.mass (A.openSet S)) *
      (((ofGraph G).box (P.box Q)).box Z).coverFraction (univ ×ˢ T)
  rw [coverFraction_box_assoc, coverFraction_box_assoc]
  refine cover_box A (ofGraph G) S Subtype.val hG ?_ ?_ ((P.box Q).box Z) (univ ×ˢ T)
  · exact fun x hx => ⟨⟨x, mem_compl.mpr hx⟩, rfl⟩
  · change (Fintype.card ↥((A.openSet S)ᶜ : Finset A.V) : ℝ) / Fintype.card A.V = _
    rw [Fintype.card_coe]
    exact A.mass_compl _

end Residual
end ACPD.Mixed.Factor
