import Mixed.Product.Moments

/-!
# Domination on a partition with no crossing edges

An induced part can be covered only from inside that part. This applies
in particular to the products with individual connected components of
the second factor, even when the first factor is disconnected.
-/

noncomputable section
namespace ACPD.Mixed.Factor
open Finset
open scoped Classical BigOperators

/-- Additivity for a finite partition described by embeddings of its parts. -/
theorem domination_parts {ι : Type} [Fintype ι] (H : Factor) (A : ι → Factor)
    (p : H.V → ι) (e : ∀ i, (A i).V → H.V)
    (hi : ∀ i, Function.Injective (e i)) (hp : ∀ i x, p (e i x) = i)
    (hs : ∀ i x, p x = i → ∃ u, e i u = x)
    (ha : ∀ i x y, H.G.Adj (e i x) (e i y) ↔ (A i).G.Adj x y)
    (hc : ∀ x y, H.G.Adj x y → p x = p y) :
    dominationNumber H.G = ∑ i, dominationNumber (A i).G := by
  apply le_antisymm
  · choose T hT ht using fun i => dominationNumber_spec (A i).G
    let S := univ.biUnion fun i => (T i).image (e i)
    have hS : IsDominatingSet H.G S := by
      rw [isDominatingSet_iff]
      intro x
      generalize hx : p x = i
      obtain ⟨u,rfl⟩ := hs i x hx
      obtain ⟨v,hv,huv⟩ := isDominatingSet_iff.mp (hT i) u
      exact ⟨e i v, mem_biUnion.mpr ⟨i,mem_univ _,mem_image_of_mem _ hv⟩,
        huv.imp (congrArg (e i)) (ha i u v).mpr⟩
    refine (dominationNumber_le hS).trans (card_biUnion_le.trans ?_)
    exact sum_le_sum fun i _ => card_image_le.trans_eq (ht i)
  · obtain ⟨S,hS,hs'⟩ := dominationNumber_spec H.G
    let T (i : ι) := univ.filter fun x => e i x ∈ S
    have hT (i : ι) : IsDominatingSet (A i).G (T i) := by
      rw [isDominatingSet_iff]
      intro x
      obtain ⟨y,hy,hxy⟩ := isDominatingSet_iff.mp hS (e i x)
      have hpy : p y = i :=
        (hxy.elim (congrArg p) (hc _ _)).symm.trans (hp i x)
      obtain ⟨v,rfl⟩ := hs i y hpy
      exact ⟨v, mem_filter.mpr ⟨mem_univ _,hy⟩, hxy.imp (fun he => hi i he) (ha i x v).mp⟩
    calc
      _ ≤ ∑ i, (S.filter fun x => p x = i).card := by
        refine sum_le_sum fun i _ => (dominationNumber_le (hT i)).trans ?_
        exact card_le_card_of_injOn (e i)
          (fun x hx => mem_filter.mpr ⟨(mem_filter.mp hx).2, hp i x⟩) (hi i).injOn
      _ = S.card := by simpa using sum_card_fiberwise_eq_card_filter S univ p
      _ = _ := hs'

/-- A connected component, with its own induced graph and vertex type. -/
def component (A : Factor) (C : A.G.ConnectedComponent) : Factor :=
  let _ : Nonempty C := C.connected_toSimpleGraph.nonempty
  ofGraph C.toSimpleGraph

theorem domination_box_components (W A : Factor) :
    dominationNumber (W.box A).G =
      ∑ C : A.G.ConnectedComponent, dominationNumber (W.box (A.component C)).G := by
  refine domination_parts (W.box A) (fun C => W.box (A.component C))
    (fun x => A.G.connectedComponentMk x.2)
    (fun _ x => (x.1,x.2.val)) ?_ ?_ ?_ ?_ ?_
  · rintro C ⟨w,x⟩ ⟨w',x'⟩ h
    exact Prod.ext (Prod.mk.inj h).1 (Subtype.ext (Prod.mk.inj h).2)
  · exact fun _ x => x.2.property
  · rintro C ⟨w,x⟩ hx
    exact ⟨(w,⟨x,hx⟩),rfl⟩
  · rintro C ⟨w,x⟩ ⟨w',x'⟩
    change (W.G □ A.G).Adj (w,x.val) (w',x'.val) ↔
      (W.G □ C.toSimpleGraph).Adj (w,x) (w',x')
    rw [SimpleGraph.boxProd_adj, SimpleGraph.boxProd_adj]
    exact or_congr (and_congr Iff.rfl Subtype.val_inj) Iff.rfl
  · intro x y h
    rcases SimpleGraph.boxProd_adj.mp h with h | h
    · exact congrArg A.G.connectedComponentMk h.2
    · exact SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj h.1

end ACPD.Mixed.Factor
