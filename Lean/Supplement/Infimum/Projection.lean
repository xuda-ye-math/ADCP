import Supplement.Infimum.Basic

/-!
# Equality in the projection bound

If projection loses no centers, each occupied row contains exactly one center.
Every outside row then requires all letters at distinct neighboring rows.
-/

noncomputable section
namespace ACPD.Mixed.Factor.Min
open Finset
open scoped Classical

variable {W T : Factor} {S : Finset (W.V × T.V)}

private theorem outside (hS : IsDominatingSet (W.box T).G S)
    {x : W.V} (hx : x ∉ S.image Prod.fst) (v : T.V) :
    ∃ y, (y,v) ∈ S ∧ W.G.Adj x y := by
  obtain ⟨⟨y,t⟩,hy,h⟩ := isDominatingSet_iff.mp hS (x,v)
  have hne : x ≠ y := fun hxy => hx (mem_image.mpr ⟨(y,t),hy,hxy.symm⟩)
  rcases h with h|h
  · exact (hne (Prod.mk.inj h).1).elim
  rcases SimpleGraph.boxProd_adj.mp h with ⟨he,het⟩|⟨_,he⟩
  · exact ⟨y, (show v = t from het) ▸ hy, he⟩
  exact (hne he).elim

private theorem independent [Nontrivial T.V]
    (hS : IsDominatingSet (W.box T).G S)
    (hinj : Set.InjOn Prod.fst (S : Set (W.V × T.V)))
    (hmin : (S.image Prod.fst).card = gamma W) :
    ∀ u ∈ S.image Prod.fst, ∀ w ∈ S.image Prod.fst, ¬ W.G.Adj u w := by
  intro u hu w hw huw
  obtain ⟨⟨x,t⟩,ht,hx⟩ := mem_image.mp hu
  change x = u at hx
  subst x
  obtain ⟨v,hv⟩ := exists_ne t
  have hdom : IsDominatingSet W.G ((S.image Prod.fst).erase u) := by
    apply isDominatingSet_iff.mpr
    intro z
    by_cases hzu : z = u
    · subst z
      exact ⟨w,mem_erase.mpr ⟨huw.ne.symm,hw⟩, Or.inr huw⟩
    by_cases hz : z ∈ S.image Prod.fst
    · exact ⟨z,mem_erase.mpr ⟨hzu,hz⟩, Or.inl rfl⟩
    obtain ⟨y,hy,hzy⟩ := outside hS hz v
    have hne : y ≠ u := by
      intro hyu
      subst y
      exact hv (Prod.mk.inj (hinj hy ht rfl)).2
    exact ⟨y, mem_erase.mpr ⟨hne,mem_image.mpr ⟨(y,v),hy,rfl⟩⟩, Or.inr hzy⟩
  exact (not_le.mpr ((card_erase_lt_of_mem hu).trans_eq hmin)) (dominationNumber_le hdom)

/-- Equality and a nonempty edge set in the first factor force the second
factor to be complete. -/
theorem complete_of_projection (hW : 0 < W.mean)
    (he : gamma (W.box T) = gamma W) : T.G = ⊤ := by
  obtain ⟨S,hS,hcard⟩ := dominationNumber_spec (W.box T).G
  change Finset (W.V × T.V) at S
  have hs : S.card = gamma W := hcard.trans he
  have hp : (S.image Prod.fst).card = gamma W :=
    le_antisymm (card_image_le.trans_eq hs) (dominationNumber_le (proj_dominates hS))
  have hinj : Set.InjOn Prod.fst (S : Set (W.V × T.V)) :=
    card_image_iff.mp (hp.trans hs.symm)
  obtain ⟨x,_,hx⟩ := exists_mem_notMem_of_card_lt_card
    (show (S.image Prod.fst).card < (univ : Finset W.V).card by
      rw [hp,card_univ]
      exact gamma_lt_card hW)
  apply SimpleGraph.ext
  funext a b
  apply propext
  rw [SimpleGraph.top_adj]
  refine ⟨fun h => h.ne, ?_⟩
  intro hab
  let : Nontrivial T.V := ⟨a,b,hab⟩
  obtain ⟨u,hu,_⟩ := outside hS hx b
  have hu' : u ∈ S.image Prod.fst := mem_image.mpr ⟨(u,b),hu,rfl⟩
  obtain ⟨⟨w,t⟩,hw,h⟩ := isDominatingSet_iff.mp hS (u,a)
  have hw' : w ∈ S.image Prod.fst := mem_image.mpr ⟨(w,t),hw,rfl⟩
  rcases h with h|h
  · have heq : (u,a) ∈ S := h.symm ▸ hw
    exact (hab (Prod.mk.inj (hinj heq hu rfl)).2).elim
  rcases SimpleGraph.boxProd_adj.mp h with ⟨huw,_⟩|⟨hat,huw⟩
  · exact (independent hS hinj hp u hu' w hw' huw).elim
  have ht : t = b := (Prod.mk.inj (hinj hw hu (show u = w from huw).symm)).2
  exact ht ▸ (show T.G.Adj a t from hat)

end ACPD.Mixed.Factor.Min
