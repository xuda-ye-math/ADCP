import Supplement.Infimum.Rigidity
import Supplement.Cubes.Basic

/-!
# Choosing a binary component or an isolated letter

A positive mean forces an edge, and its component is an entire copy of
the binary alphabet. For a factor with no edges we use a zero-dimensional cube.
-/

noncomputable section
namespace ACPD.Mixed.Factor.Min
open ACPD.Mixed.Cube
open scoped Classical

variable {A B : Factor}

private theorem complete_similar (hA : A.G = ⊤) (hB : B.G = ⊤)
    (hc : order A = order B) : A.Similar B := by
  let e := Fintype.equivOfCardEq hc
  refine ⟨⟨e, ?_⟩⟩
  intro x y
  rw [hA,hB,SimpleGraph.top_adj,SimpleGraph.top_adj, e.injective.ne_iff]

private theorem similar_edge (hA : A.G = ⊤) (hc : order A = 2) :
    A.Similar edge :=
  complete_similar hA rfl (hc.trans (Fintype.card_fin 2).symm)

private theorem similar_unit (hA : A.G = ⊤) (hc : order A = 1) :
    A.Similar unit := by
  refine complete_similar hA ?_ (hc.trans Fintype.card_unit.symm)
  change (⊥ : SimpleGraph Unit) = ⊤
  ext x y
  simp [Subsingleton.elim x y]

theorem Matching.edgeComponent (h : Matching A) (hp : 0 < A.mean) :
    ∃ c : A.G.ConnectedComponent, (A.component c).Similar edge := by
  obtain ⟨x,y,hxy⟩ := exists_edge_of_mean_pos hp
  let c := A.G.connectedComponentMk x
  let a : c := ⟨x,rfl⟩
  let b : c := ⟨y,c.mem_supp_of_adj_mem_supp (u := x) rfl hxy⟩
  have hn : Nontrivial (A.component c).V :=
    ⟨a,b,fun he => hxy.ne (congrArg Subtype.val he)⟩
  have hl : 1 < order (A.component c) := Fintype.one_lt_card_iff_nontrivial.mpr hn
  obtain ⟨ht,hu⟩ := h c
  exact ⟨c,similar_edge ht (by omega)⟩

theorem Matching.cubeComponent (h : Matching A) :
    ∃ (c : A.G.ConnectedComponent) (m : ℕ),
      A.mean ≤ m ∧ (A.component c).Similar (cube m) := by
  by_cases hp : 0 < A.mean
  · obtain ⟨c,hc⟩ := h.edgeComponent hp
    exact ⟨c,1,by simpa only [Nat.cast_one] using h.mean_le,
      hc.trans ((chain_singleton edge).symm.trans (chain_cube 1))⟩
  let c := A.G.connectedComponentMk (Classical.arbitrary A.V)
  obtain ⟨ht,hu⟩ := h c
  have hl : 0 < order (A.component c) := Fintype.card_pos
  rcases hu.eq_or_lt with h2|h1
  · exact ⟨c,1,by simpa only [Nat.cast_one] using h.mean_le,
      (similar_edge ht h2).trans ((chain_singleton edge).symm.trans (chain_cube 1))⟩
  exact ⟨c,0,by simpa only [Nat.cast_zero] using (not_lt.mp hp),
    (similar_unit ht (by omega)).trans (chain_cube 0)⟩

end ACPD.Mixed.Factor.Min
