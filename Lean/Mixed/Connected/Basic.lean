import Mixed.Product.Basic

/-!
# Connected domination and a Cartesian product bound

A connected dominating set is a dominating set whose induced graph is
connected. Following Griggs’s construction for hypercubes, take every
H-fiber over a minimum dominating set of G and one full G-layer joining
all those fibers. This works for arbitrary connected factors G and H.
-/

noncomputable section
namespace ACPD.Mixed
open Finset
open scoped Classical BigOperators

variable {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}

def IsConnectedDominatingSet (G : SimpleGraph V) (S : Finset V) : Prop :=
  IsDominatingSet G S ∧ (G.induce (S : Set V)).Connected

/-- Minimum cardinality of a connected dominating set. The minimum is
attained for every finite connected graph. For a disconnected graph the
set of candidate sizes is empty, so the natural-number infimum is zero. -/
def connectedDominationNumber [Finite V] (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | ∃ S : Finset V, IsConnectedDominatingSet G S ∧ S.card = k}

theorem IsConnectedDominatingSet.univ [Fintype V] (hG : G.Connected) :
    IsConnectedDominatingSet G univ := by
  refine ⟨isDominatingSet_iff.mpr fun x => ⟨x, mem_univ _, Or.inl rfl⟩, ?_⟩
  let f : G →g G.induce (↑(Finset.univ : Finset V)) := {
    toFun := fun x => ⟨x, mem_univ _⟩
    map_rel' := fun h => h
  }
  exact hG.map f fun x => ⟨x.val, Subtype.ext rfl⟩

theorem IsConnectedDominatingSet.map {S : Finset V} (hS : IsConnectedDominatingSet G S)
    (e : G ≃g H) : IsConnectedDominatingSet H (S.map e.toEquiv.toEmbedding) := by
  refine ⟨hS.1.map e, ?_⟩
  let f : G.induce (S : Set V) →g H.induce (↑(S.map e.toEquiv.toEmbedding)) := {
    toFun := fun x => ⟨e x, mem_map.mpr ⟨x, x.property, rfl⟩⟩
    map_rel' := fun h => e.map_adj_iff.mpr h
  }
  refine hS.2.map f ?_
  rintro ⟨y, hy⟩
  obtain ⟨x, hx, rfl⟩ := mem_map.mp hy
  exact ⟨⟨x,hx⟩, Subtype.ext rfl⟩

theorem connectedDominationNumber_spec [Finite V] (hG : G.Connected) :
    ∃ S, IsConnectedDominatingSet G S ∧ S.card = connectedDominationNumber G := by
  let _ := Fintype.ofFinite V
  apply Nat.sInf_mem (s := {k : ℕ | ∃ S, IsConnectedDominatingSet G S ∧ S.card = k})
  exact ⟨_, univ, IsConnectedDominatingSet.univ hG, rfl⟩

theorem connectedDominationNumber_le [Finite V] {S : Finset V}
    (hS : IsConnectedDominatingSet G S) : connectedDominationNumber G ≤ S.card :=
  Nat.sInf_le ⟨S, hS, rfl⟩

theorem dominationNumber_le_connected [Finite V] (hG : G.Connected) :
    dominationNumber G ≤ connectedDominationNumber G := by
  obtain ⟨S, hS, hs⟩ := connectedDominationNumber_spec hG
  exact (dominationNumber_le hS.1).trans_eq hs

theorem connectedDominationNumber_eq_of_iso [Finite V] [Finite W] (e : G ≃g H) :
    connectedDominationNumber G = connectedDominationNumber H := by
  unfold connectedDominationNumber
  congr 1
  ext k
  constructor <;> rintro ⟨S, hS, rfl⟩
  · exact ⟨_, hS.map e, card_map _⟩
  · exact ⟨_, hS.map e.symm, card_map _⟩

variable [Fintype V] [Fintype W]

/-- Every selected vertex can reach the joining layer within its own
fiber. The layer itself is a copy of G. -/
theorem connected_domination_box (hG : G.Connected) (hH : H.Connected)
    {D : Finset V} (hD : IsDominatingSet G D) (z : W) :
    IsConnectedDominatingSet (G □ H) (D ×ˢ univ ∪ univ ×ˢ {z}) := by
  let S := D ×ˢ (univ : Finset W) ∪ univ ×ˢ {z}
  have hf (x : V) (hx : x ∈ D) (y : W) : (x,y) ∈ S :=
    mem_union_left _ (mem_product.mpr ⟨hx, mem_univ _⟩)
  constructor
  · rw [isDominatingSet_iff]
    rintro ⟨x,y⟩
    obtain ⟨a, ha, hxa⟩ := isDominatingSet_iff.mp hD x
    exact ⟨(a,y), hf _ ha y, hxa.imp (congrArg (fun v => (v,y))) SimpleGraph.boxProd_adj_left.mpr⟩
  let F := (G □ H).induce (S : Set (V × W))
  let layer : G →g F := {
    toFun := fun x => ⟨(x,z), mem_union_right _ (mem_product.mpr ⟨mem_univ _, mem_singleton_self _⟩)⟩
    map_rel' := fun h => SimpleGraph.boxProd_adj_left.mpr h
  }
  let fiber (x : V) (hx : x ∈ D) : H →g F := {
    toFun := fun y => ⟨(x,y), hf x hx y⟩
    map_rel' := fun h => SimpleGraph.boxProd_adj_right.mpr h
  }
  obtain ⟨x₀⟩ := hG.nonempty
  refine (SimpleGraph.connected_iff_exists_forall_reachable F).mpr ⟨layer x₀, ?_⟩
  rintro ⟨⟨x,y⟩, hxy⟩
  have hl := (hG x₀ x).map layer
  rcases mem_union.mp hxy with hxy | hxy
  · have hx : x ∈ D := (mem_product.mp hxy).1
    exact hl.trans ((hH z y).map (fiber x hx))
  · have hy : y = z := mem_singleton.mp (mem_product.mp hxy).2
    subst y
    exact hl

/-- The extra layer costs only one copy of the first factor. -/
theorem connectedDominationNumber_box_le (hG : G.Connected) (hH : H.Connected) :
    connectedDominationNumber (G □ H) ≤
      dominationNumber G * Fintype.card W + Fintype.card V := by
  obtain ⟨D, hD, hd⟩ := dominationNumber_spec G
  obtain ⟨z⟩ := hH.nonempty
  refine (connectedDominationNumber_le (connected_domination_box hG hH hD z)).trans
    ((card_union_le _ _).trans_eq ?_)
  rw [card_product, card_product, hd, card_univ, card_univ, card_singleton, mul_one]

end ACPD.Mixed
