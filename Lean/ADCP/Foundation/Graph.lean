import Mathlib

/-! # Closed domination and the Cartesian power of a simple graph -/

noncomputable section
namespace ADCP
open scoped BigOperators

/-- The vertex type for the Cartesian power, with a singleton in dimension zero. -/
def BoxVertex (V : Type) : ℕ → Type
  | 0 => Unit
  | n + 1 => V × BoxVertex V n

instance {V : Type} [Finite V] (n : ℕ) : Finite (BoxVertex V n) := by
  induction n with
  | zero => exact inferInstanceAs (Finite Unit)
  | succ n ih => exact inferInstanceAs (Finite (V × BoxVertex V n))

/-- The zero-fold product has one vertex. Each successor takes one box product. -/
def boxPower {V : Type} (G : SimpleGraph V) : (n : ℕ) → SimpleGraph (BoxVertex V n)
  | 0 => ⊥
  | n + 1 => G □ boxPower G n

section Domination

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- The closed neighborhoods of the selected vertices cover the graph. -/
def IsDominatingSet (G : SimpleGraph V) (S : Finset V) : Prop :=
  (⋃ y ∈ S, insert y (G.neighborSet y)) = Set.univ

theorem isDominatingSet_iff {S : Finset V} :
    IsDominatingSet G S ↔ ∀ x, ∃ y ∈ S, x = y ∨ G.Adj x y := by
  simp only [IsDominatingSet, Set.iUnion₂_eq_univ_iff, Set.mem_insert_iff,
    SimpleGraph.mem_neighborSet, SimpleGraph.adj_comm, exists_prop]

theorem IsDominatingSet.map {S : Finset V} (hS : IsDominatingSet G S) (e : G ≃g H) :
    IsDominatingSet H (S.map e.toEquiv.toEmbedding) := by
  rw [isDominatingSet_iff] at hS ⊢
  intro z
  obtain ⟨x, rfl⟩ := e.surjective z
  obtain ⟨y, hy, h⟩ := hS x
  exact ⟨e y, Finset.mem_map.mpr ⟨y, hy, rfl⟩, h.imp (congrArg e) e.map_adj_iff.mpr⟩

/-- The minimum cardinality of a dominating set of a finite simple graph. -/
def dominationNumber [Finite V] (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | ∃ S : Finset V, IsDominatingSet G S ∧ S.card = k}

theorem dominationNumber_spec [Finite V] (G : SimpleGraph V) :
    ∃ S : Finset V, IsDominatingSet G S ∧ S.card = dominationNumber G := by
  let := Fintype.ofFinite V
  apply Nat.sInf_mem (s := {k : ℕ | ∃ S : Finset V, IsDominatingSet G S ∧ S.card = k})
  exact ⟨_, Finset.univ, isDominatingSet_iff.mpr fun x =>
    ⟨x, Finset.mem_univ _, Or.inl rfl⟩, rfl⟩

theorem dominationNumber_le [Finite V] {S : Finset V} (hS : IsDominatingSet G S) :
    dominationNumber G ≤ S.card :=
  Nat.sInf_le ⟨S, hS, rfl⟩

theorem dominationNumber_eq_of_iso [Finite V] [Finite W] (e : G ≃g H) :
    dominationNumber G = dominationNumber H := by
  obtain ⟨S, hS, hs⟩ := dominationNumber_spec G
  obtain ⟨T, hT, ht⟩ := dominationNumber_spec H
  apply le_antisymm
  · simpa only [Finset.card_map, ht] using dominationNumber_le (hT.map e.symm)
  · simpa only [Finset.card_map, hs] using dominationNumber_le (hS.map e)

end Domination

variable {V : Type} [Fintype V]

/-- The sum of degrees divided by the number of vertices. -/
def averageDegree (G : SimpleGraph V) : ℝ :=
  2 * (G.edgeSet.ncard : ℝ) / Fintype.card V

/-- The normalized domination density `D(G^{□ n}) = (1 + n d̄(G)) γ(G^{□ n}) / |V(G)|^n`
of the Cartesian power `G^{□ n}` (Section 1, eq. (1.1) (`eq:density`);
Section 6.2, eq. (6.11) (`eq:adcp`)). -/
def normalizedDominationDensity (G : SimpleGraph V) (n : ℕ) : ℝ :=
  (1 + n * averageDegree G) * dominationNumber (boxPower G n) / (Fintype.card V : ℝ)^n

theorem averageDegree_eq_mean (G : SimpleGraph V) [DecidableRel G.Adj] :
    averageDegree G = 𝔼 v : V, (G.degree v : ℝ) := by
  rw [averageDegree, Fintype.expect_eq_sum_div_card, ← Nat.cast_sum,
    G.sum_degrees_eq_twice_card_edges, SimpleGraph.edgeFinset_card,
    ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, Nat.cast_mul, Nat.cast_ofNat]

end ADCP
