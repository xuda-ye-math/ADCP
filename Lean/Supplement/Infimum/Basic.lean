import Mixed.Product.Powers
import Mixed.Reserve.RepairCore
import Mixed.Labels.Rate

/-!
# Basic facts about a minimum cover of a box product

The projection of a dominating set to one of the factors is a dominating set
there. The case of equality in this bound will be used component by component.
-/

noncomputable section
namespace ADCP.Mixed.Factor.Min
open Finset
open scoped Classical BigOperators

/-- The integral domination number before normalization. -/
abbrev gamma (A : Factor) := dominationNumber A.G

theorem gamma_pos (A : Factor) : 0 < gamma A := by
  obtain ⟨S,hS,hcard⟩ := dominationNumber_spec A.G
  obtain ⟨y,hy,_⟩ := isDominatingSet_iff.mp hS (Classical.arbitrary A.V)
  exact (card_pos.mpr (show S.Nonempty from ⟨y,hy⟩)).trans_eq hcard

theorem frac_pos (A : Factor) : 0 < A.frac :=
  div_pos (Nat.cast_pos.mpr (gamma_pos A)) (by positivity)

theorem gamma_congr {A B : Factor} (h : A.Similar B) : gamma A = gamma B :=
  dominationNumber_eq_of_iso h.some

theorem mean_rat (A : Factor) : RationalRate A.mean := by
  refine ⟨2*A.G.edgeSet.ncard, Fintype.card A.V, Fintype.card_pos, ?_⟩
  rw [mean_eq_average, averageDegree, Nat.cast_mul, Nat.cast_ofNat]

theorem exists_edge_of_mean_pos {A : Factor} (h : 0 < A.mean) :
    ∃ x y : A.V, A.G.Adj x y := by
  by_contra! h'
  have hz : ∀ x, A.deg x ≤ 0 := by
    intro x
    simp [deg, neighbors, h']
  exact (not_le.mpr h) (mean_le_of_deg_le hz)

theorem gamma_lt_card {A : Factor} (h : 0 < A.mean) : gamma A < Fintype.card A.V := by
  obtain ⟨x,y,hxy⟩ := exists_edge_of_mean_pos h
  have hdom : IsDominatingSet A.G (univ.erase x) := by
    apply isDominatingSet_iff.mpr
    intro v
    by_cases hv : v = x
    · subst v
      exact ⟨y, mem_erase.mpr ⟨hxy.ne.symm, mem_univ _⟩, Or.inr hxy⟩
    exact ⟨v, mem_erase.mpr ⟨hv, mem_univ _⟩, Or.inl rfl⟩
  exact (dominationNumber_le hdom).trans_lt (by
    rw [← card_univ]
    exact card_erase_lt_of_mem (mem_univ _))

variable {W T : Factor}

theorem proj_dominates {S : Finset (W.V × T.V)}
    (h : IsDominatingSet (W.box T).G S) :
    IsDominatingSet W.G (S.image Prod.fst) := by
  apply isDominatingSet_iff.mpr
  intro x
  obtain ⟨⟨w,t⟩,hwt,he⟩ := isDominatingSet_iff.mp h (x,Classical.arbitrary T.V)
  refine ⟨w, mem_image.mpr ⟨(w,t),hwt,rfl⟩, ?_⟩
  rcases he with he|he
  · exact Or.inl (Prod.mk.inj he).1
  rcases SimpleGraph.boxProd_adj.mp he with h'|h'
  · exact Or.inr h'.1
  · exact Or.inl h'.2

theorem gamma_le_box (W T : Factor) : gamma W ≤ gamma (W.box T) := by
  obtain ⟨S,hS,hcard⟩ := dominationNumber_spec (W.box T).G
  exact (dominationNumber_le (proj_dominates hS)).trans (card_image_le.trans_eq hcard)

end ADCP.Mixed.Factor.Min
