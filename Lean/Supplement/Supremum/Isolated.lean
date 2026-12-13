import Supplement.Sum.Basic
import Supplement.Sum.Components

/-!
# Removing isolated vertices from a factor

Every graph with no isolated vertex has a dominating set of size at
most half its order. Isolated letters in a product give separate copies
of the other factor. Both statements concern closed domination.
-/

noncomputable section
namespace ADCP.Mixed.Factor
open Finset
open scoped Classical BigOperators

/-- A maximal independent set and its complement both dominate. -/
theorem frac_le_half (A : Factor) (ha : ∀ x, ∃ y, A.G.Adj x y) :
    A.frac ≤ 1 / 2 := by
  let P (S : Finset A.V) := ∀ x ∈ S, ∀ y ∈ S, ¬ A.G.Adj x y
  obtain ⟨S,_,hm⟩ := Finite.exists_le_maximal (p := P) (a := ∅) (by simp [P])
  have hS : IsDominatingSet A.G S := by
    rw [isDominatingSet_iff]
    intro x
    by_contra hn
    have h : P (insert x S) := by
      intro u hu v hv
      rcases mem_insert.mp hu with rfl | hu' <;> rcases mem_insert.mp hv with rfl | hv'
      · exact fun h => h.ne rfl
      · exact fun h => hn ⟨v,hv',Or.inr h⟩
      · exact fun h => hn ⟨u,hu',Or.inr h.symm⟩
      · exact hm.1 u hu' v hv'
    exact hn ⟨x,hm.2 h (subset_insert x S) (mem_insert_self ..),Or.inl rfl⟩
  have hT : IsDominatingSet A.G Sᶜ := by
    rw [isDominatingSet_iff]
    intro x
    by_cases hx : x ∈ S
    · obtain ⟨y,hxy⟩ := ha x
      exact ⟨y, mem_compl.mpr (fun hy => hm.1 x hx y hy hxy), Or.inr hxy⟩
    · exact ⟨x, mem_compl.mpr hx, Or.inl rfl⟩
  have h : 2 * dominationNumber A.G ≤ Fintype.card A.V := by
    rw [two_mul]
    refine (Nat.add_le_add (dominationNumber_le hS) (dominationNumber_le hT)).trans_eq ?_
    rw [card_compl, Nat.add_sub_of_le (card_le_univ _)]
  rw [frac, div_le_div_iff₀ (by positivity) (by norm_num), mul_comm, one_mul]
  exact_mod_cast h

/-- Taking a box product with an edgeless graph preserves the fraction. -/
theorem frac_box_edgeless (W A : Factor) (h : ∀ x y, ¬ A.G.Adj x y) :
    (W.box A).frac = W.frac := by
  have he : dominationNumber (W.box A).G = ∑ _ : A.V, dominationNumber W.G := by
    refine domination_parts (W.box A) (fun _ : A.V => W) Prod.snd
      (fun i x => (x,i)) ?_ (fun _ _ => rfl) ?_ ?_ ?_
    · exact fun _ _ _ e => (Prod.mk.inj e).1
    · rintro _ ⟨w,i⟩ rfl
      exact ⟨w,rfl⟩
    · exact fun _ _ _ => SimpleGraph.boxProd_adj_left
    · intro x y hxy
      rcases SimpleGraph.boxProd_adj.mp hxy with hx | hx
      · exact hx.2
      · exact (h _ _ hx.1).elim
  rw [frac, he, sum_const, card_univ, smul_eq_mul, card_box, Nat.cast_mul, Nat.cast_mul,
    mul_comm (Fintype.card W.V : ℝ), mul_div_mul_left _ _ (by positivity)]
  rfl

/-- For a positive-mean factor, remove all isolated vertices at once.
The remaining proportion and factor work for every product partner. -/
theorem exists_active_part (A : Factor) (hpos : 0 < A.mean) :
    ∃ (X : Factor) (a : ℝ), (∀ x, ∃ y, X.G.Adj x y) ∧ 0 < a ∧
      ∀ W : Factor, (W.box A).frac = (1-a)*W.frac + a*(W.box X).frac := by
  let P (x : A.V) := ∃ y, A.G.Adj x y
  by_cases hall : ∀ x, P x
  · exact ⟨A,1,hall,one_pos,fun W => by simp⟩
  have hne : ∃ x, P x := by
    by_contra! h
    apply hpos.not_ge
    refine mean_le_of_deg_le fun x => ?_
    have he : A.neighbors x = ∅ := by
      ext y
      exact iff_of_false (fun hy => h x ⟨y,(mem_filter.mp hy).2⟩) (notMem_empty _)
    simp [deg,he]
  let _ : Nonempty {x // P x} := by
    obtain ⟨x,hx⟩ := hne
    exact ⟨⟨x,hx⟩⟩
  let _ : Nonempty {x // ¬ P x} := by
    obtain ⟨x,hx⟩ := not_forall.mp hall
    exact ⟨⟨x,hx⟩⟩
  let X := ofGraph (V := {x // P x}) (A.G.induce {x | P x})
  let I := ofGraph (⊥ : SimpleGraph {x // ¬ P x})
  have hX : ∀ x, ∃ y, X.G.Adj x y := by
    rintro ⟨x,hx⟩
    obtain ⟨y,hxy⟩ := hx
    exact ⟨⟨y,x,hxy.symm⟩,hxy⟩
  have hI : ∀ x y, ¬ I.G.Adj x y := fun _ _ h => h
  have he : (X.disj I).Similar A := by
    refine ⟨⟨Equiv.sumCompl P, ?_⟩⟩
    rintro (⟨x,hx⟩ | ⟨x,hx⟩) (⟨y,hy⟩ | ⟨y,hy⟩)
    · exact Iff.rfl
    · exact iff_of_false (fun h => hy ⟨x,h.symm⟩) (by simp [disj, ofGraph])
    · exact iff_of_false (fun h => hx ⟨y,h⟩) (by simp [disj, ofGraph])
    · exact iff_of_false (fun h => hx ⟨y,h⟩) (fun h => h)
  refine ⟨X, 1-X.rightShare I, hX, ?_, ?_⟩
  · rw [sub_pos, rightShare, div_lt_iff₀ (by positivity), one_mul]
    exact lt_add_of_pos_left _ (by positivity)
  · intro W
    rw [← ((Similar.refl W).box he).frac, frac_box_disj, frac_box_edgeless W I hI]
    ring

end ADCP.Mixed.Factor
