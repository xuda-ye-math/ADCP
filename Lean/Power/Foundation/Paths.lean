import ACPD.Foundation.Graph

/-! # Degrees and number of edges of a path -/

noncomputable section
namespace ACPD.Power
open Finset SimpleGraph
open scoped Classical

theorem path_edges (m : ℕ) : (pathGraph m).edgeSet.ncard = m-1 := by
  let f : Fin (m-1) → Sym2 (Fin m) :=
    fun i => s((⟨i.val, by omega⟩ : Fin m), (⟨i.val+1, by omega⟩ : Fin m))
  have hi : Function.Injective f := by
    intro i j hij
    rcases Sym2.eq_iff.mp hij with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · exact Fin.ext (congrArg (@Fin.val m) hx)
    · have ha := congrArg Fin.val hx
      have hb := congrArg Fin.val hy
      simp only at ha hb
      omega
  have he : (pathGraph m).edgeSet = Set.range f := by
    ext e
    induction e using Sym2.ind with
    | _ x y =>
      rw [mem_edgeSet, pathGraph_adj]
      constructor
      · rintro (h|h)
        · refine ⟨⟨x.val, by omega⟩, Sym2.eq_iff.mpr (Or.inl ⟨rfl, Fin.ext h⟩)⟩
        · refine ⟨⟨y.val, by omega⟩, Sym2.eq_iff.mpr (Or.inr ⟨rfl, Fin.ext h⟩)⟩
      · rintro ⟨i, hi'⟩
        rcases Sym2.eq_iff.mp hi' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr rfl
  rw [he, Set.ncard_range_of_injective hi, Nat.card_fin]

theorem path_average_degree (m : ℕ) :
    averageDegree (pathGraph m) = 2 * ((m - 1 : ℕ) : ℝ) / m := by
  simp only [averageDegree, path_edges, Fintype.card_fin]

theorem path_degree_le_two {m : ℕ} (x : Fin m) : (pathGraph m).degree x ≤ 2 := by
  rw [← card_neighborFinset_eq_degree, ← card_image_of_injective _ Fin.val_injective]
  refine le_trans (card_le_card ?_) (card_le_two (a := x.val + 1) (b := x.val - 1))
  rintro _ hy
  obtain ⟨y, hy', rfl⟩ := mem_image.mp hy
  rw [mem_neighborFinset, pathGraph_adj] at hy'
  rw [mem_insert, mem_singleton]
  omega

end ACPD.Power
