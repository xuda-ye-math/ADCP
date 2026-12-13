import Supplement.Bridge.Path.Colors

/-!
# A quantitative cover for a power of a path

Choose a color class no larger than the average. It covers all words
without endpoint letters. Add every boundary word to cover the rest.
-/

noncomputable section
namespace ACPD.Mixed.Bridge
open Finset PathCover
open scoped Classical

private theorem small_color_class {α : Type} [Fintype α] [Nonempty α]
    {n : ℕ} (f : α → ZMod (2*n+1)) :
    ∃ c, ((univ.filter fun x => f x = c).card : ℝ) / Fintype.card α ≤
      1 / (2*(n:ℝ)+1) := by
  let b := (Fintype.card α : ℝ) / (2*(n:ℝ)+1)
  have h : ((univ : Finset α).card : ℝ) ≤ (univ : Finset (ZMod (2*n+1))).card • b := by
    rw [card_univ,card_univ,ZMod.card,nsmul_eq_mul,Nat.cast_add,Nat.cast_mul,
      Nat.cast_ofNat,Nat.cast_one]
    unfold b
    rw [mul_div_cancel₀ _ (by positivity)]
  obtain ⟨c,_,hc⟩ := exists_card_fiber_le_of_card_le_nsmul (f := f) univ_nonempty h
  refine ⟨c,?_⟩
  rw [div_le_iff₀ (by positivity),one_div,inv_mul_eq_div]
  exact hc

/-- A uniform upper bound for the fraction of vertices required to
dominate the n-fold Cartesian power of a path on m vertices. -/
theorem path_upper (m : ℕ) [NeZero m] (hm : 2 ≤ m) (n : ℕ) :
    (words (path m) n).frac ≤ 1 / (2*(n:ℝ)+1) + 2*(n:ℝ)/m := by
  obtain ⟨c,hc⟩ := small_color_class (color (m := m) (n := n))
  let S := univ.filter fun x : Power.Vec (Fin m) n => color x = c
  let T := (interior m n)ᶜ
  have hdom : IsDominatingSet (words (path m) n).G (S ∪ T) := by
    apply isDominatingSet_iff.mpr
    intro x
    by_cases hx : x ∈ interior m n
    · obtain ⟨y,hy,he⟩ := reach_color hx c
      exact ⟨y,mem_union_left _ (mem_filter.mpr ⟨mem_univ _,he⟩), hy⟩
    exact ⟨x,mem_union_right _ (mem_compl.mpr hx),Or.inl rfl⟩
  have hle := (dominationNumber_le hdom).trans (card_union_le S T)
  calc
    _ ≤ ((S.card + T.card : ℕ) : ℝ) / Fintype.card (Power.Vec (Fin m) n) :=
      div_le_div_of_nonneg_right (Nat.cast_le.mpr hle) (Nat.cast_nonneg _)
    _ ≤ _ := by
      rw [Nat.cast_add,add_div]
      exact add_le_add hc (boundary_bound m n hm)

end ACPD.Mixed.Bridge
