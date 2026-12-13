import Supplement.Tails.Basic

/-!
# Removing edges incident with high-degree letters

We keep every vertex in each factor. The truncated product has the same
order as the original one and loses at most twice the degree tail in mean.
-/

noncomputable section
namespace ACPD.Mixed.Factor
open Finset
open scoped Classical BigOperators

private abbrev trim (A : Factor) (D : ℝ) : Factor :=
  ⟨A.V, {
    Adj x y := A.G.Adj x y ∧ A.deg x ≤ D ∧ A.deg y ≤ D
    symm.symm _ _ h := ⟨h.1.symm,h.2.2,h.2.1⟩
    loopless.irrefl _ h := h.1.ne rfl
  }⟩

private theorem mem_trim {A : Factor} {D : ℝ} {x y : A.V} :
    y ∈ (A.trim D).neighbors x ↔ y ∈ A.neighbors x ∧ A.deg x ≤ D ∧ A.deg y ≤ D := by
  simp only [neighbors,mem_filter,mem_univ,true_and]

private theorem trim_degree (A : Factor) {D : ℝ} (hD : 0 ≤ D) (x : A.V) :
    (A.trim D).deg x ≤ D := by
  by_cases hx : A.deg x ≤ D
  · refine le_trans ?_ hx
    have h : (A.trim D).neighbors x ⊆ A.neighbors x :=
      fun _ hy => (mem_trim.mp hy).1
    exact Nat.cast_le.mpr (card_le_card h)
  have he : (A.trim D).neighbors x = ∅ := by
    apply eq_empty_of_forall_notMem
    intro y hy
    exact hx (mem_trim.mp hy).2.1
  rwa [deg,he,card_empty,Nat.cast_zero]

private theorem degree_loss (A : Factor) (D : ℝ) (x : A.V) :
    A.deg x ≤ (A.trim D).deg x + (if D < A.deg x then A.deg x else 0) +
      (A.highNeighbors D x).card := by
  by_cases h : D < A.deg x
  · rw [ite_eq_left h]
    exact (le_add_of_nonneg_left ((A.trim D).deg_nonneg x)).trans
      (le_add_of_nonneg_right (Nat.cast_nonneg _))
  rw [ite_eq_right h,add_zero]
  have hs : A.neighbors x ⊆ (A.trim D).neighbors x ∪ A.highNeighbors D x := by
    intro y hy
    by_cases hy' : D < A.deg y
    · exact mem_union_right _ (mem_filter.mpr ⟨hy,hy'⟩)
    exact mem_union_left _ (mem_trim.mpr ⟨hy,not_lt.mp h,not_lt.mp hy'⟩)
  unfold deg
  exact_mod_cast (card_le_card hs).trans (card_union_le _ _)

private theorem mean_loss (A : Factor) (D : ℝ) :
    A.mean ≤ (A.trim D).mean + 2 * A.letterTail D := by
  have he := expect_le_expect (s := univ) (fun x _ => degree_loss A D x)
  rw [expect_add_distrib,expect_add_distrib,expect_highNeighbors,add_assoc,← letterTail,← two_mul] at he
  exact he

private def trimmed (L : List Factor) (D : ℝ) := L.map fun A => A.trim D

private theorem trimmed_mean (L : List Factor) (D : ℝ) :
    (chain L).mean ≤ (chain (trimmed L D)).mean + 2 * degreeTail L D := by
  unfold trimmed
  induction L with
  | nil => simp [degreeTail]
  | cons A L ih =>
    rw [List.map_cons,chain,chain,mean_box,mean_box]
    change _ ≤ _ + 2 * (A.letterTail D + degreeTail L D)
    linarith only [mean_loss A D,ih]

private def Spanning (B A : Factor) : Prop :=
  ∃ e : B.V ≃ A.V, ∀ x y, B.G.Adj x y → A.G.Adj (e x) (e y)

private theorem spanning (L : List Factor) (D : ℝ) :
    Spanning (chain (trimmed L D)) (chain L) := by
  unfold trimmed
  induction L with
  | nil => exact ⟨Equiv.refl _,fun _ _ h => h⟩
  | cons A L ih =>
    obtain ⟨e,he⟩ := ih
    refine ⟨Equiv.prodCongr (Equiv.refl A.V) e,?_⟩
    rintro ⟨x,u⟩ ⟨y,v⟩ h
    change (A.G □ (chain L).G).Adj (x,e u) (y,e v)
    rcases SimpleGraph.boxProd_adj.mp h with h|h
    · exact SimpleGraph.boxProd_adj.mpr (Or.inl ⟨h.1.1,congrArg e h.2⟩)
    exact SimpleGraph.boxProd_adj.mpr (Or.inr ⟨he _ _ h.1,h.2⟩)

private theorem frac_le_of_spanning {A B : Factor} (h : Spanning B A) :
    A.frac ≤ B.frac := by
  obtain ⟨e,he⟩ := h
  obtain ⟨S,hS,hcard⟩ := dominationNumber_spec B.G
  have hdom : IsDominatingSet A.G (S.map e.toEmbedding) := by
    apply isDominatingSet_iff.mpr
    intro z
    obtain ⟨x,rfl⟩ := e.surjective z
    obtain ⟨y,hy,h⟩ := isDominatingSet_iff.mp hS x
    exact ⟨e y,mem_map.mpr ⟨y,hy,rfl⟩,h.imp (congrArg e) (he x y)⟩
  have hle := dominationNumber_le hdom
  rw [card_map,hcard] at hle
  rw [frac,frac,Fintype.card_congr e]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hle) (by positivity)

private theorem trimmed_cap (L : List Factor) {D : ℝ} (hD : 0 ≤ D) :
    ∀ A ∈ trimmed L D, ∀ x, A.deg x ≤ D := by
  unfold trimmed
  intro B hB
  obtain ⟨A,_,hA⟩ := List.mem_map.mp hB
  subst B
  exact trim_degree A hD

private theorem trimmed_frac (L : List Factor) (D : ℝ) :
    (chain L).frac ≤ (chain (trimmed L D)).frac :=
  frac_le_of_spanning (spanning L D)

/-- Truncation can increase the cost of domination but loses little mean
when the contribution of high-degree letters is small. -/
theorem trim_product (L : List Factor) {D : ℝ} (hD : 0 ≤ D) :
    ∃ M : List Factor, (∀ A ∈ M, ∀ x, A.deg x ≤ D) ∧
      (chain L).mean ≤ (chain M).mean + 2 * degreeTail L D ∧
      (chain L).frac ≤ (chain M).frac := by
  exact ⟨trimmed L D,trimmed_cap L hD,trimmed_mean L D,trimmed_frac L D⟩

end ACPD.Mixed.Factor
