import Mixed.Examples.StarRows

/-!
# A cover using star centers and matchings

In each active row use every word whose star letter is the center.
For each letter on an inactive row, place a minimum dominating set of
the remaining product on that copy. The remaining factors are matchings
with exactly the mean left over from the star factor.
-/

noncomputable section
namespace ACPD.Mixed.Star
open Finset Factor
open scoped Classical BigOperators

variable {b : ℕ} [NeZero b]

theorem cover_rows (S : Finset (Fin b)) (d : ℕ) (B : Factor) :
    ((rows S d).box B).frac ≤ (S.card : ℝ) / b / (d+1) + (1 - (S.card : ℝ) / b) * B.frac := by
  obtain ⟨R,hR,hr⟩ := dominationNumber_spec B.G
  rw [isDominatingSet_iff] at hR
  let C := S ×ˢ ({0} : Finset (Fin (d+1)))
  let T := Sᶜ ×ˢ (univ : Finset (Fin (d+1)))
  let U := C ×ˢ (univ : Finset B.V) ∪ T ×ˢ R
  have hU : IsDominatingSet ((rows S d).box B).G U := by
    apply isDominatingSet_iff.mpr
    rintro ⟨⟨i,k⟩,x⟩
    by_cases hi : i ∈ S
    · have hc : (i,0) ∈ C := mem_product.mpr ⟨hi, mem_singleton_self _⟩
      have hv : ((i,0),x) ∈ U := mem_union_left _ (mem_product.mpr ⟨hc, mem_univ _⟩)
      refine ⟨((i,0),x),hv,?_⟩
      by_cases hk : k = 0
      · subst k
        exact Or.inl rfl
      · exact Or.inr (SimpleGraph.boxProd_adj_left.mpr ⟨hi,rfl,Or.inr ⟨hk,rfl⟩⟩)
    · obtain ⟨y,hy,hxy⟩ := hR x
      have ht : (i,k) ∈ T := mem_product.mpr ⟨mem_compl.mpr hi, mem_univ _⟩
      have hv : ((i,k),y) ∈ U := mem_union_right _ (mem_product.mpr ⟨ht, hy⟩)
      refine ⟨((i,k),y),hv,?_⟩
      exact hxy.imp (congrArg (Prod.mk (i,k))) SimpleGraph.boxProd_adj_right.mpr
  have hc : dominationNumber ((rows S d).box B).G ≤
      S.card * Fintype.card B.V + Sᶜ.card * (d+1) * dominationNumber B.G := by
    refine (dominationNumber_le hU).trans (show U.card ≤ _ from ?_)
    refine (card_union_le _ _).trans_eq ?_
    simp only [C,T,card_product,card_singleton,mul_one,card_univ,Fintype.card_fin,hr]
  have hn : Fintype.card (rows S d).V = b * (d+1) := by
    change Fintype.card (Fin b × Fin (d+1)) = _
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  have hb : 0 < b := Nat.pos_of_ne_zero (NeZero.ne b)
  rw [frac, card_box, hn]
  refine (div_le_div_of_nonneg_right (Nat.cast_le.mpr hc) (by positivity)).trans_eq ?_
  have hsb : S.card ≤ b := by simpa only [Fintype.card_fin] using card_le_univ S
  simp only [frac, card_compl, Nat.cast_add, Nat.cast_mul, Nat.cast_sub hsb,
    Nat.cast_one, Fintype.card_fin]
  field_simp

/-- Parameters `u` and `d` control the fraction of active rows and
the number of leaves per active row. -/
theorem factor {u : ℝ} (hu : RationalRate u) (hu1 : u ≤ 1) (d : ℕ) :
    ∃ A : Factor, A.mean = u * (2 * d / (d+1)) ∧ A.second = u * d ∧
      ∀ B : Factor, (A.box B).frac ≤ u / (d+1) + (1-u) * B.frac := by
  obtain ⟨a,b,hb,rfl⟩ := hu
  rw [div_le_iff₀ (by positivity), one_mul] at hu1
  let _ : NeZero b := ⟨hb.ne'⟩
  let S := (univ : Finset (Fin a)).map (Fin.castLEEmb (Nat.cast_le.mp hu1))
  have hS : S.card = a := by simp [S]
  refine ⟨rows S d, ?_, ?_, ?_⟩
  · rw [mean_rows, hS]
  · rw [second_rows, hS]
  · intro B
    simpa only [hS] using cover_rows S d B

/-- The matching factors fill the remaining rational mean exactly.
Their energy is at most their mean. -/
theorem product {μ u : ℝ} (hμ : RationalRate μ) (hμ2 : 2 ≤ μ)
    (hu : RationalRate u) (hu1 : u ≤ 1) (d : ℕ) :
    ∃ (A : Factor) (L : List Factor), (chain (A :: L)).mean = μ ∧
      energy (A :: L) ≤ μ + u * d ∧ μ - 2 ≤ (chain L).mean ∧
      (∀ B ∈ L, ∀ x, B.deg x ≤ 1) ∧
      (chain (A :: L)).frac ≤ u / (d+1) + (1-u) * (chain L).frac := by
  obtain ⟨A,hm,he,hc⟩ := factor hu hu1 d
  have hrat : RationalRate A.mean := by
    rw [hm]
    exact hu.mul ⟨2*d,d+1,Nat.succ_pos _,by push_cast; rfl⟩
  have ha : A.mean ≤ 2 := by
    rw [hm]
    refine (mul_le_of_le_one_left (by positivity) hu1).trans ?_
    rw [div_le_iff₀ (by positivity)]
    linarith
  obtain ⟨L,hL,hd⟩ := matching_product (hμ.sub hrat (ha.trans hμ2))
  refine ⟨A,L,?_,?_,?_,hd,hc _⟩
  · rw [chain, mean_box, hL, add_sub_cancel]
  · change A.second + energy L ≤ _
    rw [he]
    linarith only [energy_le_of_deg_le hd, hL, A.mean_nonneg]
  · linarith only [hL,ha]

end ACPD.Mixed.Star
