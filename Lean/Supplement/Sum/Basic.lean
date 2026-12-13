import Mixed.Product.Moments

/-!
# Disjoint unions of factors

No edge joins the two summands. Domination numbers add, and the degree
moments and dominating fractions are averages weighted by vertex counts.
These weights are unchanged after taking a box product with a fixed factor.
-/

noncomputable section
namespace ACPD.Mixed.Factor
open Finset
open scoped Classical BigOperators

/-- Disjoint union of two nonempty factors. -/
def disj (A B : Factor) : Factor := ofGraph (A.G ⊕g B.G)

/-- Fraction of the vertices in the second summand. -/
def rightShare (A B : Factor) : ℝ :=
  Fintype.card B.V / ((Fintype.card A.V : ℝ) + Fintype.card B.V)

theorem card_disj (A B : Factor) :
    Fintype.card (A.disj B).V = Fintype.card A.V + Fintype.card B.V :=
  Fintype.card_sum

theorem deg_disj_inl (A B : Factor) (x : A.V) :
    (A.disj B).deg (.inl x) = A.deg x := by
  have h : (A.disj B).neighbors (.inl x) =
      (A.neighbors x).disjSum (∅ : Finset B.V) := by
    change (univ.filter ((A.G ⊕g B.G).Adj (.inl x))) = _
    ext (y | y) <;> simp only [mem_filter, mem_univ, true_and, inl_mem_disjSum,
      inr_mem_disjSum, notMem_empty, neighbors] <;> simp
  have hc : ((A.disj B).neighbors (.inl x)).card = (A.neighbors x).card := by
    refine (congrArg Finset.card h).trans ?_
    change ((A.neighbors x).disjSum (∅ : Finset B.V)).card = _
    rw [card_disjSum, card_empty, add_zero]
  exact congrArg Nat.cast hc

theorem deg_disj_inr (A B : Factor) (x : B.V) :
    (A.disj B).deg (.inr x) = B.deg x := by
  have h : (A.disj B).neighbors (.inr x) =
      (∅ : Finset A.V).disjSum (B.neighbors x) := by
    change (univ.filter ((A.G ⊕g B.G).Adj (.inr x))) = _
    ext (y | y) <;> simp only [mem_filter, mem_univ, true_and, inl_mem_disjSum,
      inr_mem_disjSum, notMem_empty, neighbors] <;> simp
  have hc : ((A.disj B).neighbors (.inr x)).card = (B.neighbors x).card := by
    refine (congrArg Finset.card h).trans ?_
    change ((∅ : Finset A.V).disjSum (B.neighbors x)).card = _
    rw [card_disjSum, card_empty, zero_add]
  exact congrArg Nat.cast hc

private theorem weighted (A B : Factor) (x y : ℝ) :
    (x+y) / ((Fintype.card A.V : ℝ) + Fintype.card B.V) =
      (1 - A.rightShare B) * (x / Fintype.card A.V) +
        A.rightShare B * (y / Fintype.card B.V) := by
  unfold rightShare
  field_simp
  ring

theorem expect_deg_disj (A B : Factor) (f : ℝ → ℝ) :
    (𝔼 x, f ((A.disj B).deg x)) =
      (1 - A.rightShare B) * (𝔼 x, f (A.deg x)) +
        A.rightShare B * (𝔼 x, f (B.deg x)) := by
  simp only [Fintype.expect_eq_sum_div_card, card_disj, Nat.cast_add]
  rw [← weighted]
  congr 1
  change (∑ x : A.V ⊕ B.V, f ((A.disj B).deg x)) = _
  rw [Fintype.sum_sum_type]
  simp only [deg_disj_inl, deg_disj_inr]

theorem mean_disj (A B : Factor) :
    (A.disj B).mean = (1 - A.rightShare B) * A.mean + A.rightShare B * B.mean :=
  expect_deg_disj A B id

theorem second_disj (A B : Factor) :
    (A.disj B).second = (1 - A.rightShare B) * A.second + A.rightShare B * B.second :=
  expect_deg_disj A B (· ^ 2)

/-- A dominating set restricts to a dominating set on each summand. -/
theorem domination_disj (A B : Factor) :
    dominationNumber (A.disj B).G = dominationNumber A.G + dominationNumber B.G := by
  change dominationNumber (A.G ⊕g B.G) = _
  apply le_antisymm
  · obtain ⟨S,hS,hs⟩ := dominationNumber_spec A.G
    obtain ⟨T,hT,ht⟩ := dominationNumber_spec B.G
    rw [← hs, ← ht, ← card_disjSum]
    apply dominationNumber_le
    rw [isDominatingSet_iff] at hS hT ⊢
    rintro (x|x)
    · obtain ⟨y,hy,hxy⟩ := hS x
      exact ⟨.inl y, inl_mem_disjSum.mpr hy,
        hxy.imp (congrArg Sum.inl) SimpleGraph.sum_adj_inl.mpr⟩
    · obtain ⟨y,hy,hxy⟩ := hT x
      exact ⟨.inr y, inr_mem_disjSum.mpr hy,
        hxy.imp (congrArg Sum.inr) SimpleGraph.sum_adj_inr.mpr⟩
  · obtain ⟨S,hS,hs⟩ := dominationNumber_spec (A.G ⊕g B.G)
    rw [isDominatingSet_iff] at hS
    rw [← hs, ← card_toLeft_add_card_toRight]
    apply Nat.add_le_add <;> apply dominationNumber_le <;> rw [isDominatingSet_iff]
    · intro x
      obtain ⟨y,hy,hxy⟩ := hS (.inl x)
      cases y with
      | inl y => exact ⟨y, mem_toLeft.mpr hy, by simpa using hxy⟩
      | inr y => simp at hxy
    · intro x
      obtain ⟨y,hy,hxy⟩ := hS (.inr x)
      cases y with
      | inl y => simp at hxy
      | inr y => exact ⟨y, mem_toRight.mpr hy, by simpa using hxy⟩

theorem frac_disj (A B : Factor) :
    (A.disj B).frac = (1 - A.rightShare B) * A.frac + A.rightShare B * B.frac := by
  rw [frac, domination_disj, card_disj, Nat.cast_add, Nat.cast_add]
  exact weighted A B _ _

theorem rightShare_box (W A B : Factor) :
    (W.box A).rightShare (W.box B) = A.rightShare B := by
  simp only [rightShare, card_box, Nat.cast_mul]
  rw [← mul_add, mul_div_mul_left _ _ (by positivity)]

theorem frac_box_disj (W A B : Factor) :
    (W.box (A.disj B)).frac = (1 - A.rightShare B) * (W.box A).frac +
      A.rightShare B * (W.box B).frac := by
  have h : (W.box (A.disj B)).Similar ((W.box A).disj (W.box B)) :=
    ⟨SimpleGraph.Iso.boxProdSumDistrib W.G A.G B.G⟩
  rw [h.frac, frac_disj, rightShare_box]

end ACPD.Mixed.Factor
