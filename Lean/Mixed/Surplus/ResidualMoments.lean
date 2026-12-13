import Mixed.Surplus.ResidualMass

/-!
# Degree moments after deleting a set of letters

Deleting U loses the degrees on U and the edges from the complement
to U. Reversing those edges bounds both losses by the degree sum on U.
-/

noncomputable section
namespace ACPD.Mixed.Factor.Residual
open Finset
open scoped Classical BigOperators

variable (A : Factor) (T : Finset A.V)

private def inside (x : A.V) : ℝ := (T.filter (A.G.Adj x)).card

private theorem inside_le (x : A.V) : inside A T x ≤ A.deg x :=
  Nat.cast_le.mpr (card_le_card (filter_subset_filter _ (subset_univ _)))

private theorem inside_add_compl (x : A.V) :
    inside A T x + inside A Tᶜ x = A.deg x := by
  unfold inside deg neighbors
  simp only [card_filter, ← Nat.cast_add, sum_add_sum_compl]

private theorem inside_swap (U : Finset A.V) :
    (∑ x ∈ T, inside A U x) = ∑ y ∈ U, inside A T y := by
  simp only [inside, card_filter, Nat.cast_sum]
  rw [sum_comm]
  exact sum_congr rfl fun y _ => sum_congr rfl fun x _ =>
    congrArg Nat.cast (if_congr (A.G.adj_comm x y) rfl rfl)

private theorem lost_degree (U : Finset A.V) :
    (∑ x, A.deg x) ≤ (∑ x ∈ Uᶜ, inside A Uᶜ x) + 2 * ∑ x ∈ U, A.deg x := by
  have hcross : (∑ x ∈ Uᶜ, inside A U x) ≤ ∑ y ∈ U, A.deg y := by
    rw [inside_swap]
    exact sum_le_sum fun y _ => inside_le A _ y
  have hd : (∑ x ∈ Uᶜ, inside A U x) + (∑ x ∈ Uᶜ, inside A Uᶜ x) = ∑ x ∈ Uᶜ, A.deg x := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun x _ => inside_add_compl A U x
  linarith only [hcross, hd, sum_add_sum_compl U A.deg]

variable [Nonempty ↥T]

def induced : Factor := ofGraph (V := ↥T) (A.G.induce (T : Set A.V))

private lemma deg_induced (x : T) : (induced A T).deg x = inside A T x := by
  unfold deg inside
  congr 1
  change ((univ : Finset ↥T).filter fun y => A.G.Adj x.val y.val).card =
    (T.filter (A.G.Adj x)).card
  refine card_bij (fun y _ => y.val) ?_ (fun _ _ _ _ he => Subtype.ext he) ?_
  · exact fun y hy => mem_filter.mpr ⟨y.property, (mem_filter.mp hy).2⟩
  · intro y hy
    exact ⟨⟨y, (mem_filter.mp hy).1⟩, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hy).2⟩, rfl⟩

private lemma normalized_sum (f : ℝ → ℝ) :
    A.mass T * (𝔼 x, f ((induced A T).deg x)) =
      (∑ x ∈ T, f (inside A T x)) / Fintype.card A.V := by
  change A.mass T * (𝔼 x : T, f ((induced A T).deg x)) = _
  simp_rw [deg_induced, Fintype.expect_eq_sum_div_card, Fintype.card_coe]
  have hs : (∑ x : T, f (inside A T x.val)) = ∑ x ∈ T, f (inside A T x) := by
    rw [← attach_eq_univ]
    exact sum_attach T (fun x => f (inside A T x))
  have hn : 0 < (T.card : ℝ) := by rw [← Fintype.card_coe]; positivity
  rw [hs, mass]
  field_simp

theorem second_induced : A.mass T * (induced A T).second ≤ A.second := by
  rw [second, normalized_sum A T (fun x => x^2), second, Fintype.expect_eq_sum_div_card]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  refine (sum_le_sum ?_).trans
    (sum_le_sum_of_subset_of_nonneg (subset_univ T) fun x _ _ => sq_nonneg (A.deg x))
  exact fun x _ => pow_le_pow_left₀ (Nat.cast_nonneg _) (inside_le A T x) 2

theorem mean_induced (U : Finset A.V) [Nonempty ↥(Uᶜ : Finset A.V)] :
    A.mean ≤ (induced A Uᶜ).mean + 2 * Real.sqrt (A.mass U * A.second) := by
  have hn := mul_le_of_le_one_left (induced A Uᶜ).mean_nonneg (A.mass_le_one Uᶜ)
  refine le_trans ?_ (add_le_add hn
    (mul_le_mul_of_nonneg_left (A.sum_deg_le_mass U) (by norm_num : (0 : ℝ) ≤ 2)))
  rw [mean, Fintype.expect_eq_sum_div_card, mean, normalized_sum A Uᶜ (fun z => z),
    ← mul_div_assoc, ← add_div]
  exact div_le_div_of_nonneg_right (lost_degree A U) (by positivity)

end ACPD.Mixed.Factor.Residual
