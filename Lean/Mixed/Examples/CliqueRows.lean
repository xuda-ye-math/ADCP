import Mixed.Examples.CliqueIsolated
import Mixed.Labels.Rate

/-!
# Complete rows and isolated vertices

Choose some rows of a rectangular array. Make each chosen row into a
clique, keeping every vertex of every other row isolated. The first `a` of `b`
rows give exactly the fraction `a/b` of vertices degree `D` for `D > 0`.
-/

noncomputable section
namespace ACPD.Mixed
open Finset Factor
open scoped Classical BigOperators

theorem RationalRate.nonneg {u : ℝ} (h : RationalRate u) : 0 ≤ u := by
  obtain ⟨a,b,_,rfl⟩ := h
  positivity

theorem RationalRate.div_nat {u : ℝ} (h : RationalRate u) {n : ℕ} (hn : 0 < n) :
    RationalRate (u / n) := by
  obtain ⟨a,b,hb,rfl⟩ := h
  exact ⟨a,b*n,Nat.mul_pos hb hn,by rw [Nat.cast_mul, div_div]⟩

namespace Clique

variable {b D : ℕ} [NeZero b]

/-- The active rows are disjoint copies of `K_(D+1)`. -/
def rows (S : Finset (Fin b)) (D : ℕ) : Factor :=
  ofGraph (V := Fin b × Fin (D+1)) {
    Adj x y := x.1 ∈ S ∧ y.1 = x.1 ∧ y.2 ≠ x.2
    symm.symm x y := by
      rintro ⟨hx,hy,hne⟩
      exact ⟨hy.symm ▸ hx, hy.symm, hne.symm⟩
    loopless.irrefl x := by
      rintro ⟨_,_,h⟩
      exact h rfl
  }

theorem degree_rows (S : Finset (Fin b)) (D : ℕ) (x : Fin b × Fin (D+1)) :
    (rows S D).deg x = if x.1 ∈ S then (D : ℝ) else 0 := by
  by_cases hx : x.1 ∈ S
  · have h : (rows S D).neighbors x = {x.1} ×ˢ (univ.erase x.2) := by
      ext ⟨i,j⟩
      constructor
      · intro h
        obtain ⟨_,hi,hj⟩ := (mem_filter.mp h).2
        exact mem_product.mpr ⟨mem_singleton.mpr hi, mem_erase.mpr ⟨hj,mem_univ _⟩⟩
      · intro h
        obtain ⟨hi,hj⟩ := mem_product.mp h
        exact mem_filter.mpr ⟨mem_univ _,hx,mem_singleton.mp hi,(mem_erase.mp hj).1⟩
    have hc : ((rows S D).neighbors x).card = D := by
      refine (congrArg Finset.card h).trans ?_
      change (({x.1} : Finset (Fin b)) ×ˢ (univ.erase x.2)).card = D
      simp
    exact (congrArg Nat.cast hc).trans (ite_eq_left hx).symm
  · have h : (rows S D).neighbors x = ∅ := by
      ext y
      refine iff_of_false (fun hy => hx (mem_filter.mp hy).2.1) (notMem_empty _)
    rw [ite_eq_right hx]
    exact (congrArg Nat.cast (card_eq_zero.mpr h)).trans Nat.cast_zero

theorem mean_rows (S : Finset (Fin b)) (D : ℕ) :
    (rows S D).mean = (S.card : ℝ) / b * D := by
  calc
    _ = (𝔼 p : Fin b × Fin (D+1), if p.1 ∈ S then (D : ℝ) else 0) :=
      expect_congr rfl fun p _ => degree_rows S D p
    _ = _ := by
      rw [← univ_product_univ, expect_product]
      change (𝔼 i : Fin b, 𝔼 _ : Fin (D+1), if i ∈ S then (D : ℝ) else 0) = _
      simp_rw [Fintype.expect_const]
      rw [Fintype.expect_eq_sum_div_card, ← sum_filter, filter_mem_eq_inter, univ_inter,
        sum_const, nsmul_eq_mul, Fintype.card_fin, div_mul_eq_mul_div]

theorem isolatedFraction_rows (S : Finset (Fin b)) (hD : 0 < D) :
    (rows S D).isolatedFraction = 1 - (S.card : ℝ) / b := by
  have hi : (rows S D).isolated = Sᶜ ×ˢ (univ : Finset (Fin (D+1))) := by
    ext ⟨i,j⟩
    refine (mem_isolated (A := rows S D) (x := (i,j))).trans ?_
    rw [degree_rows]
    change (if i ∈ S then (D : ℝ) else 0) = 0 ↔
      (i,j) ∈ Sᶜ ×ˢ (univ : Finset (Fin (D+1)))
    simp [hD.ne']
  have hc : (rows S D).isolated.card = Sᶜ.card * (D+1) := by
    refine (congrArg Finset.card hi).trans ((card_product _ _).trans ?_)
    rw [card_univ, Fintype.card_fin]
  have hn : Fintype.card (rows S D).V = b * (D+1) := by
    change Fintype.card (Fin b × Fin (D+1)) = _
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  rw [isolatedFraction, hc, hn, Nat.cast_mul, Nat.cast_mul, mul_div_mul_right _ _ (by positivity),
    card_compl, Nat.cast_sub (card_le_univ S), Fintype.card_fin, one_sub_div (Nat.cast_ne_zero.mpr (NeZero.ne b))]

theorem degree_rows_le (S : Finset (Fin b)) (D : ℕ) (x : (rows S D).V) :
    (rows S D).deg x ≤ D := by
  obtain ⟨i,j⟩ := x
  rw [degree_rows]
  split
  · exact le_rfl
  · exact Nat.cast_nonneg _

theorem degree_rows_adj (S : Finset (Fin b)) (D : ℕ) (x y : (rows S D).V)
    (h : (rows S D).G.Adj x y) : (rows S D).deg y = (rows S D).deg x := by
  obtain ⟨i,j⟩ := x
  obtain ⟨i',j'⟩ := y
  have he : i' = i := h.2.1
  subst i'
  rw [degree_rows, degree_rows]

/-- Choose a rational fraction of active rows. -/
theorem sparse_clique {u : ℝ} (hu : RationalRate u) (hle : u ≤ 1) (hD : 0 < D) :
    ∃ A : Factor, A.mean = u * D ∧ (∀ x, A.deg x ≤ D) ∧ A.isolatedFraction = 1 - u ∧
      ∀ x y, A.G.Adj x y → A.deg y = A.deg x := by
  obtain ⟨a,b,hb,rfl⟩ := hu
  rw [div_le_iff₀ (by positivity), one_mul] at hle
  let _ : NeZero b := ⟨hb.ne'⟩
  have ha : a ≤ b := Nat.cast_le.mp hle
  let S := (univ : Finset (Fin a)).map (Fin.castLEEmb ha)
  have hS : S.card = a := by simp [S]
  refine ⟨rows S D, ?_, degree_rows_le S D, ?_, degree_rows_adj S D⟩
  · rw [mean_rows, hS]
  · rw [isolatedFraction_rows S hD, hS]

end Clique
end ACPD.Mixed
