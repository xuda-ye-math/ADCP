import Mixed.Examples.Clique

/-!
# Rows of stars with a prescribed active fraction

There are `b` rows of `d+1` vertices. In each active row, vertex zero
is joined to the other `d` vertices. Every inactive row is edgeless.
The degree has mean `2ud/(d+1)` and second moment `ud`, where `u` is
the fraction of active rows.
-/

noncomputable section
namespace ACPD.Mixed
open Finset Factor
open scoped Classical BigOperators

theorem RationalRate.mul {u v : ℝ} (hu : RationalRate u) (hv : RationalRate v) :
    RationalRate (u * v) := by
  obtain ⟨a,b,hb,rfl⟩ := hu
  obtain ⟨c,d,hd,rfl⟩ := hv
  exact ⟨a*c,b*d,Nat.mul_pos hb hd,by rw [div_mul_div_comm, Nat.cast_mul, Nat.cast_mul]⟩

theorem RationalRate.sub {u v : ℝ} (hu : RationalRate u) (hv : RationalRate v)
    (hle : v ≤ u) : RationalRate (u - v) := by
  obtain ⟨a,b,hb,rfl⟩ := hu
  obtain ⟨c,d,hd,rfl⟩ := hv
  rw [div_le_div_iff₀ (by positivity) (by positivity), mul_comm (c : ℝ)] at hle
  have h : b*c ≤ a*d := by exact_mod_cast hle
  refine ⟨a*d-b*c,b*d,Nat.mul_pos hb hd,?_⟩
  rw [div_sub_div _ _ (by positivity) (by positivity), Nat.cast_sub h, Nat.cast_mul,
    Nat.cast_mul, Nat.cast_mul]

namespace Star

variable {b : ℕ} [NeZero b]

def rows (S : Finset (Fin b)) (d : ℕ) : Factor :=
  ofGraph (V := Fin b × Fin (d+1)) {
    Adj x y := x.1 ∈ S ∧ y.1 = x.1 ∧
      (x.2 = 0 ∧ y.2 ≠ 0 ∨ x.2 ≠ 0 ∧ y.2 = 0)
    symm.symm x y := by
      rintro ⟨hx,hy,h⟩
      exact ⟨hy.symm ▸ hx,hy.symm,h.symm.imp And.symm And.symm⟩
    loopless.irrefl x := by
      rintro ⟨_,_,h⟩
      exact h.elim (fun h => h.2 h.1) (fun h => h.1 h.2)
  }

private theorem degree_center (S : Finset (Fin b)) (d : ℕ) {i : Fin b} (hi : i ∈ S) :
    (rows S d).deg (i,0) = d := by
  have h : (rows S d).neighbors (i,0) = {i} ×ˢ (univ.erase (0 : Fin (d+1))) := by
    ext ⟨j,k⟩
    constructor
    · intro h
      obtain ⟨_,hj,hk⟩ := (mem_filter.mp h).2
      have hne := (hk.resolve_right fun h => h.1 rfl).2
      exact mem_product.mpr ⟨mem_singleton.mpr hj, mem_erase.mpr ⟨hne,mem_univ _⟩⟩
    · intro h
      obtain ⟨hj,hk⟩ := mem_product.mp h
      exact mem_filter.mpr ⟨mem_univ _,hi,mem_singleton.mp hj,Or.inl ⟨rfl,(mem_erase.mp hk).1⟩⟩
  have hc : ((rows S d).neighbors (i,0)).card = d := by
    refine (congrArg Finset.card h).trans ?_
    change (({i} : Finset (Fin b)) ×ˢ (univ.erase (0 : Fin (d+1)))).card = d
    simp
  exact congrArg Nat.cast hc

private theorem degree_leaf (S : Finset (Fin b)) (d : ℕ) {i : Fin b} (hi : i ∈ S)
    {k : Fin (d+1)} (hk : k ≠ 0) : (rows S d).deg (i,k) = 1 := by
  have h : (rows S d).neighbors (i,k) = {(i,0)} := by
    ext ⟨j,l⟩
    constructor
    · intro h
      obtain ⟨_,hj,hl⟩ := (mem_filter.mp h).2
      exact mem_singleton.mpr (Prod.ext hj (hl.resolve_left fun h => hk h.1).2)
    · intro h
      have he : (j,l) = (i,0) := mem_singleton.mp h
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
      exact mem_filter.mpr ⟨mem_univ _,hi,rfl,Or.inr ⟨hk,rfl⟩⟩
  exact (congrArg Nat.cast ((congrArg Finset.card h).trans (card_singleton _))).trans
    Nat.cast_one

theorem degree_rows (S : Finset (Fin b)) (d : ℕ) (i : Fin b) (k : Fin (d+1)) :
    (rows S d).deg (i,k) = if i ∈ S then (if k = 0 then (d : ℝ) else 1) else 0 := by
  by_cases hi : i ∈ S
  · rw [ite_eq_left hi]
    by_cases hk : k = 0
    · subst k
      rw [ite_eq_left rfl, degree_center S d hi]
    · rw [ite_eq_right hk, degree_leaf S d hi hk]
  · have h : (rows S d).neighbors (i,k) = ∅ := by
      ext y
      exact iff_of_false (fun hy => hi (mem_filter.mp hy).2.1) (notMem_empty _)
    rw [ite_eq_right hi]
    exact (congrArg Nat.cast (card_eq_zero.mpr h)).trans Nat.cast_zero

private theorem center_average (d : ℕ) (x y : ℝ) :
    (𝔼 k : Fin (d+1), if k = 0 then x else y) = (x + d*y) / (d+1) := by
  have h : (∑ k ∈ univ.erase (0 : Fin (d+1)), if k = 0 then x else y) =
      ∑ _k ∈ univ.erase (0 : Fin (d+1)), y :=
    sum_congr rfl fun _ hk => ite_eq_right (mem_erase.mp hk).1
  rw [Fintype.expect_eq_sum_div_card, ← univ.add_sum_erase _ (mem_univ 0), ite_eq_left rfl,
    h, sum_const, nsmul_eq_mul, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin,
    Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]

/-- The center and leaves are averaged inside a row before averaging
over the active rows. -/
theorem expect_degree_rows (S : Finset (Fin b)) (d : ℕ) (f : ℝ → ℝ) (hf : f 0 = 0) :
    (𝔼 x, f ((rows S d).deg x)) = (S.card : ℝ) / b * ((f d + d * f 1) / (d+1)) := by
  have hrow (i : Fin b) : (𝔼 k : Fin (d+1), f ((rows S d).deg (i,k))) =
      if i ∈ S then (f d + d * f 1) / (d+1) else 0 := by
    by_cases hi : i ∈ S
    · rw [ite_eq_left hi]
      refine Eq.trans ?_ (center_average d (f d) (f 1))
      refine expect_congr rfl fun k _ => ?_
      rw [degree_rows, ite_eq_left hi, apply_ite f]
    · simp [degree_rows, hi, hf]
  change (𝔼 p : Fin b × Fin (d+1), f ((rows S d).deg p)) = _
  rw [← univ_product_univ, expect_product]
  simp_rw [hrow]
  rw [Fintype.expect_eq_sum_div_card, ← sum_filter, filter_mem_eq_inter, univ_inter,
    sum_const, nsmul_eq_mul, Fintype.card_fin, div_mul_eq_mul_div]

theorem mean_rows (S : Finset (Fin b)) (d : ℕ) :
    (rows S d).mean = (S.card : ℝ) / b * (2 * d / (d+1)) := by
  simpa only [mean, id_eq, mul_one, two_mul] using expect_degree_rows S d id rfl

theorem second_rows (S : Finset (Fin b)) (d : ℕ) :
    (rows S d).second = (S.card : ℝ) / b * d := by
  have h := expect_degree_rows S d (fun t => t^2) (by norm_num)
  rw [one_pow, mul_one, show ((d:ℝ)^2 + d) / (d+1) = d by
    rw [div_eq_iff (by positivity)]; ring] at h
  exact h

end Star
end ACPD.Mixed
