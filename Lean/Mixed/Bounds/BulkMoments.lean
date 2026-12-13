import Mixed.Product.Lower

/-!
# Excess degree visible from a word

In a single factor, sum the excess over one of all neighbor degrees.
The expectation is the second factorial moment. On the Cartesian product
these quantities add, and their sum bounds every increase of degree in
one move.
-/

noncomputable section
namespace ADCP.Mixed.Factor
open Finset
open scoped Classical BigOperators

variable {A : Factor} {x y : A.V}

theorem one_le_deg_of_adj (h : A.G.Adj x y) : 1 ≤ A.deg x := by
  have hx : (A.neighbors x).Nonempty := ⟨y, mem_filter.mpr ⟨mem_univ _, h⟩⟩
  unfold deg
  exact_mod_cast (show 1 ≤ (A.neighbors x).card from one_le_card.mpr hx)

/-- Sum of the degrees of the neighboring letters, after subtracting
the edge back to the original letter from each degree. -/
def neighborExcess (A : Factor) (x : A.V) : ℝ :=
  ∑ y ∈ A.neighbors x, (A.deg y - 1)

theorem neighborExcess_nonneg (A : Factor) (x : A.V) : 0 ≤ A.neighborExcess x :=
  sum_nonneg fun _ hy => sub_nonneg.mpr (one_le_deg_of_adj (mem_filter.mp hy).2.symm)

theorem deg_le_one_add_neighborExcess (h : A.G.Adj x y) :
    A.deg y ≤ 1 + A.neighborExcess x := by
  have hy : y ∈ A.neighbors x := mem_filter.mpr ⟨mem_univ _, h⟩
  have hn (z : A.V) (hz : z ∈ A.neighbors x) : 0 ≤ A.deg z - 1 :=
    sub_nonneg.mpr (one_le_deg_of_adj (mem_filter.mp hz).2.symm)
  rw [add_comm, ← sub_le_iff_le_add]
  exact single_le_sum hn hy

theorem expect_neighborExcess (A : Factor) :
    (𝔼 x, A.neighborExcess x) = A.second - A.mean := by
  have he (y : A.V) : (∑ x, if A.G.Adj x y then A.deg y - 1 else 0) =
      A.deg y ^ 2 - A.deg y := by
    have hy : (univ.filter fun x => A.G.Adj x y) = A.neighbors y := by
      ext x
      simp [neighbors, SimpleGraph.adj_comm]
    rw [← sum_filter, hy, sum_const, nsmul_eq_mul, ← deg]
    ring
  rw [second, mean, ← expect_sub_distrib, Fintype.expect_eq_sum_div_card,
    Fintype.expect_eq_sum_div_card]
  unfold neighborExcess neighbors
  simp_rw [sum_filter]
  rw [sum_comm]
  simp_rw [he]

/-- Total neighbor excess over the single-coordinate moves from a word. -/
def wordExcess : (L : List Factor) → (chain L).V → ℝ
  | [], _ => 0
  | A :: L, (x,z) => A.neighborExcess x + wordExcess L z

theorem wordExcess_nonneg (L : List Factor) (x : (chain L).V) : 0 ≤ wordExcess L x := by
  induction L with
  | nil => exact le_rfl
  | cons A L ih =>
    obtain ⟨x,z⟩ := x
    exact add_nonneg (A.neighborExcess_nonneg x) (ih z)

theorem expect_wordExcess (L : List Factor) :
    (𝔼 x, wordExcess L x) = energy L - (chain L).mean := by
  induction L with
  | nil => simp [wordExcess, energy, chain, mean_unit]
  | cons A L ih =>
    change (𝔼 x : A.V × (chain L).V, (A.neighborExcess x.1 + wordExcess L x.2)) =
      A.second + energy L - (A.box (chain L)).mean
    rw [← univ_product_univ, expect_product, mean_box]
    simp_rw [expect_add_distrib, Fintype.expect_const, expect_neighborExcess, ih]
    ring

theorem deg_le_add_wordExcess (L : List Factor) {x y : (chain L).V}
    (h : x = y ∨ (chain L).G.Adj x y) :
    (chain L).deg y ≤ (chain L).deg x + wordExcess L x := by
  rcases h with rfl | h
  · exact le_add_of_nonneg_right (wordExcess_nonneg L _)
  induction L with
  | nil => exact False.elim h
  | cons A L ih =>
    obtain ⟨x,z⟩ := x
    obtain ⟨y,t⟩ := y
    change (A.G □ (chain L).G).Adj (x,z) (y,t) at h
    change (A.box (chain L)).deg (y,t) ≤ (A.box (chain L)).deg (x,z) +
      (A.neighborExcess x + wordExcess L z)
    rw [deg_box, deg_box]
    rcases SimpleGraph.boxProd_adj.mp h with ⟨hx, rfl⟩ | ⟨hz, rfl⟩
    · linarith only [deg_le_one_add_neighborExcess hx, one_le_deg_of_adj hx,
        wordExcess_nonneg L z]
    · linarith only [ih hz, A.neighborExcess_nonneg x]

/-- A second-moment bound with no scale or asymptotic restrictions. -/
theorem one_le_energy_mul_frac (L : List Factor) :
    1 ≤ (1 + energy L) * (chain L).frac := by
  let d := fun x => 1 + (chain L).deg x + wordExcess L x
  have hc := lower_weighted (chain L) univ d (by
    intro x _ y hxy
    unfold d
    rw [add_assoc]
    exact add_le_add_right (deg_le_add_wordExcess L hxy) _)
  have hm : (𝔼 x, d x) = 1 + energy L := by
    unfold d
    rw [expect_add_distrib, expect_add_distrib, Fintype.expect_const, expect_wordExcess,
      ← mean]
    ring
  rw [Fintype.expect_eq_sum_div_card, div_eq_iff (by positivity)] at hm
  rw [card_univ, hm, coverNumber_univ, sq, mul_right_comm] at hc
  rw [frac, ← mul_div_assoc, le_div_iff₀ (by positivity), one_mul]
  exact le_of_mul_le_mul_right hc (by positivity)

theorem lower_density_moment (L : List Factor) {s : ℝ} (hs : 0 ≤ s)
    (hE : energy L ≤ (1+s)*(chain L).mean) :
    (1 + (chain L).mean) / (1 + (chain L).mean + s * (chain L).mean) ≤
      (chain L).density := by
  have hm := (chain L).mean_nonneg
  have hf := (chain L).frac_nonneg
  have he : 1 + energy L ≤ 1 + (chain L).mean + s * (chain L).mean := by linarith only [hE]
  have hl := (one_le_energy_mul_frac L).trans (mul_le_mul_of_nonneg_right he hf)
  rw [density, div_le_iff₀ (by positivity), mul_assoc, mul_comm (chain L).frac]
  exact le_mul_of_one_le_right (by positivity) hl

theorem lower_density_budget (L : List Factor) {s : ℝ} (hs : 0 ≤ s)
    (hE : energy L ≤ (1+s)*(chain L).mean) :
    1 / (1 + s) ≤ (chain L).density := by
  have hm := (chain L).mean_nonneg
  refine le_trans ?_ (lower_density_moment L hs hE)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [hs]

end ADCP.Mixed.Factor
