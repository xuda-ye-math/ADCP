import Mixed.Bounds.Transform
import Mixed.Product.Moments

/-!
# A Laplace transform bound from total energy

The transform is multiplicative on products. We bound its logarithm from
above by the negative of the sum of the individual transform deficits.
A tangent bound on their derivative uses the second moment budget only
after all factors have been added.
-/

noncomputable section
namespace ACPD.Mixed.Factor
open Finset
open scoped Classical BigOperators

theorem laplace_pos (A : Factor) (p : ℝ) : 0 < A.laplace p :=
  expect_pos (fun _ _ => Real.exp_pos _) univ_nonempty

theorem laplace_nonneg (A : Factor) (p : ℝ) : 0 ≤ A.laplace p :=
  (A.laplace_pos p).le

theorem laplace_le_one (A : Factor) {p : ℝ} (hp : 0 ≤ p) : A.laplace p ≤ 1 :=
  expect_le univ_nonempty fun x _ =>
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hp) (A.deg_nonneg x))

theorem laplace_zero (A : Factor) : A.laplace 0 = 1 := by simp [laplace]

theorem laplace_box (A B : Factor) (p : ℝ) :
    (A.box B).laplace p = A.laplace p * B.laplace p := by
  change (𝔼 x : A.V × B.V, Real.exp (-p * (A.box B).deg x)) = _
  rw [← univ_product_univ, expect_product]
  simp_rw [deg_box, mul_add, Real.exp_add, ← mul_expect, ← expect_mul]
  rfl

theorem Similar.laplace {A B : Factor} (h : A.Similar B) (p : ℝ) :
    A.laplace p = B.laplace p := by
  obtain ⟨e⟩ := h
  unfold Factor.laplace
  refine Fintype.expect_equiv e.toEquiv _ _ fun x => ?_
  rw [deg_iso e x]
  rfl

theorem laplace_append (L M : List Factor) (p : ℝ) :
    (chain (L ++ M)).laplace p = (chain L).laplace p * (chain M).laplace p :=
  ((chain_append L M).laplace p).trans (laplace_box _ _ p)

private def deficit (L : List Factor) (u : ℝ) :=
  (L.map fun A => 1 - A.laplace u).sum

private def rate (A : Factor) (u : ℝ) :=
  𝔼 x, A.deg x * Real.exp (-u * A.deg x)

private def totalRate (L : List Factor) (u : ℝ) :=
  (L.map fun A => rate A u).sum

private lemma deficit_bound (L : List Factor) (p : ℝ) :
    (chain L).laplace p ≤ Real.exp (-deficit L p) := by
  induction L with
  | nil =>
    simp [deficit, chain, laplace, deg_unit]
    exact (Fintype.expect_const _).le
  | cons A L ih =>
    have he : A.laplace p ≤ Real.exp (-(1 - A.laplace p)) := by
      linarith only [Real.add_one_le_exp (-(1 - A.laplace p))]
    rw [chain, laplace_box, show deficit (A :: L) p = (1 - A.laplace p) + deficit L p by
      simp [deficit], neg_add, Real.exp_add]
    exact mul_le_mul he ih (laplace_nonneg _ _) (Real.exp_pos _).le

private lemma deriv_drop (d u : ℝ) :
    HasDerivAt (fun t : ℝ => 1 - Real.exp (-t * d)) (d * Real.exp (-u*d)) u := by
  simpa [mul_comm] using (((hasDerivAt_id' u).neg.mul_const d).exp.const_sub 1)

private lemma deriv_factor (A : Factor) (u : ℝ) :
    HasDerivAt (fun t => 1 - A.laplace t) (rate A u) u := by
  have he : (fun t => 1 - A.laplace t) =
      (fun t => (∑ x, (1 - Real.exp (-t * A.deg x))) / Fintype.card A.V) := by
    funext t
    rw [← Fintype.expect_eq_sum_div_card, expect_sub_distrib, Fintype.expect_const]
    rfl
  rw [he, rate, Fintype.expect_eq_sum_div_card]
  exact (HasDerivAt.fun_sum (u := univ) (A := fun x t => 1 - Real.exp (-t * A.deg x))
    (A' := fun x => A.deg x * Real.exp (-u * A.deg x)) fun x _ =>
      deriv_drop (A.deg x) u).div_const _

private lemma deriv_deficit (L : List Factor) (u : ℝ) :
    HasDerivAt (deficit L) (totalRate L u) u := by
  induction L with
  | nil =>
    change HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 u
    exact hasDerivAt_const u _
  | cons A L ih =>
    have he : deficit (A :: L) = (fun t => 1 - A.laplace t) + deficit L := by
      funext t
      simp [deficit]
    rw [he]
    exact (deriv_factor A u).add ih

private lemma rate_lower (A : Factor) (R u : ℝ) :
    Real.exp (-u*R) * ((1+u*R) * A.mean - u * A.second) ≤ rate A u := by
  unfold mean second rate
  rw [mul_expect, mul_expect, ← expect_sub_distrib, mul_expect]
  refine expect_le_expect fun x _ => ?_
  calc
    _ = A.deg x * (Real.exp (-u*R) * (u * (R - A.deg x) + 1)) := by ring
    _ ≤ A.deg x * (Real.exp (-u*R) * Real.exp (u * (R - A.deg x))) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (Real.exp_pos _).le) (A.deg_nonneg x)
    _ = _ := by rw [← Real.exp_add]; ring_nf

private lemma totalRate_lower (L : List Factor) (R u : ℝ) :
    Real.exp (-u*R) * ((1+u*R) * (chain L).mean - u * energy L) ≤ totalRate L u := by
  induction L with
  | nil => simp [chain, mean_unit, energy, totalRate]
  | cons A L ih =>
    rw [chain, mean_box, show energy (A :: L) = A.second + energy L by simp [energy],
      show totalRate (A :: L) u = rate A u + totalRate L u by simp [totalRate]]
    linarith only [rate_lower A R u, ih]

/-- The energy budget controls the deficit slope for every nonnegative u.
The resulting difference starts at zero and is nondecreasing. -/
private lemma deficit_lower {L : List Factor} {R p : ℝ} (hR : 0 < R) (hp : 0 ≤ p)
    (h : energy L ≤ R * (chain L).mean) :
    (1 - Real.exp (-p*R)) * (chain L).mean / R ≤ deficit L p := by
  let f := fun u => deficit L u - (1 - Real.exp (-u*R)) * (chain L).mean / R
  let g := fun u => totalRate L u - Real.exp (-u*R) * (chain L).mean
  have hd (u : ℝ) : HasDerivAt f (g u) u := by
    have he := ((deriv_drop R u).mul_const (chain L).mean).div_const R
    rw [show R * Real.exp (-u*R) * (chain L).mean / R =
      Real.exp (-u*R) * (chain L).mean by field_simp] at he
    exact (deriv_deficit L u).sub he
  have hg (u : ℝ) (hu : 0 ≤ u) : 0 ≤ g u := by
    apply sub_nonneg.mpr
    refine le_trans ?_ (totalRate_lower L R u)
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    linarith only [mul_le_mul_of_nonneg_left h hu]
  have hm : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (fun u _ => (hd u).continuousAt.continuousWithinAt)
      (fun u _ => (hd u).hasDerivWithinAt) (fun u hu => hg u (interior_subset hu))
  have he : f 0 = 0 := by simp [f, deficit, laplace_zero]
  exact sub_nonneg.mp (he.symm.le.trans (hm (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hp) hp))

/-- A global second moment bound suffices, even when the individual
factors have very different size-biased mean degrees. -/
theorem laplace_chain_le {L : List Factor} {R p : ℝ} (hR : 0 < R) (hp : 0 ≤ p)
    (h : energy L ≤ R * (chain L).mean) :
    (chain L).laplace p ≤ Real.exp (-(1 - Real.exp (-p*R)) * (chain L).mean / R) := by
  refine (deficit_bound L p).trans (Real.exp_le_exp.mpr ?_)
  rw [neg_mul, neg_div]
  exact neg_le_neg (deficit_lower hR hp h)

end ACPD.Mixed.Factor
