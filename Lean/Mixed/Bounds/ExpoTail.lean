import Mixed.Bounds.Laplace

/-!
# Exponential bounds for missed vertices

Choose the marking probability p = min(1, K/R). Unless p is one, the
whole product uses the given second moment budget, and the suffix alone
uses the budget enlarged by a factor of 1/θ.
-/

noncomputable section
namespace ADCP.Mixed.Factor.Expo
open scoped Classical BigOperators

variable {L : List Factor} {R p K t θ : ℝ}

private lemma full_transform (hR : 0 < R) (hp : 0 ≤ p) (hpK : p * R = K)
    (hμ : (chain L).mean / R ≤ K) (h : energy L ≤ R * (chain L).mean) :
    (chain L).laplace p ≤ Real.exp (-(chain L).mean / R) * Real.exp (K * Real.exp (-K)) := by
  refine (laplace_chain_le hR hp h).trans ?_
  rw [← Real.exp_add, Real.exp_le_exp, neg_mul p, hpK, mul_div_assoc, neg_div]
  linarith only [mul_le_mul_of_nonneg_right hμ (Real.exp_pos (-K)).le]

private lemma suffix_transform (hθ : 0 < θ) (hθ' : θ < 1/8) (hR : 0 < R)
    (hK : 1 ≤ K) (ht : t = K * R) (hp : 0 ≤ p) (hpK : p * R = K)
    (hμ : θ*t ≤ (chain L).mean) (h : energy L ≤ R*t) :
    (chain L).laplace p ≤ Real.exp (-(θ^2/2) * K) := by
  have hE : energy L ≤ R/θ * (chain L).mean := by
    refine h.trans ?_
    rw [div_mul_eq_mul_div, le_div_iff₀ hθ]
    linarith only [mul_le_mul_of_nonneg_left hμ hR.le]
  have hx : 1 ≤ p * (R/θ) := by
    rw [← mul_div_assoc, hpK, le_div_iff₀ hθ]
    linarith only [hK, hθ']
  have ha : 1/2 ≤ 1 - Real.exp (-p * (R/θ)) := by
    have he : 2 ≤ Real.exp (p * (R/θ)) :=
      (show 2 ≤ p * (R/θ) + 1 by linarith).trans (Real.add_one_le_exp _)
    rw [neg_mul, Real.exp_neg, ← one_div]
    linarith only [one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 2) he]
  have hb : θ^2 * K ≤ (chain L).mean / (R/θ) := by
    rw [le_div_iff₀ (by positivity)]
    refine le_trans (le_of_eq ?_) hμ
    rw [ht]
    field_simp
  refine (laplace_chain_le (div_pos hR hθ) hp hE).trans (Real.exp_le_exp.mpr ?_)
  rw [mul_div_assoc, neg_mul, neg_mul (θ^2/2), neg_le_neg_iff]
  have hk := zero_le_one.trans hK
  linarith only [mul_le_mul ha hb (by positivity) (by linarith only [ha])]

/-- Joint choice of a probability, a bound on the number of marks per
unit of density, and the two uncovered terms in the repair estimate. -/
theorem choose_probability (U S : List Factor) (hθ : 0 < θ) (hθ' : θ < 1/8)
    (hR : 0 < R) (hK : 1 ≤ K) (ht : t = 1 + (chain (U ++ S)).mean) (htK : t = K * R)
    (hS : θ*t ≤ (chain S).mean) (h : energy (U ++ S) ≤ R * (chain (U ++ S)).mean) :
    ∃ p : ℝ, 0 ≤ p ∧ p ≤ 1 ∧ t*p ≤ K^2 ∧
      t * (p * ((1-p) * (chain S).laplace p)) ≤ K^2 * Real.exp (-(θ^2/2)*K) ∧
      t * (((1-p) * (chain U).laplace p) * ((1-p) * (chain S).laplace p)) ≤
        t * Real.exp (-(chain (U ++ S)).mean / R) * Real.exp (K * Real.exp (-K)) := by
  have hk := zero_lt_one.trans_le hK
  have ht' : 0 < t := htK.symm ▸ mul_pos hk hR
  let p := min 1 (K/R)
  have hp : 0 ≤ p := le_min zero_le_one (by positivity)
  have hp' : p ≤ 1 := min_le_left _ _
  have htp : t*p ≤ K^2 := by
    refine (mul_le_mul_of_nonneg_left (min_le_right _ _) ht'.le).trans_eq ?_
    rw [htK]
    field_simp
  refine ⟨p, hp, hp', htp, ?_⟩
  rcases le_total 1 (K/R) with hl | hl
  · simp only [show p = 1 from min_eq_left hl, sub_self, zero_mul, mul_zero]
    exact ⟨by positivity, by positivity⟩
  have hpK : p*R = K := (congrArg (· * R) (min_eq_right hl)).trans (div_mul_cancel₀ _ hR.ne')
  have hμ : (chain (U ++ S)).mean ≤ t := by linarith only [ht]
  have he := (energy_sublist (List.sublist_append_right U S)).trans
    (h.trans (mul_le_mul_of_nonneg_left hμ hR.le))
  have hf := full_transform hR hp hpK
    ((div_le_iff₀ hR).mpr (hμ.trans_eq htK)) h
  have hs := suffix_transform hθ hθ' hR hK htK hp hpK hS he
  have hle (A : Factor) : (1-p) * A.laplace p ≤ A.laplace p :=
    mul_le_of_le_one_left (A.laplace_nonneg p) (sub_le_self _ hp)
  have hn := mul_nonneg (sub_nonneg.mpr hp') ((chain S).laplace_nonneg p)
  constructor
  · rw [← mul_assoc]
    exact mul_le_mul htp ((hle _).trans hs) hn (sq_nonneg _)
  · rw [mul_assoc t (Real.exp _)]
    apply mul_le_mul_of_nonneg_left _ ht'.le
    rw [laplace_append] at hf
    exact (mul_le_mul (hle _) (hle _) hn ((chain U).laplace_nonneg p)).trans hf

end ADCP.Mixed.Factor.Expo
