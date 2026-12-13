import Mixed.Surplus.Peel
import Mixed.Bounds.Expo

/-!
# Covering a product with selected high degree centers

Use the residual product only on targets reached by the original suffix
marks. This keeps the exponential term at the original second moment.
-/

noncomputable section
namespace ADCP.Mixed
open Finset
open scoped Classical BigOperators
open Factor Real

namespace Savings

variable {U S : List Factor} {M r Dstar θ v t C p K R ϱ : ℝ}

theorem residual_size (hM : 0 ≤ M) (hr : 0 < r)
    (hD : 1 ≤ Dstar) (hd : (4*M+5)*Dstar ≤ θ*t)
    (hU : (1-2*θ)*t ≤ 1+(chain U).mean) (he : energy U ≤ Dstar^2) :
    ∃ (T : List Factor) (ϱ : ℝ), 0 ≤ ϱ ∧ ϱ ≤ exp (-min M (totalSurplus U r)) ∧
      (1-2*(2*θ))*t ≤ 1+(chain T).mean ∧ Limited T (2*Dstar) ∧
      ∀ (B : Factor) (V : Finset B.V),
        r * (reserve B V).cost (chain U) ≤ 1-ϱ + ϱ*r*(reserve B V).cost (chain T) := by
  have hp := zero_lt_one.trans_le hD
  obtain ⟨T,ϱ,hϱ,hϱ',hb,hl,hh⟩ :=
    residual_product U hr (by norm_num : (0:ℝ)<1/2) le_rfl (by positivity : 0<1/Dstar) hM
  refine ⟨T,ϱ,hϱ,hϱ',?_,limited_of_energy (by positivity) ?_,hh⟩
  · have h₁ : (1/Dstar)*energy U ≤ Dstar := by
      rw [one_div,← div_eq_inv_mul,div_le_iff₀ hp,← sq]
      exact he
    have h₂ : (M+1)/(1/Dstar*(1/2)^2) = 4*(M+1)*Dstar := by field_simp; ring
    rw [h₂] at hl
    linarith only [h₁,hl,hU,hd,hD,mul_nonneg hM hp.le]
  · norm_num at hb
    linarith only [hb,he,sq_nonneg Dstar]

theorem charge {y z a b : ℝ} {B : Demand}
    (hr : 0 < r) (hϱ : 0 ≤ ϱ) (hϱ' : ϱ ≤ 1) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hy : r*y ≤ 1-ϱ+ϱ*r*z) (hz : z ≤ a*B.mass+b*B.price) (hm : B.mass ≤ 1) :
    y ≤ (1-ϱ)/r+ϱ*a+b*B.price := by
  have hz₁ := hz.trans (add_le_add (mul_le_of_le_one_right ha hm) le_rfl)
  have hz₂ := mul_le_mul_of_nonneg_left hz₁ hϱ
  have hz₃ := mul_le_of_le_one_left (mul_nonneg hb B.price_nn) hϱ'
  have hy' : y ≤ (1-ϱ)/r+ϱ*z := by
    rw [← sub_le_iff_le_add,le_div_iff₀ hr]
    linarith only [hy]
  linarith only [hy',hz₂,hz₃]

theorem marked (U S T : Factor) {a b : ℝ}
    (hr : 0 < r) (hϱ : 0 ≤ ϱ) (hϱ' : ϱ ≤ 1) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hy : ∀ V : Finset S.V, r*(reserve S V).cost U ≤ 1-ϱ + ϱ*r*(reserve S V).cost T)
    (hz : ∀ B : Demand, B.cost T ≤ a*B.mass+b*B.price) :
    (U.box S).frac ≤ (1-ϱ)/r+ϱ*a+b*p+p*((1-p)*S.laplace p) +
      ((1-p)*U.laplace p)*((1-p)*S.laplace p) := by
  refine frac_mark_affine_box U S hp hp' hb fun V =>
    charge hr hϱ hϱ' ha hb (hy V) (hz _) ?_
  exact S.mass_le_one V

theorem principal {z δ : ℝ} (hδ : 0 < δ) (hθ : 0 < θ) (hθ' : θ < 1/16)
    (ht : 0 < t) (hv : 0 < v) (hl : (1-2*(2*θ))*t ≤ v)
    (hϱ : 0 ≤ ϱ) (hϱ' : ϱ ≤ 1) (hz : ϱ ≤ z) :
    t*((1-ϱ)/((1+δ)*t)+ϱ*((1+θ)/v)) ≤ 1 - δ/(1+δ)*(1-z) + 8*θ := by
  have hl' := Expo.main_cost hθ (by linarith only [hθ'] : 2*θ < 1/8) hv hl
  have h₁ : t*((1+θ)/v) ≤ 1+8*θ := by
    refine hl'.trans ((div_le_iff₀ (by linarith only [hθ'] : 0 < 1-2*(2*θ))).mpr ?_)
    nlinarith
  have h₂ := mul_le_mul_of_nonneg_left h₁ hϱ
  have h₃ := mul_le_of_le_one_left hθ.le hϱ'
  have h₄ := mul_le_mul_of_nonneg_left hz (by positivity : 0 ≤ δ/(1+δ))
  have h₅ : t*((1-ϱ)/((1+δ)*t)) = 1-ϱ - δ/(1+δ)*(1-ϱ) := by
    field_simp
    ring
  rw [mul_add,h₅]
  linarith only [h₂,h₃,h₄]

theorem smaller {L : List Factor} (hM : 0 ≤ M) (hθ : 0 < θ)
    (hD : 1 ≤ Dstar) (ht : 0 < t) (hd : Dstar^2*K = t^2)
    (hk : ((4*M+5)/θ)^2 ≤ K) (he : energy L ≤ Dstar^2) :
    (4*M+5)*Dstar ≤ θ*t ∧ Dstar ≤ θ*t ∧ (∀ A ∈ L, A.mean ≤ Dstar) := by
  have h : (4*M+5)*Dstar ≤ θ*t := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [div_pow,div_le_iff₀ (by positivity)] at hk
    rw [mul_pow,mul_pow,← hd]
    linarith only [mul_le_mul_of_nonneg_right hk (sq_nonneg Dstar)]
  refine ⟨h,?_,(limited_of_energy (by positivity) he).1⟩
  nlinarith only [h,hD,hM]

end Savings
end ADCP.Mixed
