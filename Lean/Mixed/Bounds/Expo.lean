import Mixed.Bounds.ExpoTail
import Mixed.Bounds.Mark
import Mixed.Reserve.Bound

/-!
# Upper bound under a second-moment budget `E₂(H) ≤ R μ` (Section 7.2, Lemma 18 & Proposition 5)

Split at a prefix `U` of mean at least `(1 - 2θ) (1 + μ)`, where `μ = d̄(H)` and
`t = 1 + μ` in the Lean proof. The auxiliary real scale `Dstar = √(R (1 + μ))`
(`D_*` in eq. (7.7) (`eq:scales`)) bounds every single factor mean, so the suffix
`S` still has mean at least `θ (1 + μ)`. A sixth power in Proposition 3 absorbs
the marking cost `(1 + μ) p (D_* / (1 + μ))^6 ≤ K^{-1}`.
-/

noncomputable section
namespace ADCP.Mixed.Factor
open Finset
open scoped Classical BigOperators

namespace Expo

variable {L : List Factor} {R K t θ Dstar v p ε C : ℝ}

theorem split (hθ : 0 < θ) (hθ' : θ < 1/8) (hR : 1 ≤ R)
    (ht : t = 1 + (chain L).mean) (htK : t = K * R)
    (hE : energy L ≤ R * (chain L).mean) (hK : (2/θ)^2 ≤ K) :
    ∃ (U S : List Factor) (Dstar : ℝ), L = U ++ S ∧ 1 ≤ Dstar ∧ Dstar^2 * K = t^2 ∧
      (1-2*θ)*t ≤ 1 + (chain U).mean ∧ θ*t ≤ (chain S).mean ∧ Limited U Dstar := by
  let Dstar := Real.sqrt (R*t)
  have ht1 : 1 ≤ t := by rw [ht]; exact le_add_of_nonneg_right (mean_nonneg _)
  have ht' := zero_lt_one.trans_le ht1
  have hr := zero_lt_one.trans_le hR
  have hD : 1 ≤ Dstar := Real.one_le_sqrt.mpr (one_le_mul_of_one_le_of_one_le hR ht1)
  have hd := zero_le_one.trans hD
  have hsq : Dstar^2 = R*t := Real.sq_sqrt (by positivity)
  have hdk : Dstar^2 * K = t^2 := by rw [hsq, htK]; ring
  have hsmall : 2*Dstar ≤ θ*t := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [div_pow, div_le_iff₀ (by positivity)] at hK
    rw [mul_pow, mul_pow, ← hdk]
    linarith only [mul_le_mul_of_nonneg_right hK (sq_nonneg Dstar)]
  have hl : Limited L Dstar := by
    apply limited_of_energy hd
    rw [hsq]
    exact hE.trans (mul_le_mul_of_nonneg_left (by linarith only [ht]) hr.le)
  have hfit : (1-2*θ)*t ≤ (chain L).mean := by linarith only [hD, hsmall, ht]
  obtain ⟨U, S, he, hlo, hhi⟩ := take_group hl.1 (mul_pos (by linarith only [hθ']) ht') hfit
  refine ⟨U, S, Dstar, he, hD, hdk, hlo.trans (le_add_of_nonneg_left zero_le_one), ?_,
    hl.sublist (he ▸ List.sublist_append_left U S)⟩
  rw [he, mean_append] at ht
  linarith only [hD, hsmall, hhi, ht]

theorem main_cost (he : 0 < ε) (hθ : θ < 1/8) (hv : 0 < v) (hlo : (1-2*θ)*t ≤ v) :
    t * ((1+ε)/v) ≤ (1+ε)/(1-2*θ) := by
  rw [← mul_div_assoc, div_le_div_iff₀ hv (by linarith)]
  linarith only [mul_le_mul_of_nonneg_left hlo (by positivity : 0 ≤ 1+ε)]

theorem repair_cost (hC : 0 < C) (hθ : θ < 1/8) (ht : 0 < t) (hv : 0 < v)
    (hlo : (1-2*θ)*t ≤ v) (hD : 0 ≤ Dstar) (hK : 0 < K) (hdk : Dstar^2 * K = t^2)
    (hp : 0 ≤ p) (htp : t*p ≤ K^2) :
    t * (C * (Dstar/v)^6 * p) ≤ 64*C/K := by
  have hhalf : t ≤ 2*v := by
    linarith only [hlo, ht, mul_lt_mul_of_pos_right hθ ht]
  have hratio : Dstar/v ≤ 2*Dstar/t := by
    rw [div_le_div_iff₀ hv ht]
    linarith only [mul_le_mul_of_nonneg_left hhalf hD]
  have heq : (2*Dstar/t)^2 = 4/K := by
    rw [div_pow, div_eq_div_iff (by positivity) hK.ne']
    linarith only [hdk]
  calc
    _ = C * (Dstar/v)^6 * (t*p) := by ring
    _ ≤ C * (2*Dstar/t)^6 * K^2 := by gcongr
    _ = _ := by
      rw [show (6 : ℕ) = 2*3 by rfl, pow_mul, heq]
      field_simp
      ring

end Expo

/-- Finite upper bound in the large-`K` regime (`K = (1 + μ) / R`, `D_* = √(R (1 + μ))`)
used to prove Proposition 5 (Section 7.2). -/
theorem density_expo (ε : ℝ) (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ θ : ℝ, 0 < θ → θ < 1/8 → ∀ R : ℝ, 1 ≤ R →
      ∀ L : List Factor, energy L ≤ R * (chain L).mean →
      let t := 1 + (chain L).mean
      let K := t/R
      (2/θ)^2 ≤ K →
      (chain L).density ≤ (1+ε)/(1-2*θ) + C/K + K^2 * Real.exp (-(θ^2/2)*K) +
        t * Real.exp (-(chain L).mean / R) * Real.exp (K * Real.exp (-K)) := by
  obtain ⟨C, hC, hd⟩ := demand_bound ε he 6
  refine ⟨64*C, by positivity, ?_⟩
  intro θ hθ hθ' R hR L hE t K hK
  have hr := zero_lt_one.trans_le hR
  have ht : 0 < t := add_pos_of_pos_of_nonneg one_pos (mean_nonneg _)
  have hk : 1 ≤ K :=
    (one_le_pow₀ ((one_le_div hθ).mpr (by linarith only [hθ']))).trans hK
  have htK : t = K * R := (div_mul_cancel₀ _ hr.ne').symm
  obtain ⟨U, S, Dstar, hL, hD, hdk, hlo, hS, hu⟩ := Expo.split hθ hθ' hR rfl htK hE hK
  obtain ⟨p, hp, hp', htp, hs, hf⟩ := Expo.choose_probability U S hθ hθ' hr hk
    (by rw [← hL]) htK hS (by rw [← hL]; exact hE)
  have hv := add_pos_of_pos_of_nonneg one_pos (chain U).mean_nonneg
  have hm := frac_mark_box (chain U) (chain S) hp hp'
    (by positivity : 0 ≤ (1+ε)/(1+(chain U).mean))
    (by positivity : 0 ≤ C*(Dstar/(1+(chain U).mean))^6)
    (fun T => hd Dstar hD U hu (reserve (chain S) T))
  change t * (chain L).frac ≤ _
  rw [hL, (chain_append U S).frac]
  refine (mul_le_mul_of_nonneg_left hm ht.le).trans ?_
  rw [mul_add, mul_add, mul_add]
  exact add_le_add (add_le_add (add_le_add (Expo.main_cost he hθ' hv hlo)
    (Expo.repair_cost hC hθ' ht hv hlo (zero_le_one.trans hD)
      (zero_lt_one.trans_le hk) hdk hp htp)) hs) hf

end ADCP.Mixed.Factor
