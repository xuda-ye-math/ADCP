import Mixed.Surplus.Savings
import Mixed.Surplus.Split

/-!
# A quantitative bound using only the individual factors

A small reserve can be chosen with at most a prescribed fraction of the
total surplus. The other coordinates are used to cover targets cheaply,
then the marking argument treats the residual demand.
-/

noncomputable section
namespace ADCP.Mixed
open Finset
open scoped Classical BigOperators
open Factor Real

namespace Savings

variable {L : List Factor} {θ K t M R r : ℝ} {N : ℕ}

theorem select (hθ : 0 < θ) (hθ' : θ < 1/16) (hM : 0 ≤ M)
    (hN : 0 < N) (hN' : 4*(N:ℝ)*θ ≤ 1)
    (hR : 1 ≤ R) (ht : t = 1+(chain L).mean) (htK : t = K*R)
    (he : energy L ≤ R*(chain L).mean) (hK : ((4*M+5)/θ)^2 ≤ K) (r : ℝ) :
    ∃ (U S : List Factor) (Dstar : ℝ), L.Perm (U++S) ∧
      θ*t ≤ (chain S).mean ∧ (1-2*θ)*t ≤ 1+(chain U).mean ∧
      totalSurplus L r * ((N:ℝ)-1) / N ≤ totalSurplus U r ∧
      1 ≤ Dstar ∧ (4*M+5)*Dstar ≤ θ*t ∧ Dstar^2*K = t^2 ∧ energy U ≤ Dstar^2 := by
  let Dstar := √(R*t)
  have ht₁ : 1 ≤ t := by rw [ht]; exact le_add_of_nonneg_right (mean_nonneg _)
  have hp := zero_lt_one.trans_le ht₁
  have hD : 1 ≤ Dstar := one_le_sqrt.mpr (one_le_mul_of_one_le_of_one_le hR ht₁)
  have hsq : Dstar^2 = R*t := sq_sqrt (by positivity)
  have hdk : Dstar^2*K = t^2 := by rw [hsq,htK]; ring
  have he' : energy L ≤ Dstar^2 := by
    rw [hsq]
    exact he.trans (mul_le_mul_of_nonneg_left (by linarith only [ht]) (by positivity))
  obtain ⟨hd,h₁,h₂⟩ := smaller hM hθ hD hp hdk hK he'
  have hn : (0:ℝ) < N := Nat.cast_pos.mpr hN
  have hfit : (N:ℝ)*(θ*t+Dstar) ≤ (chain L).mean := by
    have ha := mul_le_mul_of_nonneg_left h₁ hn.le
    have hb := mul_le_mul_of_nonneg_right hN' hp.le
    have hc := mul_lt_mul_of_pos_right hθ' hp
    linarith only [hD,h₁,ha,hb,hc,ht]
  obtain ⟨U,S,hperm,hS,hS',hs⟩ :=
    split_surplus L r h₂ (mul_pos hθ hp) hN hfit (zero_le_one.trans hD)
  refine ⟨U,S,Dstar,hperm,hS,?_,(div_le_iff₀ hn).mpr (retained_surplus hperm hs),
    hD,hd,hdk,?_⟩
  · rw [(chain_perm hperm).mean,mean_append] at ht
    linarith only [h₁,hS',ht]
  · rw [energy_perm hperm] at he'
    exact (energy_sublist (List.sublist_append_left _ _)).trans he'

theorem bound (θ : ℝ) (hθ : 0 < θ) (hθ' : θ < 1/16) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℝ, 0 ≤ M → ∀ N : ℕ, 0 < N → 4*(N:ℝ)*θ ≤ 1 →
      ∀ δ : ℝ, 0 < δ → ∀ R : ℝ, 1 ≤ R → ∀ L : List Factor,
      energy L ≤ R*(chain L).mean →
      let t := 1+(chain L).mean
      let K := t/R
      let S_δ := totalSurplus L ((1+δ)*t)
      ((4*M+5)/θ)^2 ≤ K →
      (chain L).density ≤ 1 - δ/(1+δ)*(1-exp (-min M (S_δ*((N:ℝ)-1)/N))) + 8*θ +
        C/K + K^2*exp (-(θ^2/2)*K) +
        t*exp (-(chain L).mean/R)*exp (K*exp (-K)) := by
  obtain ⟨C,hC,hh⟩ := demand_bound θ hθ 6
  refine ⟨64*(64*C),by positivity,?_⟩
  intro M hM N hN hN' δ hδ R hR L he t K S_δ hK
  have hr := zero_lt_one.trans_le hR
  have ht : 0 < t := add_pos_of_pos_of_nonneg one_pos (chain L).mean_nonneg
  have htk : t = K*R := (div_mul_cancel₀ _ hr.ne').symm
  have hk : 1 ≤ K := (one_le_pow₀ ((one_le_div hθ).mpr (by linarith only [hM,hθ']))).trans hK
  let r := (1+δ)*t
  have hrp : 0 < r := by unfold r; positivity
  obtain ⟨U,S,Dstar,hperm,hS,hU,hs,hD,hd,hdk,hE⟩ :=
    select hθ hθ' hM hN hN' hR rfl htk he hK r
  obtain ⟨T,ϱ,hϱ,hϱ',hl,hb,hy⟩ := residual_size hM hrp hD hd hU hE
  have hm := (chain_perm hperm).mean
  obtain ⟨p,hp,hp',htp,hsuf,hfull⟩ :=
    Expo.choose_probability U S hθ (by linarith only [hθ']) hr hk
      (by rw [← hm]) htk hS (by rw [← hm,← energy_perm hperm]; exact he)
  rw [← hm] at hfull
  have hϱ₁ : ϱ ≤ 1 := hϱ'.trans (exp_le_one_iff.mpr
    (neg_nonpos.mpr (le_min hM (totalSurplus_nonneg _ _))))
  have hv := add_pos_of_pos_of_nonneg one_pos (chain T).mean_nonneg
  have h₁ := marked (chain U) (chain S) (chain T) hrp hϱ hϱ₁
    (by positivity : 0 ≤ (1+θ)/(1+(chain T).mean))
    (by positivity : 0 ≤ C*((2*Dstar)/(1+(chain T).mean))^6) hp hp' (hy _)
    (hh _ (by linarith only [hD]) _ hb)
  have hz := hϱ'.trans (exp_le_exp.mpr (neg_le_neg (min_le_min le_rfl hs)))
  have h₂ := principal hδ hθ hθ' ht hv hl hϱ hϱ₁ hz
  have h₃ := Expo.repair_cost (by positivity : 0 < 64*C)
    (by linarith only [hθ'] : 2*θ < 1/8) ht hv hl (zero_le_one.trans hD)
    (zero_lt_one.trans_le hk) hdk hp htp
  rw [show 64*C*(Dstar/(1+(chain T).mean))^6 =
      C*((2*Dstar)/(1+(chain T).mean))^6 by ring] at h₃
  change t*(chain L).frac ≤ _
  rw [(chain_perm hperm).frac,(chain_append _ _).frac]
  refine (mul_le_mul_of_nonneg_left h₁ ht.le).trans ?_
  rw [mul_add,mul_add,mul_add]
  exact add_le_add (add_le_add (add_le_add h₂ h₃) hsuf) hfull

end Savings
end ADCP.Mixed
