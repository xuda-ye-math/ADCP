import Supplement.Infimum.Cubes
import Supplement.Infimum.Slack

/-!
# Saturation and nonattainment of the lower extremum (Section 9.1, Proposition 9)

For every rational `μ > 3` and real `R ≥ 1`, any minimizer in `M(μ, R)` must
saturate `E₂(H) = R μ`. In particular, the infimum is unattained for every
irrational `R > 1`.
-/

noncomputable section
namespace ADCP.Mixed
open Factor
open scoped Classical BigOperators

namespace Factor.Min

theorem no_slack {L : List Factor} {μ R : ℝ} (hμ : 3 < μ)
    (h : SlackMinimum L μ R) : False := by
  have hp : 0 < (chain L).mean := by rw [h.mean_eq]; linarith only [hμ]
  obtain ⟨A,hA,ha⟩ := exists_mean_pos hp
  have h' := h.perm (List.perm_cons_erase hA)
  have hall := h'.matching hμ
  have hmatch := hall A List.mem_cons_self
  have hflat := h'.localMinimum.unchanged hmatch ha
  have hm := h'.mean_eq
  rw [chain,mean_box] at hm
  have hW : 2 < (chain (L.erase A)).mean := by
    linarith only [hm,hμ,hmatch.mean_le]
  exact changed_chain (fun B hB => hall B (List.mem_cons_of_mem A hB)) hW hflat

private theorem second_rational (A : Factor) : ∃ q : ℚ, (q : ℝ) = A.second := by
  refine ⟨(∑ x : A.V, ((A.neighbors x).card : ℚ)^2) / Fintype.card A.V,?_⟩
  rw [second,Fintype.expect_eq_sum_div_card]
  unfold deg
  push_cast
  rfl

theorem energy_rational (L : List Factor) : ∃ q : ℚ, (q : ℝ) = energy L := by
  induction L with
  | nil => exact ⟨0,Rat.cast_zero⟩
  | cons A L ih =>
    obtain ⟨q,hq⟩ := ih
    obtain ⟨p,hp⟩ := second_rational A
    exact ⟨p+q,by rw [Rat.cast_add,hp,hq]; rfl⟩

end Factor.Min

/-- At total mean greater than three, every minimizer of the normalized
domination number under a moment bound uses the full budget. -/
theorem moment_minimizer_saturates {μ R : ℝ} (hμ : 3 < μ) {L : List Factor}
    (hm : (chain L).mean = μ) (hE : energy L ≤ R * μ)
    (hmin : (chain L).density = sInf (momentRange μ R)) :
    energy L = R * μ :=
  hE.eq_or_lt.resolve_right fun hs =>
    Factor.Min.no_slack (L := L) (R := R) hμ ⟨hm,hs,hmin⟩

/-- In particular the infimum is not attained for any irrational parameter. -/
theorem moment_inf_not_mem_irrational {μ R : ℝ} (hμ : 3 < μ) (hR : Irrational R) :
    sInf (momentRange μ R) ∉ momentRange μ R := by
  rintro ⟨L,hm,hE,hmin⟩
  have he := moment_minimizer_saturates hμ hm hE hmin
  obtain ⟨q,hq⟩ := Factor.Min.energy_rational L
  obtain ⟨a,b,_,hab⟩ := Factor.Min.mean_rat (chain L)
  let p : ℚ := a / b
  have hp : (p : ℝ) = μ := by rw [← hm,hab]; simp [p]
  have hn : p ≠ 0 := by
    intro hz
    rw [hz,Rat.cast_zero] at hp
    linarith only [hp,hμ]
  apply (hR.mul_ratCast hn).ne_rat q
  rw [hp,hq,he]

end ADCP.Mixed
