import Mixed.Surplus.SavingsBound
import Mixed.Extremal.Envelope
import Mixed.Surplus.Lower

/-!
# Uniform approximation of the surplus term

Truncating the total surplus and omitting one small group introduces an
error bounded by the exponential tail plus the cutoff divided by the
number of groups.
-/

noncomputable section
namespace ADCP.Mixed
open Finset
open scoped Classical BigOperators
open Filter Real Factor
open scoped Topology

namespace Savings

theorem cutoff {M H : ℝ} {N : ℕ} (hM : 0 ≤ M) (hH : 0 ≤ H) (hN : 0 < N) :
    exp (-min M (H*((N:ℝ)-1)/N)) ≤ exp (-H) + exp (-M) + M/N := by
  have hn : 0 < (N:ℝ) := Nat.cast_pos.mpr hN
  have hn' : 1 ≤ (N:ℝ) := by exact_mod_cast hN
  let x := min M H
  let y := min M (H*((N:ℝ)-1)/N)
  have hx : exp (-x) ≤ exp (-H)+exp (-M) := by
    unfold x
    rcases le_total M H with h|h
    · rw [min_eq_left h]
      exact le_add_of_nonneg_left (exp_pos _).le
    · rw [min_eq_right h]
      exact le_add_of_nonneg_right (exp_pos _).le
  have hy : 0 ≤ y := le_min hM (div_nonneg
    (mul_nonneg hH (sub_nonneg.mpr hn')) hn.le)
  have hl : x - M/N ≤ y := by
    refine le_min (le_trans (sub_le_self _ (by positivity)) (min_le_left _ _)) ?_
    have hx' : x ≤ M := min_le_left _ _
    have hx'' : x ≤ H := min_le_right _ _
    have hw := mul_le_mul_of_nonneg_right hx'' (sub_nonneg.mpr hn')
    rw [le_div_iff₀ hn, sub_mul, div_mul_cancel₀ _ hn.ne']
    linarith only [hx',hw]
  have hb := (show 1 - M/N ≤ 1-(x-y) by linarith only [hl]).trans (one_sub_le_exp_neg (x-y))
  have hz := mul_le_mul_of_nonneg_right hb (exp_pos (-y)).le
  rw [← exp_add, show -(x-y)+ -y = -x by ring] at hz
  have hu := mul_le_of_le_one_right (div_nonneg hM hn.le) (exp_le_one_iff.mpr (neg_nonpos.mpr hy))
  change exp (-y) ≤ _
  linarith only [hx,hz,hu]

theorem parameters {ε : ℝ} (he : 0 < ε) :
    ∃ (M : ℝ) (N : ℕ) (θ : ℝ), 0 ≤ M ∧ 0 < N ∧ 0 < θ ∧ θ < 1/16 ∧
      4*(N:ℝ)*θ ≤ 1 ∧ exp (-M)+M/N+8*θ ≤ ε := by
  obtain ⟨M,hM,hm⟩ := ((eventually_ge_atTop (0:ℝ)).and
    (tendsto_exp_neg_atTop_nhds_zero.eventually_lt_const
      (by positivity : (0:ℝ)<ε/3))).exists
  obtain ⟨N,hn⟩ := exists_nat_gt (M/(ε/3))
  have hn' : (0:ℝ)<N := (by positivity : (0:ℝ) ≤ M/(ε/3)).trans_lt hn
  have hN := Nat.cast_pos.mp hn'
  have hu : M/N < ε/3 := by rwa [div_lt_iff₀ hn', ← div_lt_iff₀' (by positivity)]
  let θ := min (min (1/32) (ε/24)) (1/(4*N : ℝ))
  have hθ : 0 < θ := by unfold θ; positivity
  have hlo : θ ≤ 1/(4*N : ℝ) := min_le_right _ _
  have hhi : θ ≤ min (1/32) (ε/24) := min_le_left _ _
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp hhi
  exact ⟨M,N,θ,hM,hN,hθ,by linarith,(le_div_iff₀' (by positivity)).mp hlo,by linarith⟩

end Savings
end ADCP.Mixed
