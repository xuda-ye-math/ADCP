import Mixed.Examples.Star
import Mixed.Extremal.LowerModel
import Mixed.Extremal.Threshold

/-!
# Sharp lower envelope over `M(Λ, R)` and second-moment threshold (Section 6, Theorem 5 & Corollary 6(b))

Proves `inf_{H ∈ M(Λ, R)} D(H) ~ f(R - 1)` uniformly in `R ≥ 1` (Theorem 5) and
the uniform convergence threshold `R → 1` (Corollary 6(b)).
-/

noncomputable section
namespace ADCP.Mixed
open Finset
open scoped Classical BigOperators
open Factor Filter Real Envelope
open scoped Topology

theorem uniform_infimum (ε : ℝ) (he : 0 < ε) :
    ∃ T : ℝ, 1 ≤ T ∧ ∀ μ : ℝ, T ≤ μ → RationalRate μ → ∀ s : ℝ, 0 ≤ s →
      (1-ε)*lowerModel s ≤ sInf (momentRange μ (1+s)) ∧
      sInf (momentRange μ (1+s)) ≤ (1+ε)*lowerModel s := by
  obtain ⟨U,hu,h⟩ := uniform_lower ε he
  obtain ⟨V,_,hv⟩ := star_extremal ε he
  refine ⟨max U V,hu.trans (le_max_left _ _),fun μ hm hq s hs => ?_⟩
  obtain ⟨hu',hv'⟩ := max_le_iff.mp hm
  obtain ⟨d,hd,hb⟩ := hv μ hv' hq s hs
  refine ⟨le_csInf ⟨d,hd⟩ ?_, (csInf_le (momentRange_bddBelow _ _) hd).trans hb⟩
  rintro z ⟨L,rfl,hE,rfl⟩
  exact h L hu' s hs hE

variable {ι : Type*} {l : Filter ι}

theorem moment_infimum (μ : ι → ℝ) (hm : Tendsto μ l atTop)
    (hq : ∀ᶠ n in l, RationalRate (μ n))
    (s : ι → ℝ) (hs : ∀ᶠ n in l, 0 ≤ s n) :
    Tendsto (fun n => sInf (momentRange (μ n) (1+s n)) / lowerModel (s n)) l (𝓝 1) := by
  refine relative_tendsto (f := fun n => sInf (momentRange (μ n) (1+s n)))
    (g := fun n => lowerModel (s n)) (Eventually.of_forall (fun _ => lowerModel_pos _))
    fun ε he => ?_
  obtain ⟨T,_,h⟩ := uniform_infimum ε he
  filter_upwards [hm.eventually (eventually_ge_atTop T),hq,hs] with n hn ha hb
  exact h (μ n) hn ha (s n) hb

private theorem limited_upperModel {μ R : ι → ℝ} (hm : Tendsto μ l atTop)
    (hr : ∀ᶠ n in l, 1 ≤ R n ∧ R n ≤ 2) :
    Tendsto (fun n => upperModel (μ n) (R n)) l (𝓝 1) := by
  have hx := hm.const_mul_atTop (by norm_num : (0:ℝ) < 1/2)
  have h := (tendsto_exp_neg_atTop_nhds_zero.add
    ((tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).const_mul 2)).comp hx
  simp only [mul_zero,add_zero,Function.comp_def,pow_one] at h
  have h₀ := h.const_add 1
  rw [add_zero] at h₀
  refine tendsto_const_nhds.squeeze' h₀ ?_ ?_
  · filter_upwards [hm.eventually (eventually_ge_atTop 0)] with n hn
    exact le_add_of_nonneg_right (by positivity : 0 ≤ (1+μ n)*exp (-(μ n/R n)))
  · filter_upwards [hm.eventually (eventually_ge_atTop 0),hr] with n hn hb
    obtain ⟨h₁,h₂⟩ := hb
    have hy : 1/2*μ n ≤ μ n / R n :=
      le_trans (by linarith : 1/2*μ n ≤ μ n / 2)
        (div_le_div_of_nonneg_left hn (by positivity) h₂)
    refine add_le_add le_rfl ?_
    refine (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (neg_le_neg hy))
      (by positivity : (0:ℝ) ≤ 1+μ n)).trans_eq ?_
    ring

theorem moment_threshold (μ s : ι → ℝ) (hm : Tendsto μ l atTop)
    (hq : ∀ᶠ n in l, RationalRate (μ n)) (hs : ∀ᶠ n in l, 0 ≤ s n) :
    UniformLimit (fun n => momentRange (μ n) (1+s n)) l ↔ Tendsto s l (𝓝 0) := by
  have hr : ∀ᶠ n in l, 1 ≤ 1+s n := hs.mono fun _ hn => le_add_of_nonneg_right hn
  constructor
  · intro h
    have hne := (hq.and hr).mono (fun n h => moment_ne h.1 h.2)
    have h₁ := h.inf hne (Eventually.of_forall (fun _ => momentRange_bddBelow _ _))
    have h₂ := (ratio_one (g := fun n => lowerModel (s n))
      (Eventually.of_forall (fun _ => lowerModel_pos _)) (moment_infimum μ hm hq s hs)).mp h₁
    have h₃ := (h₂.const_sub 1).const_mul 4
    rw [sub_self,mul_zero] at h₃
    refine h₃.congr' ?_
    filter_upwards [h₂.eventually_const_lt (by norm_num : (1:ℝ)/2 < 1)] with n hn
    unfold lowerModel at hn ⊢
    split_ifs with hns
    · ring
    · rw [ite_eq_right hns] at hn
      exact ((one_div_le_one_div_of_le (by norm_num) (le_of_not_ge hns)) |>.not_gt hn).elim
  · intro h
    have hx := limited_upperModel (R := fun n => 1+s n) hm
      (hr.and ((h.const_add 1).eventually_le_const (by norm_num : (1:ℝ)+0 < 2)))
    have hy := (ratio_one (g := fun n => upperModel (μ n) (1+s n))
      (hq.mono fun _ hn => upperModel_pos hn.nonneg _)
      (moment_supremum μ hm hq _ hr)).mpr hx
    have hz := (tendsto_const_nhds (x := (1:ℝ))).div (h.const_add 1) (by norm_num)
    simp only [add_zero,div_one,Pi.div_def] at hz
    intro ε he
    filter_upwards [hy.eventually_lt_const (lt_add_of_pos_right 1 he),
      hz.eventually_const_lt (sub_lt_self 1 he),hs] with n hhi hlo hn
    intro d hd
    have hui := (le_csSup (momentRange_bddAbove _ _) hd).trans_lt hhi
    obtain ⟨L,hL,he',rfl⟩ := hd
    rw [← hL] at he'
    have hli := hlo.trans_le (lower_density_budget L hn he')
    rw [abs_lt]
    constructor <;> linarith only [hli,hui]

end ADCP.Mixed
