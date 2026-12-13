import Mixed.Surplus.Budget

/-!
# Factor-level surplus criterion for asymptotic optimality (Section 8, Theorem 7)

Under the second-moment gap `d̄(H)^2 / E₂(H) - log(1 + d̄(H)) → +∞`, the sum of
individual factor open-neighborhood surpluses `S_δ(H) = S_H((1 + δ) (1 + d̄(H)))`
characterizes convergence `D(H) → 1`.
-/

noncomputable section
namespace ADCP.Mixed
open Finset
open scoped Classical BigOperators
open Filter Real Factor
open scoped Topology

/-- Factor-level surplus sum `S_δ(H) = S_H((1 + δ) (1 + d̄(H)))` (Section 8, eq. (8.1) (`eq:surplus`)). -/
def surplusAt (L : List Factor) (δ : ℝ) : ℝ :=
  totalSurplus L ((1+δ)*(1+(chain L).mean))

/-- Compatibility alias for `surplusAt` (`S_δ(H)`). -/
abbrev excessAt (L : List Factor) (δ : ℝ) : ℝ :=
  surplusAt L δ

variable {ι : Type*} {l : Filter ι} {L : ι → List Factor} {R : ι → ℝ}

/-- Proposition 7 (Section 8.3, eq. (8.8) (`eq:saving`)): asymptotic saving from `S_δ(H)`. -/
theorem Budget.savings (h : Budget L R l) {δ ε : ℝ} (hδ : 0 < δ) (he : 0 < ε) :
    ∀ᶠ n in l, (chain (L n)).density ≤
      1 - δ/(1+δ)*(1-exp (-surplusAt (L n) δ)) + ε := by
  obtain ⟨M,N,θ,hM,hN,hθ,hθ',hN',hl⟩ := Savings.parameters (show 0 < ε/2 by positivity)
  obtain ⟨C,_,hc⟩ := Savings.bound θ hθ hθ'
  filter_upwards [h.valid,h.bound,h.large.eventually (eventually_ge_atTop (((4*M+5)/θ)^2)),
    (h.remainder hθ C).eventually_le_const (by positivity : 0 < ε/2)]
    with n hr hb hk hd
  have hx := hc M hM N hN hN' δ hδ (R n) hr (L n) hb hk
  let S_δ := surplusAt (L n) δ
  have hh : 0 ≤ S_δ := totalSurplus_nonneg _ _
  have hy := mul_le_mul_of_nonneg_left (Savings.cutoff hM hh hN)
    (by positivity : 0 ≤ δ/(1+δ))
  have hz := mul_le_of_le_one_left (by positivity : 0 ≤ exp (-M)+M/N)
    ((div_le_one (by positivity : 0 < 1+δ)).mpr (by linarith) : δ/(1+δ) ≤ 1)
  dsimp only [S_δ,surplusAt] at hx hd hy ⊢
  linarith only [hx,hd,hy,hz,hl]

theorem Budget.necessary (h : Budget L R l)
    (hc : Tendsto (fun n => (chain (L n)).density) l (𝓝 1))
    (δ : ℝ) (hδ : 0 < δ) :
    Tendsto (fun n => surplusAt (L n) δ) l (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  let c := δ/(1+δ)*(1-exp (-ε))
  have hε : exp (-ε) < 1 := exp_lt_one_iff.mpr (by linarith)
  have cp : 0 < c := mul_pos (by positivity) (sub_pos.mpr hε)
  filter_upwards [h.savings hδ (by positivity : 0 < c/2),
    hc.eventually_const_lt (by linarith only [cp] : 1-c/2 < 1)] with n hn hm
  have hx : 0 ≤ surplusAt (L n) δ := totalSurplus_nonneg _ _
  rw [Real.dist_eq,sub_zero,abs_of_nonneg hx]
  by_contra! hh
  have hy : c ≤ δ/(1+δ)*(1-exp (-surplusAt (L n) δ)) :=
    mul_le_mul_of_nonneg_left (sub_le_sub_left
      (exp_le_exp.mpr (neg_le_neg hh)) 1) (by positivity)
  linarith only [hn,hm,hy]

theorem suffices_small
    (hs : Tendsto (fun n => energy (L n)/(1+(chain (L n)).mean)^2) l (𝓝 0))
    (hh : ∀ δ : ℝ, 0 < δ → Tendsto (fun n => surplusAt (L n) δ) l (𝓝 0))
    {ε : ℝ} (he : 0 < ε) : ∀ᶠ n in l, 1-ε < (chain (L n)).density := by
  let δ := ε/4
  have hδ : 0 < δ := by unfold δ; positivity
  have hd := (hs.const_mul (8/δ^2)).add (hh δ hδ)
  rw [mul_zero,zero_add] at hd
  filter_upwards [hd.eventually_lt_const hδ] with n hn
  have hl := lower_density_surplus_delta (L n) hδ
  rw [← mul_lt_mul_iff_right₀ (by positivity : 0 < 1+δ)]
  unfold surplusAt δ at hn
  unfold δ at hl ⊢
  linarith only [hn,hl,he,sq_nonneg ε]

theorem surplus_criterion (h : Budget L R l) :
    Tendsto (fun n => (chain (L n)).density) l (𝓝 1) ↔
    ∀ δ : ℝ, 0 < δ → Tendsto (fun n => surplusAt (L n) δ) l (𝓝 0) := by
  refine ⟨h.necessary,fun hh => Metric.tendsto_nhds.mpr fun ε he => ?_⟩
  filter_upwards [suffices_small h.small hh he,
    h.savings zero_lt_one (by positivity : 0 < ε/2)] with n hl hu
  have hz : 0 ≤ surplusAt (L n) 1 := totalSurplus_nonneg _ _
  have hs := exp_le_one_iff.mpr (neg_nonpos.mpr hz)
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith only [hl,hu,hs,he]

/-- The criterion stated solely in terms of degrees and neighborhoods.
No upper bound on the order of an individual factor is imposed. -/
theorem surplus_criterion_energy
    (hm : Tendsto (fun n => (chain (L n)).mean) l atTop)
    (hc : Tendsto (fun n => (chain (L n)).mean^2/energy (L n) -
      log (1+(chain (L n)).mean)) l atTop) :
    Tendsto (fun n => (chain (L n)).density) l (𝓝 1) ↔
    ∀ δ : ℝ, 0 < δ → Tendsto (fun n =>
      totalSurplus (L n) ((1+δ)*(1+(chain (L n)).mean))) l (𝓝 0) := by
  refine surplus_criterion (R := fun n => energy (L n)/(chain (L n)).mean) ⟨?_,?_,?_⟩
  · filter_upwards [hm.eventually (eventually_gt_atTop 0)] with n hn
    rw [one_le_div hn,← sub_nonneg,← expect_wordExcess]
    exact expect_nonneg fun _ _ => wordExcess_nonneg _ _
  · filter_upwards [hm.eventually (eventually_gt_atTop 0)] with n hn
    exact (div_mul_cancel₀ _ hn.ne').symm.le
  · refine hc.congr fun n => ?_
    rw [div_div_eq_mul_div,sq]

end ADCP.Mixed
