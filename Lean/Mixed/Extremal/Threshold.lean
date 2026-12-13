import Mixed.Extremal.Upper

/-!
# Exact logarithmic threshold for uniform degree caps `C(Λ, D)` (Section 6, Corollary 6(a))

Uniform convergence `D(H) → 1` over `C(Λ, D)` holds if and only if
`Λ / D - log(1 + Λ) → +∞` (eq. (6.13) (`eq:cap-limit`)).
-/

noncomputable section
namespace ADCP.Mixed
open Finset
open scoped Classical BigOperators
open Factor Filter Real Envelope
open scoped Topology

variable {ι : Type*} {l : Filter ι}

/-- Every attainable value in the row tends uniformly to one. -/
def UniformLimit (S : ι → Set ℝ) (l : Filter ι) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in l, ∀ d ∈ S n, |d-1| < ε

theorem UniformLimit.sup {S : ι → Set ℝ} (h : UniformLimit S l)
    (hne : ∀ᶠ n in l, (S n).Nonempty) (hb : ∀ᶠ n in l, BddAbove (S n)) :
    Tendsto (fun n => sSup (S n)) l (𝓝 1) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  filter_upwards [h (ε/2) (by positivity),hne,hb] with n hu hn hbn
  have hi : sSup (S n) ≤ 1+ε/2 :=
    csSup_le hn fun d hd => by linarith only [(abs_lt.mp (hu d hd)).2]
  obtain ⟨d,hd⟩ := hn
  have hlo := le_csSup hbn hd
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith only [he,hi,hlo,(abs_lt.mp (hu d hd)).1]

theorem UniformLimit.inf {S : ι → Set ℝ} (h : UniformLimit S l)
    (hne : ∀ᶠ n in l, (S n).Nonempty) (hb : ∀ᶠ n in l, BddBelow (S n)) :
    Tendsto (fun n => sInf (S n)) l (𝓝 1) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  filter_upwards [h (ε/2) (by positivity),hne,hb] with n hu hn hbn
  have hlo : 1-ε/2 ≤ sInf (S n) :=
    le_csInf hn fun d hd => by linarith only [(abs_lt.mp (hu d hd)).1]
  obtain ⟨d,hd⟩ := hn
  have hi := csInf_le hbn hd
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith only [he,hi,hlo,(abs_lt.mp (hu d hd)).2]

theorem ratio_one {f g : ι → ℝ} (hp : ∀ᶠ n in l, 0 < g n)
    (hr : Tendsto (fun n => f n / g n) l (𝓝 1)) :
    Tendsto f l (𝓝 1) ↔ Tendsto g l (𝓝 1) := by
  constructor
  · intro hf
    have h := hf.div hr one_ne_zero
    rw [div_one] at h
    refine h.congr' ?_
    filter_upwards [hf.eventually_const_lt zero_lt_one] with i hi
    exact div_div_cancel₀ (hi.ne')
  · intro hg
    have h := hr.mul hg
    rw [one_mul] at h
    refine h.congr' ?_
    filter_upwards [hp] with i hi
    exact div_mul_cancel₀ _ hi.ne'

theorem upperModel_limit {μ R : ι → ℝ} (hm : ∀ᶠ n in l, 0 ≤ μ n) :
    Tendsto (fun n => upperModel (μ n) (R n)) l (𝓝 1) ↔
    Tendsto (fun n => μ n/R n - log (1+μ n)) l atTop := by
  have hx : ∀ᶠ n in l, upperModel (μ n) (R n) =
      1 + exp (-(μ n/R n - log (1+μ n))) := by
    filter_upwards [hm] with n hn
    rw [upperModel,neg_sub,sub_eq_add_neg,exp_add,exp_log (by positivity)]
  constructor
  · intro h
    refine tendsto_atTop.mpr fun b => ?_
    filter_upwards [hx,h.eventually_lt_const (lt_add_of_pos_right 1 (exp_pos (-b)))] with n he ht
    rw [he,add_lt_add_iff_left,exp_lt_exp,neg_lt_neg_iff] at ht
    exact ht.le
  · intro h
    have hz := (tendsto_exp_neg_atTop_nhds_zero.comp h).const_add 1
    rw [add_zero] at hz
    exact hz.congr' (hx.mono fun _ h => h.symm)

theorem cap_threshold (μ : ι → ℝ) (D : ι → ℕ)
    (hm : Tendsto μ l atTop) (hq : ∀ᶠ n in l, RationalRate (μ n))
    (hd : ∀ᶠ n in l, 1 ≤ D n) :
    UniformLimit (fun n => capRange (μ n) (D n)) l ↔
    Tendsto (fun n => μ n / D n - log (1+μ n)) l atTop := by
  have h₀ := hq.mono (fun _ h => h.nonneg)
  have hp : ∀ᶠ n in l, 0 < upperModel (μ n) (D n) :=
    h₀.mono fun _ h => upperModel_pos h _
  have hs : Tendsto (fun n => sSup (capRange (μ n) (D n))) l (𝓝 1) ↔
      Tendsto (fun n => μ n / D n - log (1+μ n)) l atTop :=
    (ratio_one hp (cap_supremum μ hm hq D hd)).trans (upperModel_limit h₀)
  constructor
  · intro h
    refine hs.mp (h.sup ?_ (Eventually.of_forall (fun _ => capRange_bddAbove _ _)))
    filter_upwards [hq,hd] with n hn hh
    exact cap_ne hn (by exact_mod_cast hh)
  intro h ε he
  have hx := (hs.mpr h).eventually_lt_const (by linarith : (1:ℝ) < 1+ε)
  filter_upwards [hx,h₀,hd,h.eventually (eventually_ge_atTop (1/ε))] with n hb hn hD hy
  intro d had
  have hhi := (le_csSup (capRange_bddAbove _ _) had).trans_lt hb
  have hdp : (0:ℝ) < D n := by exact_mod_cast (hD : 0 < D n)
  have hl : 1/ε ≤ μ n / D n :=
    hy.trans (sub_le_self _ (log_nonneg (by linarith)))
  have hlow : (D n:ℝ)/(1+μ n) < ε := by
    rw [div_le_div_iff₀ he hdp] at hl
    rw [div_lt_iff₀ (by positivity)]
    linarith
  obtain ⟨L,hL,hc,rfl⟩ := had
  have ha := density_lower_cap hdp.le L hc
  rw [hL] at ha
  rw [abs_lt]
  constructor <;> linarith only [ha,hhi,hlow]

end ADCP.Mixed
