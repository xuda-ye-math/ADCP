import Mixed.Bounds.Expo
import Mixed.Extremal.Rounding

/-!
# Sharp upper envelopes over `C(Λ, D)` and `M(Λ, R)` (Section 6, Theorem 5)

Proves `sup_{H ∈ C(Λ, D)} D(H) ~ u(Λ, D)` and `sup_{H ∈ M(Λ, R)} D(H) ~ u(Λ, R)`
uniformly over integers `D ≥ 1` and reals `R ≥ 1` as `Λ → ∞` through rationals.
-/

noncomputable section
namespace ADCP.Mixed
open Finset
open scoped Classical BigOperators
open Filter Factor Real Envelope
open scoped Topology Asymptotics

/-- A one-sided bound for an arbitrary individual product. -/
theorem uniform_upper (ε : ℝ) (he : 0 < ε) :
    ∃ T : ℝ, 0 < T ∧ ∀ L : List Factor, T ≤ (chain L).mean →
      ∀ R : ℝ, 1 ≤ R → energy L ≤ R * (chain L).mean →
      (chain L).density ≤ (1+ε) * upperModel (chain L).mean R := by
  obtain ⟨θ,hθ,hθ',hθ''⟩ := Envelope.select he
  obtain ⟨C,_,hh⟩ := density_expo θ hθ
  obtain ⟨M,hM,hM',hbig⟩ := Envelope.large hθ he hθ'' C
  obtain ⟨T,hT,hsmall⟩ := Envelope.small hM he
  refine ⟨T,hT,fun L hm R hr hE => ?_⟩
  have h₀ := (chain L).mean_nonneg
  have ht : 0 ≤ 1+(chain L).mean := by positivity
  rcases le_total M ((1+(chain L).mean)/R) with hb | hb
  · obtain ⟨h₁,h₂⟩ := hbig _ hb
    have hx := hh θ hθ hθ' R hr L hE (hM'.trans hb)
    rw [neg_div] at hx
    refine (hx.trans (add_le_add h₁ (mul_le_mul_of_nonneg_left h₂ (by positivity)))).trans_eq ?_
    unfold upperModel
    ring
  · obtain ⟨p,hp,hp',hf⟩ := hsmall _ hm R hr hb
    have hl := laplace_chain_le (zero_lt_one.trans_le hr) hp hE
    have hu := ((chain L).frac_mark hp hp').trans ((add_le_add le_rfl
      (mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr hp'))).trans hf)
    refine (mul_le_mul_of_nonneg_left hu ht).trans ?_
    unfold upperModel
    linarith only [he]

/-- Both the best cap and moment-budget upper envelopes occur, up to a
vanishing relative error, already with the same integer cap. -/
theorem uniform_suprema (ε : ℝ) (he : 0 < ε) :
    ∃ T : ℝ, 1 ≤ T ∧ ∀ μ : ℝ, T ≤ μ → RationalRate μ → ∀ R : ℝ, 1 ≤ R →
      (1-ε)*upperModel μ R ≤ sSup (capRange μ ⌊R⌋₊) ∧
      sSup (capRange μ ⌊R⌋₊) ≤ sSup (momentRange μ R) ∧
      sSup (momentRange μ R) ≤ (1+ε)*upperModel μ R := by
  obtain ⟨U,_,hu⟩ := uniform_upper ε he
  obtain ⟨V,hv,h⟩ := gap_uniform he
  refine ⟨max U V,hv.trans (le_max_right _ _),fun μ hm hq R hr => ?_⟩
  obtain ⟨hu',hv'⟩ := max_le_iff.mp hm
  have hd : 1 ≤ ⌊R⌋₊ := Nat.floor_pos.mpr hr
  refine ⟨le_trans ?_ (sup_lower hq (hv.trans hv') hr), ?_, ?_⟩
  · linarith only [h μ hv' R hr]
  · exact csSup_le_csSup (momentRange_bddAbove _ _)
      (cap_ne hq (by exact_mod_cast hd : 1 ≤ (⌊R⌋₊:ℝ)))
      (capRange_subset (Nat.floor_le (zero_le_one.trans hr)))
  · refine csSup_le (moment_ne hq hr) ?_
    rintro d ⟨L,rfl,hL,rfl⟩
    exact hu L hu' R hr hL

theorem relative_tendsto {ι : Type*} {l : Filter ι} {f g : ι → ℝ}
    (hg : ∀ᶠ n in l, 0 < g n)
    (h : ∀ ε : ℝ, 0 < ε →
      ∀ᶠ n in l, (1-ε)*g n ≤ f n ∧ f n ≤ (1+ε)*g n) :
    Tendsto (fun n => f n / g n) l (𝓝 1) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  filter_upwards [hg,h (ε/2) (by positivity)] with n hn h₁
  obtain ⟨h₂,h₃⟩ := h₁
  rw [← le_div_iff₀ hn] at h₂
  rw [← div_le_iff₀ hn] at h₃
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith

variable {ι : Type*} {l : Filter ι} (μ : ι → ℝ)
    (hm : Tendsto μ l atTop) (hq : ∀ᶠ n in l, RationalRate (μ n))

include hm hq in
theorem moment_supremum (R : ι → ℝ) (hr : ∀ᶠ n in l, 1 ≤ R n) :
    Tendsto (fun n => sSup (momentRange (μ n) (R n)) /
      (1+(1+μ n)*exp (-(μ n/R n)))) l (𝓝 1) := by
  refine relative_tendsto (f := fun n => sSup (momentRange (μ n) (R n)))
    (g := fun n => upperModel (μ n) (R n))
    (hq.mono fun n hn => upperModel_pos hn.nonneg _) fun ε he => ?_
  obtain ⟨T,_,h⟩ := uniform_suprema ε he
  filter_upwards [hm.eventually (eventually_ge_atTop T),hq,hr] with n hn ha hb
  obtain ⟨h₁,h₂,h₃⟩ := h (μ n) hn ha (R n) hb
  exact ⟨h₁.trans h₂,h₃⟩

include hm hq in
theorem cap_supremum (D : ι → ℕ) (hd : ∀ᶠ n in l, 1 ≤ D n) :
    Tendsto (fun n => sSup (capRange (μ n) (D n)) /
      (1+(1+μ n)*exp (-(μ n/D n)))) l (𝓝 1) := by
  refine relative_tendsto (f := fun n => sSup (capRange (μ n) (D n)))
    (g := fun n => upperModel (μ n) (D n))
    (hq.mono fun n hn => upperModel_pos hn.nonneg _) fun ε he => ?_
  obtain ⟨T,_,h⟩ := uniform_suprema ε he
  filter_upwards [hm.eventually (eventually_ge_atTop T),hq,hd] with n hn ha hb
  have hx := h (μ n) hn ha (D n) (by exact_mod_cast hb)
  rw [Nat.floor_natCast] at hx
  exact ⟨hx.1,hx.2.1.trans hx.2.2⟩

end ADCP.Mixed
