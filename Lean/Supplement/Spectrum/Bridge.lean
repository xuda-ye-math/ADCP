import Supplement.Bridge.Limit

/-!
# Approximating an arbitrary target above one

Round the inverse affine expression before using the additive limit.
The rounding error depends only on the dimension, including for
unbounded targets.
-/

noncomputable section
namespace ACPD.Mixed.Bridge
open Filter
open scoped Topology

private theorem uniform_error {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ m : ℕ, n ≤ m →
      |normalizedDominationDensity (joined m) n -
       (1 + (n:ℝ)*((m:ℝ)+1)/2) / (2^n * (2*(n:ℝ)+1)) - 1| < ε := by
  have h₁ : Tendsto (@Prod.fst ℕ ℕ) atTop atTop :=
    tendsto_atTop.mpr fun a => eventually_atTop.mpr ⟨(a,a),fun _ h => h.1⟩
  have h₂ : Tendsto (@Prod.snd ℕ ℕ) atTop atTop :=
    tendsto_atTop.mpr fun a => eventually_atTop.mpr ⟨(a,a),fun _ h => h.2⟩
  obtain ⟨N,hN⟩ := eventually_atTop_prod_self.mp
    (Metric.tendsto_nhds.mp (bridge_density h₁ h₂) ε he)
  exact eventually_atTop.mpr ⟨N,fun n hn m hm => by
    simpa only [Real.dist_eq] using hN m n (hn.trans hm) hn⟩

private theorem mesh :
    Tendsto (fun n : ℕ => ((n:ℝ)+2) / 2^n) atTop (𝓝 0) := by
  have hn := tendsto_pow_const_mul_const_pow_of_lt_one 1
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  have hc := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).const_mul 2
  simpa only [zero_add, mul_zero, pow_one, div_pow, one_pow, add_div, mul_one_div]
    using hn.add hc

private theorem rounding (n : ℕ) (hn : 0 < n) (r : ℝ) (hr : 1 ≤ r) :
    ∃ m : ℕ, n ≤ m ∧
      |1 + (1 + (n:ℝ)*((m:ℝ)+1)/2) / (2^n * (2*(n:ℝ)+1)) - r| ≤
      ((n:ℝ)+2) / 2^n := by
  let X := 2*(r-1)*(2:ℝ)^n*(2*(n:ℝ)+1) / n
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  have hx₀ : 0 ≤ X := by
    have hr' := sub_nonneg.mpr hr
    unfold X
    positivity
  have hx : X*n = 2*(r-1)*(2:ℝ)^n*(2*(n:ℝ)+1) := div_mul_cancel₀ _ hn'.ne'
  let m := n + ⌈X⌉₊
  have h₁ : X ≤ (m:ℝ) := (Nat.le_ceil _).trans
    (Nat.cast_le.mpr (Nat.le_add_left _ _))
  have h₂ : (m:ℝ) ≤ X+n+1 := by
    unfold m
    rw [Nat.cast_add]
    linarith only [Nat.ceil_lt_add_one hx₀]
  refine ⟨m,Nat.le_add_right _ _,?_⟩
  have he : 1 + (1 + (n:ℝ)*((m:ℝ)+1)/2) / (2^n * (2*(n:ℝ)+1)) - r =
      (1 + n*((m:ℝ)-X+1)/2) / (2^n * (2*(n:ℝ)+1)) := by
    field_simp
    linarith only [hx]
  rw [he, abs_of_nonneg (by have := sub_nonneg.mpr h₁; positivity),
    div_le_div_iff₀ (by positivity) (by positivity)]
  rw [mul_left_comm (_+2), mul_comm _ ((2:ℝ)^n)]
  exact mul_le_mul_of_nonneg_left (by nlinarith [mul_le_mul_of_nonneg_left h₂ hn'.le])
    (by positivity)

theorem uniform_bridge_approximation {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ r : ℝ, 1 ≤ r →
      ∃ m : ℕ, n ≤ m ∧ (joined m).Connected ∧
        |normalizedDominationDensity (joined m) n - r| < ε := by
  have hh : 0 < ε/2 := by positivity
  filter_upwards [uniform_error hh, mesh.eventually_lt_const hh, eventually_gt_atTop 0]
    with n h₁ h₂ hn r hr
  obtain ⟨m,hm,hd⟩ := rounding n hn r hr
  have : NeZero m := ⟨(hn.trans_le hm).ne'⟩
  refine ⟨m,hm,connected m,?_⟩
  obtain ⟨ha,hb⟩ := abs_lt.mp (h₁ m hm)
  obtain ⟨hc,hd⟩ := abs_lt.mp (hd.trans_lt h₂)
  rw [abs_lt]
  constructor <;> linarith only [ha,hb,hc,hd]

end ACPD.Mixed.Bridge
