import Supplement.Bridge.Gap

/-!
# Connected examples with zero surplus

Each example consists of ordinary powers of a connected graph depending
on the dimension. Even the uninflated surplus vanishes eventually.
-/

noncomputable section
namespace ACPD.Mixed.Bridge
open Hubs Factor Filter Real
open scoped Topology

private def orderAt (c : ℝ) (n : ℕ) : ℕ := ⌈4*c*2^n⌉₊ + 1

private instance (c : ℝ) (n : ℕ) : NeZero (orderAt c n) := ⟨Nat.succ_ne_zero _⟩

private theorem order_ratio {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n => (orderAt c n:ℝ)/2^n) atTop (𝓝 (4*c)) := by
  have h := (tendsto_const_nhds (x := (2:ℝ))).div_atTop
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2))
  have h' := h.const_add (4*c)
  rw [add_zero] at h'
  refine tendsto_const_nhds.squeeze h' (fun n => ?_) (fun n => ?_)
  · rw [le_div_iff₀ (by positivity), orderAt, Nat.cast_add, Nat.cast_one]
    exact (Nat.le_ceil _).trans (le_add_of_nonneg_right zero_le_one)
  rw [div_le_iff₀ (by positivity), orderAt, Nat.cast_add, Nat.cast_one, add_mul,
    div_mul_cancel₀ _ (by positivity)]
  linarith only [Nat.ceil_lt_add_one (show 0 ≤ 4*c*2^n from by positivity)]

private def larger (n : ℕ) : ℕ := (n+1)*2^n

private instance (n : ℕ) : NeZero (larger n) := ⟨by unfold larger; positivity⟩

private theorem larger_ratio : Tendsto (fun n => (larger n:ℝ)/2^n) atTop atTop := by
  refine ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add
    (tendsto_const_nhds (x := (1:ℝ)))).congr fun n => ?_
  simp [larger]

/-- The common features of the examples besides their limiting density. -/
structure Properties (A : ℕ → Factor) : Prop where
  connected : ∀ n, (A n).G.Connected
  large : Tendsto (fun n => (chain (row (A n) n)).mean) atTop atTop
  small : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
    ∀ x, (A n).deg x ≤ ε * (chain (row (A n) n)).mean
  vanishing : ∀ᶠ n in atTop, ∀ δ : ℝ, 0 ≤ δ → surplusAt (row (A n) n) δ = 0
  gap : Tendsto (fun n => (chain (row (A n) n)).mean ^ 2 / energy (row (A n) n) -
    log (1 + (chain (row (A n) n)).mean)) atTop atBot

private theorem properties {m : ℕ → ℕ} [∀ n, NeZero (m n)]
    {b : ℝ} (hb : 0 < b) (h : ∀ᶠ n in atTop, b ≤ (m n:ℝ)/2^n) :
    Properties (fun n => letterGraph (m n)) := by
  have ht := grows hb h
  refine ⟨fun _ => connected _, mean_top, ?_, zero_surplus ht, gap_negative hb h⟩
  intro ε hε
  filter_upwards [(negligible (m := m)).eventually_le_const hε,
    (mean_top (m := m)).eventually (eventually_gt_atTop 0),
    ht.eventually (eventually_ge_atTop 3)] with n hn hp hd
  exact fun x => (degree_le _ hd x).trans ((div_le_iff₀ hp).mp hn)

theorem limit_example (c : ℝ) (hc : 0 < c) :
    ∃ A : ℕ → Factor, Properties A ∧
        Tendsto (fun n => normalizedDominationDensity (A n).G n) atTop (𝓝 (1+c)) :=
  ⟨fun n => letterGraph (orderAt c n),
    properties hc ((order_ratio hc).eventually_const_le (by linarith)),
    prescribed hc (order_ratio hc)⟩

theorem divergent_example :
    ∃ A : ℕ → Factor, Properties A ∧
        Tendsto (fun n => normalizedDominationDensity (A n).G n) atTop atTop :=
  ⟨fun n => letterGraph (larger n), properties zero_lt_one
    (larger_ratio.eventually (eventually_ge_atTop _)), divergent larger_ratio⟩

end ACPD.Mixed.Bridge
