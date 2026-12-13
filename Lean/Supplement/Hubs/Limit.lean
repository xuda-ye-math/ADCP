import Supplement.Hubs.Dual
import Supplement.Hubs.Cover

/-!
# A limit formula for powers with hubs

The relevant mass is the probability of seeing a neighbor of a hub.
It suffices to match this mass asymptotically by centers having nearly
the full hub degree per center in the union of their neighborhoods.
-/

noncomputable section
namespace ADCP.Mixed.Hubs
open Finset Factor Filter Real
open scoped Classical BigOperators Topology

def cut (n : ℕ) : ℝ := √(n:ℝ) * √(√(n:ℝ))

theorem cut_sq (n : ℕ) : (cut n)^2 = n * √(n:ℝ) := by
  rw [cut, mul_pow, sq_sqrt (by positivity), sq_sqrt (by positivity)]

theorem cut_limit : Tendsto (fun n : ℕ => cut n / n) atTop (𝓝 0) := by
  have h := (tendsto_const_nhds (x := (1:ℝ))).div_atTop (tendsto_sqrt_atTop.comp sqrt_top)
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  change 1 / √(√(n:ℝ)) = cut n / n
  rw [div_eq_div_iff (by positivity) (by positivity), cut, mul_assoc, mul_self_sqrt
    (by positivity), mul_self_sqrt (by positivity), one_mul]

theorem cut_top : Tendsto cut atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_ sqrt_top
  filter_upwards [(tendsto_sqrt_atTop.comp sqrt_top).eventually (eventually_ge_atTop 1)]
    with n hn
  exact le_mul_of_one_le_right (sqrt_nonneg _) hn

theorem ratio_limit {f g : ℕ → ℝ} {a b : ℝ}
    (hf : Tendsto (fun n => f n / n) atTop (𝓝 a))
    (hg : Tendsto (fun n => g n / n) atTop (𝓝 b)) (hb : b ≠ 0) :
    Tendsto (fun n => f n / g n) atTop (𝓝 (a/b)) := by
  refine (hf.div hg hb).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact div_div_div_cancel_right₀ (by positivity : (n:ℝ) ≠ 0) _ _

theorem vanishing_mass {p : ℕ → ℝ} {c : ℝ}
    (hp : Tendsto (fun n => n * p n) atTop (𝓝 c)) :
    Tendsto p atTop (𝓝 0) := by
  refine (hp.div_atTop nat_top).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact mul_div_cancel_left₀ _ (by positivity : (n:ℝ) ≠ 0)

def profile (a c : ℝ) := exp (-c) + (1-exp (-c)) * min 1 (1/a)

variable {A : ℕ → Factor} {C a c : ℝ} {b : ℕ → ℝ}

private theorem charge_limit (he : ∀ᶠ n in atTop, (A n).second ≤ C) :
    Tendsto (fun n : ℕ => 2 * (n * (A n).second) / (cut n)^2) atTop (𝓝 0) := by
  refine tendsto_const_nhds.squeeze'
    ((tendsto_const_nhds (x := 2*C)).div_atTop sqrt_top) ?_ ?_
  · exact Eventually.of_forall fun n =>
      div_nonneg (mul_nonneg (by norm_num)
        (mul_nonneg (Nat.cast_nonneg _) (A n).second_nonneg)) (sq_nonneg _)
  filter_upwards [he, eventually_gt_atTop 0] with n hs hn
  rw [cut_sq, ← mul_assoc, mul_comm 2, mul_assoc, mul_div_mul_left _ _ (by positivity)]
  exact div_le_div_of_nonneg_right (by linarith only [hs]) (sqrt_nonneg _)

private theorem ratio_max (ha : 0 < a) :
    2 / max 2 (2*a) = min 1 (1/a) := by
  rcases le_total a 1 with h | h
  · rw [max_eq_left (by linarith), min_eq_left ((one_le_div ha).mpr h)]
    norm_num
  · rw [max_eq_right (by linarith), min_eq_right ((div_le_one ha).mpr h)]
    field_simp

private theorem lower_limit (ha : 0 < a)
    (hm : Tendsto (fun n => (A n).mean) atTop (𝓝 2))
    (he : ∀ᶠ n in atTop, (A n).second ≤ C)
    (hb : Tendsto (fun n => b n / n) atTop (𝓝 (2*a)))
    (T : ∀ n, Finset (A n).V)
    (ht : Tendsto (fun n => n * (A n).mass (T n)) atTop (𝓝 c))
    (hd : ∀ᶠ n in atTop, ∀ x, (A n).deg x ≤ b n + 1)
    (hj : ∀ᶠ n in atTop, ∀ x y, (A n).G.Adj x y → cut n < (A n).deg y → x ∈ T n)
    (l : ℝ) (hl : l < profile a c) :
    ∀ᶠ n in atTop, l < normalizedDominationDensity (A n).G n := by
  let t := fun n => width (A n) n
  let u := fun n => t n + 2 * cut n
  have h₀ : Tendsto (fun n => u n / n) atTop (𝓝 2) := by
    simpa only [u,t,add_div,mul_div_assoc,mul_zero,add_zero] using
      (width_limit hm).add (cut_limit.const_mul 2)
  have h₁ : Tendsto (fun n => t n / u n) atTop (𝓝 1) := by
    simpa only [div_self (by norm_num : (2:ℝ) ≠ 0)] using
      ratio_limit (width_limit hm) h₀ (by norm_num)
  have h₂ : Tendsto (fun n => max (u n) (b n + 1) / n) atTop (𝓝 (max 2 (2*a))) := by
    have hf := h₀.max (hb.add inv_nat)
    rw [add_zero] at hf
    refine hf.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [← max_div_div_right (Nat.cast_nonneg n : (0:ℝ) ≤ n), add_div (b n) 1]
  have h₃ := ratio_limit (width_limit hm) h₂ (by positivity)
  rw [ratio_max ha] at h₃
  have hq := miss_limit ht
  have h := ((hq.mul h₁).add (((tendsto_const_nhds (x := (1:ℝ))).sub hq).mul h₃)).sub
    (charge_limit he)
  rw [mul_one, sub_zero] at h
  filter_upwards [h.eventually_const_lt hl, hd, hj, cut_top.eventually (eventually_gt_atTop 0)]
    with n hn hn' hn'' hp
  exact hn.trans_le (lower (A n) (T n) n hp hn' hn'')

private theorem upper_limit (ha : 0 < a) (hC : 0 < C)
    (hm : Tendsto (fun n => (A n).mean) atTop (𝓝 2))
    (he : ∀ᶠ n in atTop, (A n).second ≤ C)
    (hb : Tendsto (fun n => b n / n) atTop (𝓝 (2*a)))
    (S : ∀ n, Finset (A n).V)
    (hp : Tendsto (fun n => n * (A n).mass ((A n).openSet (S n))) atTop (𝓝 c))
    (hs : ∀ᶠ n in atTop, b n * (A n).mass (S n) ≤ (A n).mass ((A n).openSet (S n)))
    (l : ℝ) (hl : profile a c < l) :
    ∀ᶠ n in atTop, normalizedDominationDensity (A n).G n < l := by
  rcases le_total a 1 with h | h
  · rw [profile, min_eq_left ((one_le_div ha).mpr h), mul_one, add_sub_cancel] at hl
    have hε : 0 < (l-1)/2 := by linarith
    filter_upwards [upper_eventually hC (hm.eventually_const_le (by norm_num)) he hε] with n hn
    exact hn.trans_lt (by linarith)
  let ε := (l - profile a c)/2
  have hε : 0 < ε := half_pos (sub_pos.mpr hl)
  have hb' : ∀ᶠ n in atTop, 0 < b n := by
    filter_upwards [hb.eventually_const_lt (by positivity), eventually_gt_atTop 0] with n hn hn'
    exact (div_pos_iff_of_pos_right (by positivity : 0 < (n:ℝ))).mp hn
  have h₀ := ratio_limit (width_limit hm) hb (by positivity)
  rw [show 2 / (2*a) = 1/a by field_simp] at h₀
  have hq := miss_limit hp
  have h₁ := ((((tendsto_const_nhds (x := (1:ℝ))).sub hq).mul h₀).add hq).add_const ε
  have h₂ : (1-exp (-c)) * (1/a) + exp (-c) + ε < l := by
    have heq : profile a c = exp (-c) + (1-exp (-c)) * (1/a) := by
      rw [profile, min_eq_right ((div_le_one ha).mpr h)]
    unfold ε
    linarith only [heq, hl]
  filter_upwards [h₁.eventually_lt_const h₂, first_hit_upper hC hm he S
    (vanishing_mass hp) hb' hs hε] with n hn hn'
  exact hn'.trans_lt hn

/-- Both bounds use the same asymptotic probability, but the exceptional
letters for the lower bound may include extra neighbors of other hubs. -/
theorem power_limit (ha : 0 < a) (hC : 0 < C)
    (hm : Tendsto (fun n => (A n).mean) atTop (𝓝 2))
    (he : ∀ᶠ n in atTop, (A n).second ≤ C)
    (hb : Tendsto (fun n => b n / n) atTop (𝓝 (2*a)))
    (T S : ∀ n, Finset (A n).V)
    (ht : Tendsto (fun n => n * (A n).mass (T n)) atTop (𝓝 c))
    (hd : ∀ᶠ n in atTop, ∀ x, (A n).deg x ≤ b n + 1)
    (hj : ∀ᶠ n in atTop, ∀ x y, (A n).G.Adj x y → cut n < (A n).deg y → x ∈ T n)
    (hp : Tendsto (fun n => n * (A n).mass ((A n).openSet (S n))) atTop (𝓝 c))
    (hs : ∀ᶠ n in atTop, b n * (A n).mass (S n) ≤ (A n).mass ((A n).openSet (S n))) :
    Tendsto (fun n => normalizedDominationDensity (A n).G n) atTop (𝓝 (profile a c)) :=
  tendsto_order.mpr ⟨lower_limit ha hm he hb T ht hd hj, upper_limit ha hC hm he hb S hp hs⟩

end ADCP.Mixed.Hubs
