import Supplement.Paired.Sizes
import Supplement.Paired.Neighborhoods

/-!
# Asymptotic costs in the two arrangements of leaves

In the first graph all surpluses at positive slack vanish. In the
second graph the useful neighborhoods of one group already contain
all leaves and differ from all hub neighborhoods by negligible mass.
-/

noncomputable section
namespace ADCP.Mixed.Paired.Sizes
open Filter Real Hubs Factor Finset
open scoped Classical BigOperators Topology

variable {a c : ℝ}

theorem mean_limit (ha : 0 < a) (hc : 0 < c) (mode : Bool) :
    Tendsto (fun n => (family a c mode n).mean) atTop (𝓝 2) := by
  have h₁ := vanishing_mass (private_mass ha hc)
  have h₂ := vanishing_mass (common_mass ha hc)
  have h := ((h₁.const_mul 2).const_add 2).sub (h₂.const_mul 2)
  rw [mul_zero, add_zero, sub_zero] at h
  exact h.congr fun n => (mean_model _ _ _ mode).symm

theorem bounded (ha : 0 < a) (hc : 0 < c) (mode : Bool) :
    ∀ᶠ n in atTop, (family a c mode n).second ≤ 5+33*(a*c) := by
  have h := (l_ratio ha).mul (private_mass ha hc)
  filter_upwards [d_le_l ha, (h.const_mul 33).eventually_le_const
    (show 33*(a*c) < 1+33*(a*c) by linarith), eventually_gt_atTop 0] with n hn hb hp
  refine (second_model (positive n) hn (p a c n) mode).trans ?_
  have heq : 33 * ((l a n:ℝ) / n * (n * (leaves a n / orderR a c n))) =
      33 * (l a n:ℝ) * (leaves a n / orderR a c n) := by
    rw [← mul_assoc ((l a n:ℝ) / n), div_mul_cancel₀ _ (by positivity), mul_assoc]
  rw [heq] at hb
  change 4 + 33 * (l a n:ℝ) * (leaves a n / orderR a c n) ≤ _
  linarith only [hb]

theorem budget (ha : 0 < a) (hc : 0 < c) (mode : Bool) :
    Budget (fun n => row (family a c mode n) n)
      (fun n => (5+33*(a*c)) * √(width (family a c mode n) n)) atTop :=
  bounded_budget (by positivity) ((mean_limit ha hc mode).eventually_const_le (by norm_num))
    (bounded ha hc mode)

theorem gap (ha : 0 < a) (hc : 0 < c) (mode : Bool) :
    Tendsto (fun n => let L := row (family a c mode n) n
      (chain L).mean ^ 2 / energy L - log (1+(chain L).mean)) atTop atTop := by
  refine row_gap (show 0 < 5+33*(a*c) by positivity)
    ((mean_limit ha hc mode).eventually_const_le (by norm_num)) ?_
  filter_upwards [bounded ha hc mode, sqrt_top.eventually (eventually_ge_atTop 1)] with n he hs
  exact he.trans (le_mul_of_one_le_right (by positivity) hs)

theorem small_surplus (ha : 0 < a) (ha' : a < 2) (hc : 0 < c)
    (δ : ℝ) (hδ : 0 < δ) :
    Tendsto (fun n => surplusAt (row (family a c false n) n) δ) atTop (𝓝 0) := by
  let A := family a c false
  have hw := width_limit (mean_limit ha hc false)
  refine tendsto_const_nhds.squeeze' (common_mass ha hc)
    (Eventually.of_forall fun n => totalSurplus_nonneg _ _) ?_
  filter_upwards [ordinary_l ha, (l_ratio ha).eventually_le_const
    (show a < (a+2)/2 by linarith), hw.eventually_const_le (show (a+2)/2 < 2 by linarith),
    eventually_gt_atTop 0] with n hn hl ht hp
  have h₁ : (l a n:ℝ) ≤ width (A n) n :=
    (div_le_div_iff_of_pos_right (by positivity : 0 < (n:ℝ))).mp (hl.trans ht)
  have h₂ : (l a n:ℝ) ≤ (1+δ) * width (A n) n :=
    h₁.trans (le_mul_of_one_le_left (width_pos _ _).le (by linarith))
  rw [excess_row]
  exact mul_le_mul_of_nonneg_left (first_surplus h₂ (hn.trans h₂) (p a c n)) (Nat.cast_nonneg _)

theorem first_limit (ha : 0 < a) (ha' : a < 2) (hc : 0 < c) :
    Tendsto (fun n => normalizedDominationDensity (family a c false n).G n)
      atTop (𝓝 1) := by
  have h := (surplus_criterion (budget ha hc false)).mpr (small_surplus ha ha' hc)
  exact h.congr fun n => density_replicate _ _

abbrev targets (a c : ℝ) (n : ℕ) : Finset (family a c true n).V :=
  exceptional (d n) (l a n) (p a c n)

abbrev selected (a c : ℝ) (n : ℕ) : Finset (family a c true n).V :=
  centers (d n) (l a n) (p a c n)

theorem target_limit (ha : 0 < a) (hc : 0 < c) :
    Tendsto (fun n => n * (family a c true n).mass (targets a c n)) atTop (𝓝 c) := by
  have h := (private_mass ha hc).add (common_mass ha hc)
  rw [add_zero] at h
  refine h.congr fun n => ?_
  rw [← mul_add]
  exact congrArg (fun x : ℝ => n*x) (exception_mass _ _ _).symm

theorem selected_limit (ha : 0 < a) (hc : 0 < c) :
    Tendsto (fun n => n * (family a c true n).mass
      ((family a c true n).openSet (selected a c n))) atTop (𝓝 c) := by
  refine (private_mass ha hc).squeeze' (target_limit ha hc) ?_ ?_
  · exact Eventually.of_forall fun n =>
      mul_le_mul_of_nonneg_left (hit_mass _ _ _) (Nat.cast_nonneg _)
  refine Eventually.of_forall fun n => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card (hit_subset _ _ _)))
    (Nat.cast_nonneg _)

private theorem degree_bound (ha : 0 < a) (c : ℝ) :
    ∀ᶠ n in atTop, ∀ x, (family a c true n).deg x ≤ 2*(l a n:ℝ) + 1 := by
  filter_upwards [ordinary_l ha] with n hn x
  by_cases hx : ∃ i : Hub (d n), x = hub i
  · obtain ⟨i,rfl⟩ := hx
    exact (hub_deg _ _ _ true i).le
  · have hx' := ordinary_bound (d := d n) (l := l a n) (p := p a c n) (x := x) true
      (not_exists.mp hx)
    exact (hx'.trans hn).trans (by linarith only [Nat.cast_nonneg (l a n) (α := ℝ)])

private theorem high_target (a c : ℝ) :
    ∀ᶠ n in atTop, ∀ x y, (family a c true n).G.Adj x y →
      cut n < (family a c true n).deg y → x ∈ targets a c n := by
  filter_upwards [ordinary_cut] with n hn x y hxy hy
  by_cases hh : ∃ i : Hub (d n), y = hub i
  · obtain ⟨i,rfl⟩ := hh
    exact adj_exceptional (i := i) (c := true) hxy
  · have hy' := ordinary_bound (d := d n) (l := l a n) (p := p a c n) (x := y) true
      (not_exists.mp hh)
    exact (hy.not_ge (hy'.trans hn)).elim

theorem second_limit (ha : 1 < a) (hc : 0 < c) :
    Tendsto (fun n => normalizedDominationDensity (family a c true n).G n)
      atTop (𝓝 (exp (-c) + (1-exp (-c))/a)) := by
  have hp := zero_lt_one.trans ha
  have hb : Tendsto (fun n : ℕ => 2 * (l a n:ℝ) / n) atTop (𝓝 (2*a)) := by
    simpa only [mul_div_assoc] using (l_ratio hp).const_mul 2
  have h := power_limit hp (by positivity) (mean_limit hp hc true) (bounded hp hc true)
    hb (targets a c) (selected a c) (target_limit hp hc) (degree_bound hp c) (high_target a c)
    (selected_limit hp hc) (Eventually.of_forall fun n => coverage_rate _ _ _)
  rw [profile, min_eq_right ((div_le_one hp).mpr ha.le), mul_one_div] at h
  exact h

end ADCP.Mixed.Paired.Sizes
