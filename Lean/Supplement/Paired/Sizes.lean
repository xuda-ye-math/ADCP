import Supplement.Paired.Moments
import Supplement.Hubs.Limit
import Supplement.Hubs.Rates

/-!
# Sizes for the equal-data example

There are 2d hubs, 2l common neighbors, 2dl private leaves and a path
of length p. The number of leaves is of smaller order than the graph,
while the probability of meeting a leaf in the power has a positive limit.
-/

noncomputable section
namespace ADCP.Mixed.Paired.Sizes
open Filter Real Hubs
open scoped Topology

def d (n : ℕ) := ⌈√(n:ℝ)/2⌉₊ + 1

def l (a : ℝ) (n : ℕ) := ⌈a*n⌉₊

def leaves (a : ℝ) (n : ℕ) : ℝ := 2 * d n * (l a n : ℝ)

def p (a c : ℝ) (n : ℕ) := ⌈n * leaves a n / c⌉₊

def orderR (a c : ℝ) (n : ℕ) := size (d n) (l a n) (p a c n)

def family (a c : ℝ) (mode : Bool) (n : ℕ) :=
  model (d n) (l a n) (p a c n) mode

theorem positive (n : ℕ) : 0 < d n := Nat.succ_pos _

theorem d_ratio : Tendsto (fun n : ℕ => (d n:ℝ) / √(n:ℝ)) atTop (𝓝 (1/2)) := by
  have hh : Tendsto (fun n : ℕ => (√(n:ℝ)/2) / √(n:ℝ)) atTop (𝓝 (1/2)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    field_simp
  have h := (ceil_limit (Eventually.of_forall fun n => by positivity) sqrt_top hh).add inv_sqrt
  rw [add_zero] at h
  refine h.congr fun n => ?_
  rw [d, Nat.cast_add, Nat.cast_one, add_div]

theorem d_top : Tendsto (fun n => (d n:ℝ)) atTop atTop :=
  grows_of_ratio sqrt_top (by norm_num) d_ratio

theorem hub_count : Tendsto (fun n : ℕ => 2 * (d n:ℝ) / √(n:ℝ)) atTop (𝓝 1) := by
  simpa only [mul_div_assoc, show (2:ℝ)*(1/2) = 1 by norm_num] using d_ratio.const_mul 2

theorem ordinary_ratio :
    Tendsto (fun n : ℕ => (2 * (d n:ℝ)+2)/√(n:ℝ)) atTop (𝓝 1) := by
  simpa only [add_div, add_zero] using
    hub_count.add ((tendsto_const_nhds (x := (2:ℝ))).div_atTop sqrt_top)

theorem ordinary_small :
    Tendsto (fun n : ℕ => (2 * (d n:ℝ)+2)/n) atTop (𝓝 0) := by
  have h := ordinary_ratio.mul sqrt_div_nat
  rw [mul_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  field_simp

theorem ordinary_cut : ∀ᶠ n in atTop, 2 * (d n:ℝ) + 2 ≤ cut n := by
  filter_upwards [ordinary_ratio.eventually_le_const (by norm_num : (1:ℝ) < 2),
    (tendsto_sqrt_atTop.comp sqrt_top).eventually (eventually_ge_atTop 2),
    eventually_gt_atTop 0] with n h h' hn
  rw [div_le_iff₀ (by positivity)] at h
  unfold cut
  rw [mul_comm (√(n:ℝ))]
  exact h.trans (mul_le_mul_of_nonneg_right h' (sqrt_nonneg _))

variable {a c : ℝ}

theorem l_ratio (ha : 0 < a) : Tendsto (fun n : ℕ => (l a n:ℝ) / n) atTop (𝓝 a) :=
  ceil_multiple_limit ha

theorem l_top (ha : 0 < a) : Tendsto (fun n => (l a n:ℝ)) atTop atTop :=
  grows_of_ratio nat_top ha (l_ratio ha)

theorem ordinary_l (ha : 0 < a) : ∀ᶠ n in atTop, 2 * (d n:ℝ) + 2 ≤ l a n := by
  filter_upwards [ordinary_small.eventually_le_const (half_pos ha),
    (l_ratio ha).eventually_const_le (half_lt_self ha), eventually_gt_atTop 0] with n h h' hn
  exact (div_le_div_iff_of_pos_right (by positivity : 0 < (n:ℝ))).mp (h.trans h')

theorem d_le_l (ha : 0 < a) : ∀ᶠ n in atTop, d n ≤ l a n := by
  filter_upwards [ordinary_l ha] with n h
  have h' : (d n:ℝ) ≤ l a n := by linarith only [h, Nat.cast_nonneg (d n) (α := ℝ)]
  exact_mod_cast h'

theorem leaves_top (ha : 0 < a) : Tendsto (leaves a) atTop atTop :=
  (d_top.const_mul_atTop (by norm_num : (0:ℝ)<2)).atTop_mul_atTop₀ (l_top ha)

theorem p_ratio (ha : 0 < a) (hc : 0 < c) :
    Tendsto (fun n : ℕ => (p a c n:ℝ) / (n * leaves a n)) atTop (𝓝 (1/c)) :=
  ceil_div_limit (nat_top.atTop_mul_atTop₀ (leaves_top ha)) hc

theorem order_ratio (ha : 0 < a) (hc : 0 < c) :
    Tendsto (fun n => orderR a c n / (n * leaves a n)) atTop (𝓝 (1/c)) := by
  have hd := (tendsto_const_nhds (x := (1:ℝ))).div_atTop d_top
  have hl := (tendsto_const_nhds (x := (1:ℝ))).div_atTop (l_top ha)
  have h₁ := (tendsto_const_nhds (x := (1:ℝ))).div_atTop
    (nat_top.atTop_mul_atTop₀ (leaves_top ha))
  have h := ((((inv_nat.mul hl).add (inv_nat.mul hd)).add inv_nat).add h₁).add (p_ratio ha hc)
  simp only [mul_zero, zero_add] at h
  refine h.congr' ?_
  filter_upwards [d_top.eventually (eventually_gt_atTop 0),
    (l_top ha).eventually (eventually_gt_atTop 0), eventually_gt_atTop 0] with n hd' hl' hn
  unfold orderR size leaves
  field_simp
  ring

theorem private_mass (ha : 0 < a) (hc : 0 < c) :
    Tendsto (fun n => n * (leaves a n / orderR a c n)) atTop (𝓝 c) := by
  have h := (order_ratio ha hc).inv₀ (by positivity)
  simpa only [inv_div, one_div, inv_inv, mul_div_assoc] using h

theorem common_mass (ha : 0 < a) (hc : 0 < c) :
    Tendsto (fun n => n * ((2*(l a n:ℝ)+1) / orderR a c n)) atTop (𝓝 0) := by
  have hd := (tendsto_const_nhds (x := (1:ℝ))).div_atTop d_top
  have h₁ := (tendsto_const_nhds (x := (1:ℝ))).div_atTop (leaves_top ha)
  have h := (private_mass ha hc).mul (hd.add h₁)
  rw [zero_add, mul_zero] at h
  refine h.congr' ?_
  filter_upwards [d_top.eventually (eventually_gt_atTop 0),
    (l_top ha).eventually (eventually_gt_atTop 0)] with n hd' hl'
  have hp : 0 < orderR a c n := size_pos _ _ _
  unfold leaves
  field_simp

end ADCP.Mixed.Paired.Sizes
