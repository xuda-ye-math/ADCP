import Supplement.Hubs.Basic

/-!
# Integer parameters in the graph examples

A diverging scale absorbs the rounding error in each vertex count.
A bound on the second moments of a tail extends to the entire sequence.
-/

noncomputable section
namespace ACPD.Mixed.Hubs
open Finset Factor Filter Real
open scoped Classical BigOperators Topology

theorem grows_of_ratio {x y : ℕ → ℝ} {a : ℝ}
    (hy : Tendsto y atTop atTop) (ha : 0 < a)
    (h : Tendsto (fun n => x n / y n) atTop (𝓝 a)) :
    Tendsto x atTop atTop := by
  refine (hy.atTop_mul_pos ha h).congr' ?_
  filter_upwards [hy.eventually (eventually_gt_atTop 0)] with n hn
  exact mul_div_cancel₀ _ hn.ne'

theorem uniform_second {A : ℕ → Factor} {C : ℝ} (hC : 0 < C)
    (he : ∀ᶠ n in atTop, (A n).second ≤ C) :
    ∃ B : ℝ, 0 < B ∧ ∀ n, (A n).second ≤ B := by
  obtain ⟨k, hk⟩ := eventually_atTop.mp he
  let S := ∑ i ∈ range k, (A i).second
  have hs : 0 ≤ S := sum_nonneg fun i _ => (A i).second_nonneg
  refine ⟨C+S, by positivity, fun n => ?_⟩
  rcases le_or_gt k n with hn | hn
  · exact (hk n hn).trans (le_add_of_nonneg_right hs)
  · exact (single_le_sum (f := fun i => (A i).second)
      (fun i _ => (A i).second_nonneg) (mem_range.mpr hn)).trans
        (le_add_of_nonneg_left hC.le)

/-- An additive rounding error of less than one disappears on a
diverging scale, also after subtracting a prescribed main term. -/
theorem ceil_sub_limit {f g u : ℕ → ℝ} {a : ℝ}
    (hf : ∀ᶠ n in atTop, 0 ≤ f n) (hu : Tendsto u atTop atTop)
    (h : Tendsto (fun n => (f n - g n) / u n) atTop (𝓝 a)) :
    Tendsto (fun n => ((⌈f n⌉₊:ℝ) - g n) / u n) atTop (𝓝 a) := by
  have hh := h.add ((tendsto_const_nhds (x := (1:ℝ))).div_atTop hu)
  rw [add_zero] at hh
  refine h.squeeze' hh ?_ ?_
  · filter_upwards [hu.eventually (eventually_ge_atTop 0)] with n hn
    exact div_le_div_of_nonneg_right (sub_le_sub (Nat.le_ceil _) le_rfl) hn
  filter_upwards [hf, hu.eventually (eventually_ge_atTop 0)] with n hn hp
  rw [← add_div]
  exact div_le_div_of_nonneg_right (by linarith only [Nat.ceil_lt_add_one hn]) hp

theorem ceil_limit {f u : ℕ → ℝ} {a : ℝ}
    (hf : ∀ᶠ n in atTop, 0 ≤ f n) (hu : Tendsto u atTop atTop)
    (h : Tendsto (fun n => f n / u n) atTop (𝓝 a)) :
    Tendsto (fun n => (⌈f n⌉₊:ℝ) / u n) atTop (𝓝 a) := by
  simpa only [sub_zero] using ceil_sub_limit (g := fun _ => 0) hf hu
    (by simpa only [sub_zero] using h : Tendsto _ _ (𝓝 a))

theorem sqrt_div_nat : Tendsto (fun n : ℕ => √(n:ℝ) / n) atTop (𝓝 0) := by
  refine inv_sqrt.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [div_eq_div_iff (by positivity) (by positivity), mul_self_sqrt (by positivity), one_mul]

theorem ceil_multiple_limit {a : ℝ} (ha : 0 < a) :
    Tendsto (fun n : ℕ => (⌈a*n⌉₊:ℝ) / n) atTop (𝓝 a) := by
  refine ceil_limit (f := fun n => a*n) (Eventually.of_forall fun n => by positivity) nat_top ?_
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact (mul_div_cancel_right₀ _ (by positivity : (n:ℝ) ≠ 0)).symm

theorem ceil_div_limit {f : ℕ → ℝ} (hf : Tendsto f atTop atTop) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n => (⌈f n/c⌉₊:ℝ) / f n) atTop (𝓝 (1/c)) := by
  refine ceil_limit (f := fun n => f n/c) ?_ hf ?_
  · filter_upwards [hf.eventually (eventually_ge_atTop 0)] with n hn
    exact div_nonneg hn hc.le
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hf.eventually (eventually_gt_atTop 0)] with n hn
  rw [div_right_comm, div_self hn.ne']

end ACPD.Mixed.Hubs
