import ADCP.P3.MaskedBounds

/-!
# Iterating the binary recursion step

The initial coloring labels each binary word separately. Its deficit may be
very close to one, but the starting length is fixed. A strict upper bound
`r < 1` for that deficit can therefore be squared repeatedly. At each stage
we choose the tolerance small enough to preserve three strict inequalities.
The last step permits all sufficiently large dyadic exponents.
-/

noncomputable section
open Finset Filter
open scoped Topology

namespace ADCP
namespace Iteration

variable {b B : ℕ} {ε r : ℝ}

/-- This coloring ignores the mask and labels every input distinctly. -/
def initialColor (b : ℕ) : Coloring b (2 ^ b) :=
  fun x _ => Fintype.equivFinOfCardEq (card_bits b) x

theorem flip_injective (x : Bits b) : Function.Injective (flip x) := by
  intro i j h
  by_contra hij
  have he : x i + 1 = x i := by simpa [flip, hij] using congrFun h i
  exact one_ne_zero (add_left_cancel (he.trans (add_zero _).symm))

theorem initial_meanU (b : ℕ) : meanU (initialColor b) = 2 / 3 * b := by
  unfold meanU
  rw [div_eq_iff (by positivity), ← MaskedBounds.sum_unblocked]
  refine sum_congr rfl fun w _ => sum_congr rfl fun x _ => ?_
  unfold available
  rw [card_image_of_injective]
  exact (Fintype.equivFinOfCardEq (card_bits b)).injective.comp (flip_injective x)

theorem initial_meanI (b : ℕ) : meanI (initialColor b) = 0 := by
  simp [meanI, sensitive, initialColor]

/-- The three strict inequalities retained during iteration. -/
def Ready (b : ℕ) (ε r : ℝ) : Prop :=
  ∃ q : ℕ, 0 < q ∧ ∃ F : Coloring b q,
    2 / 3 - ε < meanU F / b ∧ meanI F / b < ε ∧ deficit F < r

theorem ready_initial (hb : 0 < b) (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ Ready b ε r := by
  obtain ⟨r, hr, hr'⟩ := exists_between (deficit_lt_one (initialColor b) hb)
  refine ⟨r, (deficit_pos _).trans hr, hr', 2 ^ b, by positivity, initialColor b, ?_, ?_, hr⟩
  · rw [initial_meanU, mul_div_cancel_right₀ _ (by positivity)]
    exact sub_lt_self _ hε
  · simpa [initial_meanI] using hε

/-- Each strict inequality leaves room for the next step's approximation. -/
theorem ready_step (hs : BinaryStep) (hb : 0 < b) (h : Ready b ε r) :
    ∀ᶠ k : ℕ in atTop, Ready (b * 2 ^ k) ε (r ^ 2) := by
  obtain ⟨q, hq, F, hu, hi, hd⟩ := h
  have hsq : deficit F ^ 2 < r ^ 2 :=
    pow_lt_pow_left₀ hd (deficit_pos F).le (by decide)
  obtain ⟨η, hη, hsmall⟩ := exists_between
    (lt_min (sub_pos.mpr hu) (lt_min (sub_pos.mpr hi) (sub_pos.mpr hsq)))
  obtain ⟨hηu, hηi, hηd⟩ := (lt_min_iff.mp hsmall).imp_right lt_min_iff.mp
  filter_upwards [hs b q hb hq F η hη] with k hk
  obtain ⟨q', hq', F', hu', hi', hd'⟩ := hk
  exact ⟨q', hq', F', by linarith, by linarith, by linarith⟩

/-- Fix the previous steps and let the final dyadic exponent vary. -/
theorem ready_iterate (hs : BinaryStep) (hB : 0 < B) (h : Ready B ε r) (j : ℕ) :
    ∀ᶠ k : ℕ in atTop, Ready (B * 2 ^ k) ε (r ^ (2 ^ (j + 1) : ℕ)) := by
  induction j with
  | zero => simpa using ready_step hs hB h
  | succ j ih =>
    obtain ⟨k₀, hk₀⟩ := ih.exists
    obtain ⟨m, hm⟩ := eventually_atTop.mp (ready_step hs (by positivity) hk₀)
    filter_upwards [eventually_ge_atTop (k₀ + m)] with k hk
    have h' := hm (k - k₀) (by omega)
    rw [mul_assoc, ← pow_add, Nat.add_sub_of_le (by omega : k₀ ≤ k),
      ← pow_mul, ← pow_succ] at h'
    exact h'

/-- A small deficit and the color count bounds put `q/b` near `2/3`. -/
theorem ready_good (hb : 0 < b) (hε : 0 < ε) (h : Ready b ε r)
    (hr : r < ε / (2 / 3 + ε)) : GoodMasked b ε := by
  obtain ⟨q, hq, F, hu, hi, hd⟩ := h
  refine ⟨q, hq, F, abs_lt.mpr ⟨?_, ?_⟩, hu, hi⟩
  · linarith [div_le_div_of_nonneg_right (meanU_le_q F) (Nat.cast_nonneg (α := ℝ) b)]
  · have ha : 0 < 2 / 3 + ε := by positivity
    have huq : (2 / 3) / (2 / 3 + ε) < meanU F / q := by
      have he : (2 / 3) / (2 / 3 + ε) = 1 - ε / (2 / 3 + ε) := by
        field_simp
        ring
      unfold deficit at hd
      linarith
    have hc := (div_lt_div_iff₀ ha (by positivity)).mp huq
    have hq' : (q : ℝ) / b < 2 / 3 + ε := by
      apply (div_lt_iff₀ (by positivity)).mpr
      linarith [mul_le_mul_of_nonneg_right (meanU_le F) ha.le]
    linarith

end Iteration

open Iteration

theorem masked_of_step (hs : BinaryStep) : MaskedSupply := by
  intro ε hε B hB
  obtain ⟨r, hr, hr', h⟩ := ready_initial hB hε
  have ht : Tendsto (fun j : ℕ => r ^ (2 ^ (j + 1) : ℕ)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hr.le hr').comp
      ((tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2 : ℕ))).comp
        (tendsto_add_atTop_nat 1))
  obtain ⟨j, hj⟩ := (ht.eventually (gt_mem_nhds
    (show 0 < ε / (2 / 3 + ε) by positivity))).exists
  filter_upwards [ready_iterate hs hB h j] with k hk
  exact ready_good (by positivity) hε hk hj

end ADCP
