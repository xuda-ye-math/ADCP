import ADCP.P3.Step
import ADCP.P3.Lower

/-!
# Elementary bounds for masked binary colorings

The expected number of unblocked coordinates is `2b/3`. A fully blocked
mask forces zero available colors, while a fully open one gives at least one
available color in positive dimension. Both masks have positive probability.
-/

noncomputable section
open Finset

namespace ADCP

variable {b q : ℕ}

@[simp] theorem card_bits (b : ℕ) : Fintype.card (Bits b) = 2 ^ b := by
  simp [Bits, ZMod.card]

namespace MaskedBounds

/-- Sum a constant over all pairs of words and binary inputs. -/
theorem sum_const_pair (b : ℕ) (c : ℝ) :
    (∑ _w : Word b, ∑ _x : Bits b, c) = c * (3 ^ b * 2 ^ b) := by
  simp
  ring

/-- The number of unblocked positions summed over the input space. -/
theorem sum_unblocked (b : ℕ) :
    (∑ w : Word b, ∑ _x : Bits b,
      ((univ.filter fun i => endB w i = 0).card : ℝ)) =
      2 / 3 * b * (3 ^ b * 2 ^ b) := by
  have hs : (∑ w : Word b, (Lower.positions w 2).card) =
      ∑ w : Word b, (Lower.positions w 1).card := by
    apply Fintype.sum_equiv ((Equiv.refl (Fin b)).arrowCongr (Equiv.swap 2 1))
    intro w
    simp [Lower.positions, Equiv.arrowCongr_apply, Equiv.swap_apply_eq_iff]
  have hm : (3 : ℝ) * (∑ w : Word b, ((Lower.positions w 2).card : ℝ)) = 3 ^ b * b := by
    exact_mod_cast hs.symm ▸ Lower.sum_middle b
  have hcard (w : Word b) :
      ((univ.filter fun i => endB w i = 0).card : ℝ) = b - (Lower.positions w 2).card := by
    rw [eq_sub_iff_add_eq, ← Nat.cast_add, add_comm]
    exact_mod_cast (by
      simpa [Lower.positions, endB] using
        card_filter_add_card_filter_not (s := univ) (fun i => w i = 2) :
      (Lower.positions w 2).card + (univ.filter fun i => endB w i = 0).card = b)
  simp only [hcard, sum_const, nsmul_eq_mul, card_univ, card_bits, Nat.cast_pow,
    Nat.cast_ofNat, ← mul_sum, sum_sub_distrib, card_word]
  linarith [congrArg (fun t : ℝ => 2 ^ b * t) hm]

end MaskedBounds

open MaskedBounds

/-- At most one label can be seen per allowed move. -/
theorem meanU_le (F : Coloring b q) : meanU F ≤ 2 / 3 * b := by
  unfold meanU
  rw [div_le_iff₀ (by positivity), ← sum_unblocked]
  refine sum_le_sum fun w _ => sum_le_sum fun x _ => ?_
  exact_mod_cast (show (available F x (endB w)).card ≤
    (univ.filter fun i => endB w i = 0).card from card_image_le)

theorem meanU_pos (F : Coloring b q) (hb : 0 < b) : 0 < meanU F := by
  unfold meanU
  refine div_pos ?_ (by positivity)
  refine sum_pos' (fun w _ => by positivity) ⟨fun _ => 0, mem_univ _, ?_⟩
  refine sum_pos (fun x _ => ?_) univ_nonempty
  rw [Nat.cast_pos, card_pos]
  exact ⟨_, mem_image_of_mem _ (show (⟨0, hb⟩ : Fin b) ∈
    univ.filter (fun i => endB (fun _ => 0) i = 0) by simp [endB])⟩

theorem meanU_lt_q (F : Coloring b q) : meanU F < q := by
  have hq : 0 < (q : ℝ) := by exact_mod_cast (F 0 0).pos
  unfold meanU
  rw [div_lt_iff₀ (by positivity), ← sum_const_pair]
  apply sum_lt_sum
  · intro w _
    refine sum_le_sum fun x _ => ?_
    exact_mod_cast (show (available F x (endB w)).card ≤ q by
      simpa using card_le_univ (available F x (endB w)))
  · refine ⟨fun _ => 2, mem_univ _, sum_lt_sum_of_nonempty univ_nonempty fun x _ => ?_⟩
    simpa [available, endB] using hq

theorem meanU_le_q (F : Coloring b q) : meanU F ≤ q := (meanU_lt_q F).le

theorem meanI_nonneg (F : Coloring b q) : 0 ≤ meanI F := by
  unfold meanI
  positivity

theorem meanI_le (F : Coloring b q) : meanI F ≤ b := by
  unfold meanI
  rw [div_le_iff₀ (by positivity), ← sum_const_pair]
  refine sum_le_sum fun w _ => sum_le_sum fun x _ => ?_
  exact_mod_cast (show (sensitive F x (endB w)).card ≤ b by
    simpa using card_le_univ (sensitive F x (endB w)))

theorem deficit_pos (F : Coloring b q) : 0 < deficit F := by
  have hq : 0 < (q : ℝ) := by exact_mod_cast (F 0 0).pos
  exact sub_pos.mpr ((div_lt_one hq).mpr (meanU_lt_q F))

theorem deficit_lt_one (F : Coloring b q) (hb : 0 < b) : deficit F < 1 := by
  have hq : 0 < (q : ℝ) := by exact_mod_cast (F 0 0).pos
  exact sub_lt_self _ (div_pos (meanU_pos F hb) hq)

end ADCP
