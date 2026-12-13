import Power.Foundation.Count
import Power.Bipartite.Iteration
import Power.Foundation.Lower

/-!
# From the step on a bipartite graph to good prefix colorings

Initially each word gets its own label. The mean number of labels seen
is then exactly the mean degree. Applying the step sufficiently often
makes the deficit arbitrarily small while preserving this rate.
-/

noncomputable section
namespace ADCP.Power
open Finset Filter
open scoped BigOperators Topology Classical

variable {V : Type} [Fintype V] [Nonempty V] {b q : ℕ} {G : SimpleGraph V} {ε r : ℝ}

theorem ready_initial (hμ : 0 < averageDegree G) (hb : 0 < b) (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ Ready G b ε r := by
  let F := Fintype.equivFin (Vec V b)
  have he : meanU G (pad F) = (b : ℝ) * averageDegree G := by
    rw [meanU_pad, ← mean_neighbors]
    simp only [meanU, available, card_image_of_injective _ F.injective]
  have hp : 0 < meanU G (pad F) := by rw [he]; positivity
  have hu := meanU_pad_lt G F
  let q := Fintype.card (Vec V b) + 1
  have hq : 0 < (q : ℝ) := by unfold q; positivity
  obtain ⟨r, hr, hr'⟩ := exists_between
    (sub_lt_self (1:ℝ) (div_pos hp hq))
  have hr₀ : 0 < r := (sub_pos.mpr ((div_lt_one hq).mpr hu)).trans hr
  refine ⟨r, hr₀, hr', q, by unfold q; omega, pad F, hp, hu, ?_, ?_⟩
  · rw [he]
    nlinarith [mul_pos hε (Nat.cast_pos.mpr hb : (0:ℝ) < b)]
  · exact (lt_div_iff₀ hq).mp (by linarith)

theorem ready_good (hμ : 0 < averageDegree G) (hε : 0 < ε)
    (h : Ready G b ε r) (hr : r < ε / (averageDegree G + ε)) : GoodPrefix G b ε := by
  obtain ⟨q, hq, F, _, hu', hr₁, hd⟩ := h
  refine ⟨q, hq, F, (hr₁.trans hu').le, ?_⟩
  rw [missing_eq]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply le_of_mul_le_mul_left _ hμ
  have ha := mul_lt_mul_of_pos_right ((lt_div_iff₀ (by positivity)).mp hr)
    (Nat.cast_pos.mpr hq : (0 : ℝ) < q)
  have hb := mul_lt_mul_of_pos_left hd (show 0 < averageDegree G + ε by positivity)
  have hc := mul_le_mul_of_nonneg_left (meanU_le_degree G F) hε.le
  linarith only [ha, hb, hc]

theorem prefix_of_lift (hμ : 0 < averageDegree G) (hs : LiftStep G) : PrefixSupply G := by
  intro ε hε B hB
  obtain ⟨r, hr, hr', h⟩ := ready_initial hμ hB hε
  have ht : Tendsto (fun j : ℕ => r ^ (2 ^ (j+1) : ℕ)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hr.le hr').comp
      ((tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2 : ℕ))).comp
        (tendsto_add_atTop_nat 1))
  obtain ⟨j, hj⟩ := (ht.eventually (gt_mem_nhds
    (show 0 < ε / (averageDegree G + ε) by positivity))).exists
  filter_upwards [ready_iterate hs hr hr' h j] with k hk
  exact ready_good hμ hε hk hj

end ADCP.Power
