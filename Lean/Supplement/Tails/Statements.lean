import Supplement.Tails.Limit

/-!
# Degree tails in limit notation

The cutoff quantifiers are equivalent to the iterated limit of the
relative tails. We take the lower limit of the densities in the extended
reals since the neighbor condition alone does not assume an upper bound.
-/

noncomputable section
namespace ACPD.Mixed
open Factor Filter Finset
open scoped Topology Classical BigOperators

variable {ι : Type*} {l : Filter ι} {L : ι → List Factor}

private theorem ratio_bounded (hm : Tendsto (fun i => (chain (L i)).mean) l atTop)
    (D : ℝ) : IsBoundedUnder (· ≤ ·) l
      (fun i => degreeTail (L i) D / (chain (L i)).mean) := by
  refine isBoundedUnder_of_eventually_le (a := 1) ?_
  filter_upwards [hm.eventually (eventually_gt_atTop 0)] with i hi
  exact (div_le_one hi).mpr (degreeTail_le_mean _ _)

/-- The iterated limit and the fixed-cutoff formulation agree. -/
theorem smallDegreeTails_iff [l.NeBot]
    (hm : Tendsto (fun i => (chain (L i)).mean) l atTop) :
    SmallDegreeTails L l ↔
      Tendsto (fun D : ℝ => limsup
        (fun i => degreeTail (L i) D / (chain (L i)).mean) l) atTop (𝓝 0) := by
  have hnn (D : ℝ) (i : ι) : 0 ≤ degreeTail (L i) D / (chain (L i)).mean :=
    div_nonneg (degreeTail_nonneg _ _) (mean_nonneg _)
  have hp := hm.eventually (eventually_gt_atTop 0)
  constructor
  · intro h
    refine tendsto_order.mpr ⟨?_,?_⟩
    · intro b hb
      refine Eventually.of_forall fun D => hb.trans_le (le_limsup_of_le (ratio_bounded hm D) ?_)
      intro a ha
      obtain ⟨i,hi⟩ := ha.exists
      exact (hnn D i).trans hi
    intro b hb
    obtain ⟨D,_,hd⟩ := h (b/2) (by positivity)
    filter_upwards [eventually_ge_atTop D] with E hE
    refine lt_of_le_of_lt (limsup_le_of_le (isCoboundedUnder_le_of_le l (hnn E)) ?_)
      (show b/2 < b by linarith only [hb])
    filter_upwards [hd,hp] with i hi hpos
    exact (div_le_iff₀ hpos).mpr ((degreeTail_antitone _ hE).trans hi)
  intro h δ hδ
  obtain ⟨D,hD⟩ := eventually_atTop.mp (h.eventually_lt_const hδ)
  refine ⟨max D 1,le_max_right _ _,?_⟩
  have ht := eventually_lt_of_limsup_lt (hD _ (le_max_left D 1)) (ratio_bounded hm _)
  filter_upwards [ht,hp] with i hi hpos
  exact (div_le_iff₀ hpos).mp hi.le

/-- Convergence in probability of the normalized largest neighboring degree. -/
theorem smallNeighborJumps_iff
    (hm : Tendsto (fun i => (chain (L i)).mean) l atTop) :
    SmallNeighborJumps L l ↔ ∀ δ : ℝ, 0 < δ → Tendsto (fun i =>
      𝔼 x, if δ < wordJump (L i) x / (chain (L i)).mean then (1:ℝ) else 0) l (𝓝 0) := by
  unfold SmallNeighborJumps
  refine forall_congr' fun δ => imp_congr_right fun _ => ?_
  refine tendsto_congr' ?_
  filter_upwards [hm.eventually (eventually_gt_atTop 0)] with i hi
  simp only [jumpTail,lt_div_iff₀ hi]

/-- A vanishing iterated relative degree tail suffices for the upper limit. -/
theorem degree_tail_limsup [l.NeBot]
    (hm : Tendsto (fun i => (chain (L i)).mean) l atTop)
    (ht : Tendsto (fun D : ℝ => limsup
      (fun i => degreeTail (L i) D / (chain (L i)).mean) l) atTop (𝓝 0)) :
    limsup (fun i => (chain (L i)).density) l ≤ 1 := by
  have hnn (i : ι) : 0 ≤ (chain (L i)).density :=
    mul_nonneg (add_nonneg zero_le_one (mean_nonneg _)) (frac_nonneg _)
  refine le_of_forall_pos_le_add fun ε he => ?_
  exact limsup_le_of_le (isCoboundedUnder_le_of_le l hnn)
    ((degree_tail_upper hm ((smallDegreeTails_iff hm).mpr ht) he).mono fun _ h => h.le)

/-- Small neighboring degrees in probability suffice for the lower limit. -/
theorem neighbor_jump_liminf (hm : Tendsto (fun i => (chain (L i)).mean) l atTop)
    (hj : ∀ δ : ℝ, 0 < δ → Tendsto (fun i =>
      𝔼 x, if δ < wordJump (L i) x / (chain (L i)).mean then (1:ℝ) else 0) l (𝓝 0)) :
    1 ≤ liminf (fun i => ((chain (L i)).density : EReal)) l := by
  rw [le_liminf_iff]
  intro b hb
  obtain ⟨a,hba,ha⟩ := EReal.exists_between_coe_real hb
  rw [← EReal.coe_one,EReal.coe_lt_coe_iff] at ha
  have hl := neighbor_jump_lower ((smallNeighborJumps_iff hm).mpr hj) (sub_pos.mpr ha)
  rw [sub_sub_cancel] at hl
  filter_upwards [hl] with i hi
  exact hba.trans (EReal.coe_lt_coe_iff.mpr hi)

end ACPD.Mixed
