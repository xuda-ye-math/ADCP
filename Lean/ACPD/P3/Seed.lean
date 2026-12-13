import ACPD.Binary.Frozen
import ACPD.P3.LiftMean
import ACPD.P3.StepRates

/-!
# Fixing one seed for the real coloring

We charge each queried block twice. The first charge pays for the change of
the mask table at a neighbor. The second controls sensitivity to a changed
mask bit at the source. Both charges come from the same query statistic.
-/
noncomputable section
open Filter Finset
open scoped BigOperators
namespace ACPD
open Lift LocalCode

theorem pick_inner_seed {J X : Type} [Fintype J] [DecidableEq J] [Fintype X] [Nonempty X]
    {b q r : ℕ} [NeZero q] (m : Movement J X q) (R : Rule J X q r) (F : Coloring b q)
    (η : ℝ)
    (h : meanU F / q * (Fintype.card J * (q : ℝ)) - meanFrozen m R (seedMoves F)
          + 2 * q * queryMean R ≤ η * (Fintype.card J * (q : ℝ))) :
    ∃ (π : J → Code q) (ξ : X),
      (Fintype.card J : ℝ) * meanU F - meanU (color m R F π ξ)
          ≤ η * (Fintype.card J * (q:ℝ)) ∧
      meanI (color m R F π ξ) - Fintype.card J * meanI F
          ≤ η * (Fintype.card J * (b:ℝ)) := by
  let error : (J → Code q) × X → ℝ := fun p =>
    (Fintype.card J : ℝ) * meanU F - seen m R F p.1 p.2 +
      lost m R F p.1 p.2 + q * queried m R F p.1 p.2
  have hq : 0 < (q:ℝ) := by exact_mod_cast NeZero.pos q
  have havg : (𝔼 p, error p) ≤ η * (Fintype.card J * (q:ℝ)) := by
    unfold error
    rw [expect_add_distrib, expect_add_distrib, expect_sub_distrib, Fintype.expect_const,
        expect_seen, expect_lost, losses_mean, ← mul_expect, expect_queried]
    have he : meanU F / q * (Fintype.card J * (q:ℝ)) = Fintype.card J * meanU F := by
      field_simp
    rw [he] at h
    unfold meanFrozen queryMean at *
    linarith
  obtain ⟨⟨π, ξ⟩, _, he⟩ := exists_le_of_expect_le univ_nonempty havg
  dsimp [error] at he
  have h₁ := seen_le m R F π ξ
  have h₂ := lost_nonneg m R F π ξ
  have h₃ := queried_nonneg m R F π ξ
  refine ⟨π, ξ, ?_, ?_⟩
  · linarith [mul_nonneg hq.le h₃, seen_le_meanU_add_lost m R F π ξ]
  · have hcap : queried m R F π ξ ≤ η * Fintype.card J := by
      apply le_of_mul_le_mul_left _ hq
      linarith
    have hl := mul_le_mul_of_nonneg_left hcap (Nat.cast_nonneg (α := ℝ) b)
    linarith [Lift.meanI_le m R F π ξ]

theorem rates_of_frozen (h : FrozenSupply) : RateStep := by
  intro b q hb hq F t ht
  let _ : NeZero q := ⟨hq.ne'⟩
  let τ := meanU F / q
  have ht₀ : 0 < τ := div_pos (meanU_pos F hb) (by positivity)
  have ht₁ : τ < 1 := (div_lt_one (by positivity)).mpr (meanU_lt_q F)
  have hP (c : Fin q) :
      (𝔼 s : BlockSeed b q, if c ∈ seedMoves F s then (1:ℝ) else 0) = τ := by
    rw [Fintype.expect_eq_sum_div_card]
    exact mean_mem_seedMoves F c
  let η := min t (t / ((q : ℝ) / b))
  have he : 0 < η := by unfold η; positivity
  have het : (q:ℝ) / b * η ≤ t := by
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  filter_upwards [h q hq _ (seedMoves F) τ ht₀ ht₁ hP η he] with k hk
  obtain ⟨J, X, iJ, dJ, iX, nX, hJ, m, r, hr, R, hlabel, hcost⟩ := hk
  have hJ' : 0 < Fintype.card J := by rw [hJ]; positivity
  obtain ⟨π, ξ, hu, hi⟩ := pick_inner_seed m R F η hcost
  rw [← hJ, Nat.mul_comm b]
  exact stepRates_of_errors F (color m R F π ξ) hb hq hJ' rfl hr
    hlabel hu hi het (min_le_left _ _)

end ACPD
