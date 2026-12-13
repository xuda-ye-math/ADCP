import ACPD.Binary.Aggregate
import ACPD.Binary.PrimaryMean
import ACPD.Binary.Run

/-!
# One history works for the entire distribution of tables

We first bound the expected total cost, including the penalty charged
for queries. Selecting a single history then fixes a deterministic rule
which can be evaluated on every table.
-/

noncomputable section
namespace ACPD.Palette
open Cone Finset ACPD.Geometry
open scoped BigOperators Classical

variable {K H A : Type} {q : ℕ} [NeZero q]
    [Field K] [Fintype K] [DecidableEq K] [CharP K 2]
    [Fintype H] [DecidableEq H] [AddCommGroup H] [Fintype A] [Nonempty A]

theorem select_history (P : A → Finset (Fin q)) {τ ε : ℝ}
    (hτ : 0 < τ) (ht : τ < 1) (hε : 0 < ε)
    (hP : ∀ c : Fin q, (𝔼 a : A, if c ∈ P a then (1:ℝ) else 0) = τ)
    (hm : 4 ≤ Fintype.card K) (he : 16 ≤ ε * Fintype.card K)
    (hH : ∀ h : H, h + h = 0)
    (S : Finset (H × Fin q)) (hSne : S.Nonempty)
    (hSu : (S.card : ℝ) ≤ 1 / (1 + (1 - τ)) * Fintype.card (H × Fin q))
    (hSl : 1 / (1 + (1 - τ)) * Fintype.card (H × Fin q) ≤ (S.card : ℝ) + 1)
    (hl : Fintype.card K ≤ Fintype.card (H × Fin q))
    (hrow : (Fintype.card K : ℝ)^3 * q ≤ Fintype.card (H × Fin q))
    (t : ℕ)
    (hU : (𝔼 w : Fin t → E K (H × Fin q), 𝔼 s : K × K × H → A,
      ((survivors S (sampled K H P s) w).card : ℝ)) ≤ Fintype.card (Point K (H × Fin q)))
    (hB : 2 * (q:ℝ) * (𝔼 w : Fin t → E K (H × Fin q), queryMean (rule S hSne w))
        ≤ Fintype.card (H × Fin q))
    (k : ℕ) (hk : Fintype.card (K × K × H) = 2^k) : FrozenResult P τ ε k := by
  let _ : Nonempty (Point K (H × Fin q)) := ⟨⟨fun _ => false, 0, 0⟩⟩
  let m := Fintype.card K
  let L := Fintype.card (H × Fin q)
  let N := Fintype.card (Point K (H × Fin q))
  let mov := ConeModel.movement K H hH q
  have hmean : (𝔼 w : Fin t → E K (H × Fin q),
      (τ * ((m : ℝ)^2 * L) - meanFrozen mov (rule S hSne w) P +
        2 * q * queryMean (rule S hSne w))) ≤ ε * ((m : ℝ)^2 * L) := by
    rw [expect_add_distrib, expect_sub_distrib, Fintype.expect_const, ← mul_expect]
    exact Estimates.total (N := (N : ℝ)) (q := (q : ℝ)) (S := (S.card : ℝ))
      (by exact_mod_cast hm) (by unfold N; positivity) (by exact_mod_cast hl)
      hτ ht.le (Nat.cast_pos.mpr (NeZero.pos q)) (by positivity) (Nat.cast_le.mpr (card_le_univ S)) hSl
      (expect_firstSet_ge P S hm hP hτ) (expect_initial_ge P S hm hP) hU
      (expect_rowCost_le (K := K) (H := H) P hP) hrow (aggregate P S hSne hH hm hτ t) hB he
  obtain ⟨w, _, hw⟩ := exists_le_of_expect_le univ_nonempty hmean
  have hsize : (Fintype.card (K × K × H) : ℝ) * q = (m : ℝ)^2 * L := by
    simp only [m, L, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
    ring
  have hp : 0 < m := Fintype.card_pos
  have hL : 0 < L := Fintype.card_pos
  have hsp := hSne.card_pos
  refine ⟨K × K × H, Point K (H × Fin q), inferInstance, inferInstance, inferInstance,
    inferInstance, hk, mov, m^2 * S.card, by positivity, rule S hSne w, ?_, ?_⟩
  · rw [hsize, Nat.cast_mul, Nat.cast_pow]
    apply le_trans _ hε.le
    apply sub_nonpos.mpr
    apply (div_le_iff₀ (by positivity)).mpr
    linarith only [mul_le_mul_of_nonneg_left hSu (sq_nonneg (m : ℝ))]
  · rw [hsize]
    exact hw

end ACPD.Palette
