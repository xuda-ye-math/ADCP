import ADCP.Binary.Degree.Bound
import ADCP.Packing.Bound
import ADCP.Binary.PaletteRule

/-!
# Running the palette rule for a fixed number of offers

At horizon `2^a N` the expected number of survivors is at most `N`, once
the horizon parameter and group size meet the explicit packing thresholds.
The expected number of table queries depends only on the chosen horizon
parameter and the uniformity.
-/

noncomputable section
open Cone Finset
open scoped BigOperators Classical

namespace ADCP.Palette
open ADCP.Geometry

variable {K W A H : Type} {q : ℕ} {τ : ℝ}
  [Field K] [Fintype K] [DecidableEq K]

theorem card_group_le_points [Fintype W] :
    Fintype.card W ≤ Fintype.card (Point K W) := by
  let f : W → Point K W := fun w => ⟨fun _ => false, 0, fun _ => w⟩
  exact Fintype.card_le_of_injective f fun _ _ he =>
    congrArg (fun y : Point K W => y.d 0) he

section General
variable [AddCommGroup W] [Fintype W] [Fintype A] [Nonempty A]

/-- Apply the packing estimate with a general finite sample for the table. -/
theorem survivors_bound_of_error (hm : 4 ≤ Fintype.card K)
    (S : Finset W) (B : A → Act K W → Bool)
    (hL : 2 * Fintype.card K ≤ Fintype.card W)
    {c C : ℝ} (hc : 0 < c) (hc' : c ≤ 1) (hC : 0 ≤ C)
    (herror : (𝔼 s, startError S (B s) (c * Fintype.card W)) ≤
      C * Fintype.card (Point K W) * Fintype.card W)
    (a : ℕ)
    (ha : let k := Fintype.card K - 1
          (k : ℝ) + 1 ≤ 1 * (a * (c / (1 + 4 * k))))
    (hLarge : let k := Fintype.card K - 1
              (Packing.margin k (2 ^ a)) ^ 2 * Packing.errorFactor k (2 ^ a) C ≤
                Fintype.card W) :
    let N := Fintype.card (Point K W)
    (𝔼 w : Fin (2 ^ a * N) → E K W, 𝔼 s, ((survivors S (B s) w).card : ℝ)) ≤ N := by
  let _ : Nonempty (E K W) := ⟨(⟨fun _ => false, 0, 0⟩, 0)⟩
  have hs (s : A) :
      (initial S (B s)).card ≤ (Fintype.card K - 1) * Fintype.card (Point K W) := by
    rw [mul_comm]
    exact (card_filter_le _ _).trans card_vertices_le
  have hk : 1 ≤ Fintype.card K - 1 := by omega
  have hLN := card_group_le_points (K := K) (W := W)
  have hn : 2 * (Fintype.card K - 1) ≤ Fintype.card (Point K W) := by omega
  have h := (system K W).small_population (fun s => initial S (B s))
    hs hk hn Fintype.card_pos (Fintype.card_prod (Point K W) W) hLN hc hc' herror
    (a := a) (ξ := 1) zero_lt_one hC ha hLarge
  rw [one_mul] at h
  exact h

end General

variable [AddCommGroup H] [Fintype H] [DecidableEq H] [NeZero q]

/-- The initial degree second moment controls the population remaining after
`2^a N` independent offers. -/
theorem survivors_bound [Fintype A] [Nonempty A] (hm : 4 ≤ Fintype.card K)
    (P : A → Finset (Fin q)) (hτ : 0 < τ) (hτ' : τ < 1)
    (hP : ∀ c : Fin q, (𝔼 a : A, if c ∈ P a then (1 : ℝ) else 0) = τ)
    (S : Finset (H × Fin q))
    (hS : |(S.card : ℝ) - 1 / (1 + (1 - τ)) * Fintype.card (H × Fin q)| ≤ 1)
    (hL : 2 * Fintype.card K ≤ Fintype.card (H × Fin q)) (a : ℕ)
    (ha : let m := Fintype.card K
          let k := m - 1
          let c := 1 / (1 + (1 - τ)) * (1 - τ) ^ (m - 2)
          (k : ℝ) + 1 ≤ 1 * (a * (c / (1 + 4 * k))))
    (hLarge : let m := Fintype.card K
              let k := m - 1
              let C := (m : ℝ) * ((q : ℝ) + 1)
              (Packing.margin k (2 ^ a)) ^ 2 * Packing.errorFactor k (2 ^ a) C ≤
                Fintype.card (H × Fin q)) :
    let N := Fintype.card (Point K (H × Fin q))
    (𝔼 w : Fin (2 ^ a * N) → E K (H × Fin q),
      𝔼 s, ((survivors S (sampled K H P s) w).card : ℝ)) ≤ N := by
  have hβ : 0 < 1 - τ := sub_pos.mpr hτ'
  have hβ' : 1 - τ ≤ 1 := by linarith
  have hρ : 1 / (1 + (1 - τ)) ≤ 1 :=
    (div_le_one (by positivity)).mpr (le_add_of_nonneg_right hβ.le)
  refine survivors_bound_of_error hm S (sampled K H P) hL
    (c := 1 / (1 + (1 - τ)) * (1 - τ) ^ (Fintype.card K - 2))
    (C := (Fintype.card K : ℝ) * ((q : ℝ) + 1)) (by positivity) ?_ (by positivity)
    (expect_startError_le hm P hτ hτ' hP S hS) a ha hLarge
  exact (mul_le_of_le_one_right (by positivity) (pow_le_one₀ hβ.le hβ')).trans hρ

/-- The query estimate at the same horizon is independent of the group size. -/
theorem query_bound (S : Finset (H × Fin q)) (hSne : S.Nonempty) (a : ℕ) :
    let N := Fintype.card (Point K (H × Fin q))
    let k := Fintype.card K - 1
    (𝔼 w : Fin (2 ^ a * N) → E K (H × Fin q),
      𝔼 y, (((rule S hSne w).query y).card : ℝ)) ≤
      Real.exp ((k : ℝ) * ((2 ^ a : ℕ) : ℝ)) := by
  intro N k
  have hN : 0 < N :=
    (Fintype.card_pos (α := H × Fin q)).trans_le card_group_le_points
  have hc : Fintype.card (E K (H × Fin q)) = N * Fintype.card (H × Fin q) :=
    Fintype.card_prod _ _
  apply (expect_mean_query_le S hSne _).trans
  rw [hc, Nat.cast_mul, mul_div_mul_right _ _ (by positivity)]
  exact Packing.finite_growth (by positivity) hN le_rfl

end ADCP.Palette
