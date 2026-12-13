import ADCP.Binary.Selection
import ADCP.Binary.Parameters

/-!
# Existence of a finite rule at every sufficiently large binary dimension

Fix the field and choose the matching horizon before the group. In particular
the number exp((m-1) 2^a) bounding the mean queries is independent of the
group order L, even when the table distribution has very small blocking rate.
-/

noncomputable section
namespace ADCP
open Cone Palette
open scoped BigOperators Classical

theorem large_groups : LargeGroups := by
  intro q _ A _ _ P τ hτ ht hP ε hε K _ _ _ _ hm he
  let m := Fintype.card K
  let d := m - 1
  let c : ℝ := 1 / (1 + (1 - τ)) * (1 - τ)^(m - 2)
  let C : ℝ := (m : ℝ) * ((q : ℝ) + 1)
  have hc : 0 < c := by
    have hβ : 0 < 1 - τ := sub_pos.mpr ht
    unfold c
    positivity
  obtain ⟨a, ha⟩ := Packing.choose_horizon d hc (ξ := 1) zero_lt_one
  let z := Packing.margin d (2^a) ^ 2 * Packing.errorFactor d (2^a) C
  let b := 2 * (q : ℝ) * Real.exp ((d : ℝ) * ((2^a : ℕ) : ℝ))
  obtain ⟨L₀, h₀⟩ := exists_nat_gt (max (max (2 * (m : ℝ)) ((m : ℝ)^3 * q)) (max z b))
  refine ⟨L₀, ?_⟩
  intro H _ _ _ hH hL k hk
  have hh := h₀.le.trans (Nat.cast_le (α := ℝ) |>.mpr hL)
  simp only [max_le_iff] at hh
  obtain ⟨⟨hl, hrow⟩, hlarge, hb⟩ := hh
  have hl' : 2 * Fintype.card K ≤ Fintype.card (H × Fin q) := by exact_mod_cast hl
  obtain ⟨S, hSne, hSu, hSl⟩ := choose_palette (W := H × Fin q) hτ ht (by omega)
  have hS : |(S.card : ℝ) - 1 / (1 + (1 - τ)) * Fintype.card (H × Fin q)| ≤ 1 :=
    abs_le.mpr ⟨by linarith only [hSl], by linarith only [hSu]⟩
  have hU := survivors_bound hm P hτ ht hP S hS hl' a ha hlarge
  have hB := mul_le_mul_of_nonneg_left (query_bound (K := K) S hSne a)
    (by positivity : 0 ≤ 2 * (q : ℝ))
  exact select_history P hτ ht hε hP hm he hH S hSne hSu hSl (by omega) hrow
    (2^a * Fintype.card (Point K (H × Fin q))) hU (hB.trans hb) k hk

/-- Unconditional construction for the exact finite distribution of block masks. -/
theorem frozen_supply : FrozenSupply := frozen_of_large_groups large_groups

end ADCP
