import ADCP.Binary.Frozen
import Mathlib

/-!
# Choosing the finite parameters for the frozen coloring

Fix the field size from the desired accuracy before requesting a group size
threshold. All sufficiently large exponents are then attained by varying
only the dimension of the auxiliary binary vector space.
-/

noncomputable section
namespace ADCP
open Finset Filter
open scoped BigOperators

/-- Round down the desired palette size. The palette is nonempty and the
loss in its cardinality is at most one. -/
theorem choose_palette {W : Type} [Fintype W] {τ : ℝ} (hτ : 0 < τ) (ht : τ < 1)
    (hL : 4 ≤ Fintype.card W) :
    ∃ S : Finset W, S.Nonempty ∧
      (S.card : ℝ) ≤ (1 / (1 + (1 - τ))) * Fintype.card W ∧
      (1 / (1 + (1 - τ))) * Fintype.card W ≤ (S.card : ℝ) + 1 := by
  let z := (1 / (1 + (1 - τ))) * (Fintype.card W : ℝ)
  have hd : 0 < 1 + (1 - τ) := by linarith
  have hz : 1 ≤ z := by
    unfold z
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hd]
    linarith only [hτ, show (4 : ℝ) ≤ Fintype.card W by exact_mod_cast hL]
  have hmax : z ≤ Fintype.card W := by
    unfold z
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hd, mul_add, mul_one]
    exact le_add_of_nonneg_right (mul_nonneg (by positivity) (sub_nonneg.mpr ht.le))
  have hfloor := Nat.floor_le (zero_le_one.trans hz)
  have hn : ⌊z⌋₊ ≤ (univ : Finset W).card := by
    rw [card_univ]
    exact_mod_cast hfloor.trans hmax
  obtain ⟨S, _, hcard⟩ := exists_subset_card_eq hn
  exact ⟨S, card_pos.mp (hcard.symm ▸ Nat.floor_pos.mpr hz),
    hcard.symm ▸ hfloor, hcard.symm ▸ (Nat.lt_floor_add_one z).le⟩

/-- A finite result where the group-size threshold may depend on the field,
the fixed mask law and the accuracy. -/
def LargeGroups : Prop :=
  ∀ (q : ℕ) [NeZero q] (A : Type) [Fintype A] [Nonempty A]
    (P : A → Finset (Fin q)) (τ : ℝ), 0 < τ → τ < 1 →
    (∀ c, (𝔼 a : A, if c ∈ P a then (1 : ℝ) else 0) = τ) →
    ∀ ε : ℝ, 0 < ε →
    ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K] [CharP K 2],
      4 ≤ Fintype.card K → 16 ≤ ε * Fintype.card K →
      ∃ L₀ : ℕ, ∀ (H : Type) [Fintype H] [DecidableEq H] [AddCommGroup H],
        (∀ h : H, h + h = 0) → L₀ ≤ Fintype.card (H × Fin q) →
        ∀ k : ℕ, Fintype.card (K × K × H) = 2^k → FrozenResult P τ ε k

/-- After choosing `K` of size `2^d`, the two field coordinates consume
`2*d` bits of the block index. The remaining bits form `H`. -/
theorem frozen_of_large_groups (h : LargeGroups) : FrozenSupply := by
  classical
  intro q hq A _ _ P τ hτ ht hP ε hε
  let : NeZero q := ⟨hq.ne'⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (16 / ε)
  let d := n + 4
  let K := GaloisField 2 d
  let : Fintype K := Fintype.ofFinite K
  have hK : Fintype.card K = 2^d := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card 2 d (by unfold d; omega)
  have hlarge : d ≤ Fintype.card K := hK.symm ▸ Nat.lt_two_pow_self.le
  have h4 : 4 ≤ Fintype.card K := le_trans (by unfold d; omega) hlarge
  have h16 : 16 ≤ ε * Fintype.card K := by
    rw [mul_comm]
    refine (div_le_iff₀ hε).mp (hn.le.trans ?_)
    exact Nat.cast_le.mpr (le_trans (by unfold d; omega) hlarge)
  obtain ⟨L₀, hH⟩ := h q A P τ hτ ht hP ε hε K h4 h16
  refine eventually_atTop.mpr ⟨2*d + Nat.log 2 L₀ + 1, fun k hk => ?_⟩
  let H := Fin (k - 2*d) → ZMod 2
  have hcard : Fintype.card H = 2^(k - 2*d) := by simp [H, ZMod.card]
  have htwo : ∀ a : H, a + a = 0 := by
    intro a
    funext i
    exact CharTwo.add_self_eq_zero (a i)
  have hsize : L₀ ≤ Fintype.card (H × Fin q) := by
    rw [Fintype.card_prod, Fintype.card_fin, hcard]
    refine le_trans ?_ (Nat.le_mul_of_pos_right _ hq)
    exact (Nat.lt_pow_succ_log_self (by decide : 1 < 2) L₀).le.trans
      (Nat.pow_le_pow_right (by decide) (by omega))
  apply hH H htwo hsize k
  rw [Fintype.card_prod, Fintype.card_prod, hK, hcard, ← pow_add, ← pow_add]
  congr 1
  omega

end ADCP
