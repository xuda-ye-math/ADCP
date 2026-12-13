import General.Primary.Gate

/-! # The common target degree of the first matching -/

noncomputable section
namespace ACPD.General
open Finset
open scoped Classical BigOperators

theorem Tests.ind_not (p : Prop) : Tests.ind (¬p) = 1 - Tests.ind p := by
  by_cases h : p <;> simp [Tests.ind,h]

theorem Tests.mean_not {A : Type} [Fintype A] [Nonempty A] (f : A → Prop) :
    (𝔼 x, Tests.ind (¬f x)) = 1 - 𝔼 x, Tests.ind (f x) := by
  simp_rw [Tests.ind_not]
  rw [expect_sub_distrib, Fintype.expect_const]

namespace Frame

variable (F K : Type) [Field F] [Fintype F] [DecidableEq F] [Fintype K] [DecidableEq K]

def firstChance := (1 - markRate (Fintype.card K)) ^ (pairs F K).card

def firstRate (τ : ℝ) := ratio (Fintype.card K) τ *
  (1 - markRate (Fintype.card K)) ^ ((Fintype.card Fˣ) - 1) * firstChance F K

variable {K} {τ : ℝ}

theorem firstChance_pos (hm : 3 ≤ Fintype.card K) : 0 < firstChance F K :=
  pow_pos (sub_pos.mpr (markRate_lt_one hm)) _

theorem firstChance_le (hm : 3 ≤ Fintype.card K) : firstChance F K ≤ 1 :=
  pow_le_one₀ (sub_pos.mpr (markRate_lt_one hm)).le (sub_le_self _ (markRate_pos hm).le)

theorem firstRate_pos (hm : 3 ≤ Fintype.card K) (ht : τ < 1) :
    0 < firstRate F K τ :=
  mul_pos (mul_pos (ratio_pos hm ht) (pow_pos (sub_pos.mpr (markRate_lt_one hm)) _))
    (firstChance_pos F hm)

theorem firstRate_le (hm : 3 ≤ Fintype.card K) (ht : τ < 1) :
    firstRate F K τ ≤ 1 := by
  have h := sub_pos.mpr (markRate_lt_one hm)
  have ht' := ((mul_le_of_le_one_left (pow_nonneg h.le (Fintype.card Fˣ - 1))
    (ratio_lt_one hm ht).le).trans (pow_le_one₀ h.le (sub_le_self _ (markRate_pos hm).le)))
  exact (mul_le_of_le_one_left (firstChance_pos F hm).le ht').trans (firstChance_le F hm)
variable {F} {𝕂 A B C : Type} {L : ℕ}
    [AddCommGroup K] [Module F K] [Field 𝕂] [Algebra F 𝕂] [Fintype 𝕂] [DecidableEq 𝕂]
    [Fintype A] [Nonempty A] [Fintype B] [Nonempty B] [Fintype C] [Nonempty C]
    (g : Frame F K 𝕂)
    {f : A → Prop} {b : B → Prop}
    (hf : (𝔼 v, Tests.ind (f v)) = markRate (Fintype.card K))
    (hb : (𝔼 v, Tests.ind (b v)) = 1 - ratio (Fintype.card K) τ)

include hf hb

theorem firstPointTests_mean {Y : State K 𝕂 L} {z : Shade K 𝕂} (h : g.regular Y.2.1 z.2) :
    (𝔼 s : Trial K 𝕂 A B C, Tests.ind ((g.firstPointTests Y z).holds
      (fun v => ¬f v) (fun v => ¬b v) (fun _ _ _ => True) s)) = firstChance F K := by
  have hf' := (Tests.mean_not f).trans (congrArg (1 - ·) hf)
  have hb' := (Tests.mean_not b).trans (congrArg (1 - ·) hb)
  rw [Tests.expect_holds _ hf' hb' (r := 1) (by intro; simp [Tests.ind])
    (by simp [firstPointTests]), g.firstPointTests_card h]
  simp [firstPointTests, firstChance]

theorem firstLineTests_mean {a : Dir F K} {Y : State K 𝕂 L} {w x : 𝕂}
    (h : g.regular (Y.2.1 + g.axis a x) w) :
    (𝔼 s : Trial K 𝕂 A B C, Tests.ind ((g.firstLineTests a Y w x).holds
      (fun v => ¬f v) (fun v => ¬b v) (fun _ _ _ => True) s)) = firstRate F K τ := by
  have hf' := (Tests.mean_not f).trans (congrArg (1 - ·) hf)
  have hb' := (Tests.mean_not b).trans (congrArg (1 - ·) hb)
  rw [Tests.expect_holds _ hf' hb' (r := 1) (by intro; simp [Tests.ind])
    (by simp [firstLineTests]), g.firstLineTests_card h, pow_add]
  simp only [firstRate, firstChance, firstLineTests, card_singleton, pow_one, one_pow]
  ring

end Frame
end ACPD.General
