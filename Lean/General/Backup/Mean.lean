import General.Backup.Spread
import General.Backup.Rate

/-! # The free backup tests have the required means at regular positions -/

noncomputable section
namespace ADCP.General.Frame
open Finset
open scoped Classical BigOperators

private theorem missing_mean {U C : Type} [Fintype C] [Nonempty C]
    {P : C → Finset U} {τ : ℝ} (hP : ∀ e, (𝔼 s, Tests.ind (e ∈ P s)) = τ) (e : U) :
    (𝔼 s, Tests.ind (e ∉ P s)) = 1 - τ := by
  have h (s : C) : Tests.ind (e ∉ P s) = 1 - Tests.ind (e ∈ P s) := by
    by_cases he : e ∈ P s <;> simp [Tests.ind, he]
  simp_rw [h]
  rw [expect_sub_distrib, Fintype.expect_const, hP]

variable {F K 𝕂 : Type} {L : ℕ} [Field F] [AddCommGroup K] [Module F K]
    [Field 𝕂] [Algebra F 𝕂] [Fintype K] [DecidableEq K]
variable (g : Frame F K 𝕂)
variable [Fintype F] [DecidableEq F] [DecidableEq 𝕂] [Fintype 𝕂] [CharP F 2]
variable {A B C : Type} [Fintype A] [Nonempty A] [Fintype B] [Nonempty B]
    [Fintype C] [Nonempty C] {τ : ℝ} {f : A → Prop} {b : B → Prop}
    {P : K × 𝕂 → C → Finset (Token F L)}
    (hf : (𝔼 s, Tests.ind (f s)) = markRate (Fintype.card K))
    (hb : (𝔼 s, Tests.ind (b s)) = 1 - ratio (Fintype.card K) τ)
    (hP : ∀ j e, (𝔼 s, Tests.ind (e ∈ P j s)) = τ)
include hf hb hP

theorem expect_backupPointTests {Y : State K 𝕂 L} {z : Shade K 𝕂}
    (hκ : z.1 ≠ 0) (hr : g.regular Y.2.1 z.2) :
    (𝔼 s, Tests.ind ((g.backupPointTests Y z).holds f b (fun j e u => e ∉ P j u) s)) =
      backupPointRate (Fintype.card K) (Fintype.card Fˣ) τ := by
  rw [Tests.expect_holds (c := fun j e u => e ∉ P j u) _ hf hb (fun j => missing_mean (hP j))
    (g.backupCheck_injOn hκ hr.1), g.card_backup_marks hκ hr, g.card_backup_checks hκ hr.1]
  simp only [backupPointTests, card_empty, pow_zero, one_mul, backupPointRate, Dir, Fintype.card_prod]

theorem expect_backupLineTests {Y : State K 𝕂 L} {z : Shade K 𝕂}
    (hκ : z.1 ≠ 0) (hr : g.regular Y.2.1 z.2) (a : Dir F K) :
    (𝔼 s, Tests.ind ((g.backupLineTests a Y z).holds f b (fun j e u => e ∉ P j u) s)) =
      backupRate (Fintype.card K) (Fintype.card Fˣ) τ := by
  rw [Tests.expect_holds (c := fun j e u => e ∉ P j u) _ hf hb (fun j => missing_mean (hP j))
    (g.backupLineCheck_injOn hκ hr.1 a), g.card_backup_line_marks hκ hr,
    g.card_backup_line_checks hκ hr.1]
  simp only [backupLineTests, card_singleton, pow_one, backupRate, Dir, Fintype.card_prod]

end ADCP.General.Frame
