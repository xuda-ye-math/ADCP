import General.Backup.Mean

/-!
# The two backup degree estimates

At a point we keep every nonzero offset and remove irregular long targets.
On a specified line we remove the exceptional line parameters. Both
calculations use the same target degree and the same constant, independent
of the extension field and of the dependence between tokens of one block.
-/

noncomputable section
namespace ADCP.General.Frame
open Finset
open scoped Classical BigOperators

variable {F K 𝕂 : Type} {L : ℕ} [Field F] [AddCommGroup K] [Module F K]
    [Field 𝕂] [Algebra F 𝕂] [Fintype K] [DecidableEq K]
variable (g : Frame F K 𝕂)
variable [Fintype F] [DecidableEq F] [DecidableEq 𝕂] [Fintype 𝕂] [CharP F 2]
variable {A B C : Type} [Fintype A] [Nonempty A] [Fintype B] [Nonempty B]
    [Fintype C] [Nonempty C] {τ : ℝ} {f : A → Prop} {b : B → Prop}
    {P : K × 𝕂 → C → Finset (Token F L)}
    {W : Finset 𝕂} (hm : 3 ≤ Fintype.card K) (ht₀ : 0 < τ) (ht : τ < 1)
    (hf : (𝔼 s, Tests.ind (f s)) = markRate (Fintype.card K))
    (hb : (𝔼 s, Tests.ind (b s)) = 1 - ratio (Fintype.card K) τ)
    (hP : ∀ j e, (𝔼 s, Tests.ind (e ∈ P j s)) = τ)

include hm ht₀ ht hf hb hP

/-- The expected cost at a point with nonzero first sum. Only the number of
long targets in the palette enters the rounding estimate. -/
theorem backup_pointCost_le
    (hW : W.card = ⌊ratio (Fintype.card K) τ * Fintype.card 𝕂⌋₊)
    (Y : State K 𝕂 L) (hY : sum₁ Y.2.1 ≠ 0) :
    (𝔼 s : Trial K 𝕂 A B C, (g.web L).pointCost (backup (flags f b s))
      (g.nextLine (flags f b s) W (table P s))
      (backupRate (Fintype.card K) (Fintype.card Fˣ) τ * Fintype.card 𝕂) Y) ≤
        backupCost (Fintype.card K) (Fintype.card Fˣ) * Fintype.card 𝕂 := by
  let m := Fintype.card K
  let u := Fintype.card Fˣ
  let d := backupWidth m u
  let offsets := (univ : Finset K).erase 0
  let good := W.filter (g.regular Y.2.1)
  let S := offsets ×ˢ W
  let T := offsets ×ˢ good
  have hr : Fintype.card (Dir F K) = m * u := Fintype.card_prod _ _
  have hd : Fintype.card (Dir F K) ≤ d := by
    rw [hr]
    exact (Nat.le_succ _).trans (le_backupWidth Fintype.card_pos)
  have hS (z : Shade K 𝕂) : z ∈ S ↔ z.1 ≠ 0 ∧ z.2 ∈ W := by
    simp [S, offsets]
  have hT (z : Shade K 𝕂) :
      z ∈ T ↔ z.1 ≠ 0 ∧ z.2 ∈ W ∧ g.regular Y.2.1 z.2 := by
    simp [T, good, offsets]
  have hgood : W.card ≤ good.card + Fintype.card (Dir F K) :=
    (card_filter_add_card_filter_not (s := W) (g.regular Y.2.1)).ge.trans
      (Nat.add_le_add_left (g.card_irregular_target_le hY W) _)
  have herr : S.card ≤ T.card + d := by
    simp only [S, T, card_product]
    refine (Nat.mul_le_mul_left offsets.card hgood).trans ?_
    rw [Nat.mul_add, hr]
    exact Nat.add_le_add_left (Nat.mul_le_mul (card_le_univ _) (Nat.le_succ _)) _
  refine Tests.costBound (fun s => backup (flags f b s) Y)
    (fun s => (g.web L).pass (g.nextLine (flags f b s) W (table P s)) Y)
    S T (g.backupPointTests Y) f b (fun j e v => e ∉ P j v) m (Fintype.card 𝕂) d
    (backupPointRate m u τ) (backupRate m u τ * Fintype.card 𝕂) Fintype.card_pos
    (backupPointRate_pos hm ht).le (backupPointRate_le_one hm ht₀ ht)
    ?_ (product_subset_product Subset.rfl (filter_subset _ _)) herr ?_ ?_ ?_ ?_ ?_
  · simp only [S, card_product]
    exact Nat.mul_le_mul (card_le_univ _) (card_le_univ _)
  · have hs : S.card = (m-1) * W.card := by simp [S, offsets, m]
    rw [hs]
    exact backupPoint_bias hm Fintype.card_pos ht₀ ht hW
  · intro s _ z h
    obtain ⟨hκ, hw, _⟩ := (g.backupPointTests_iff f b P W s Y z).mp h
    exact (hS z).mpr ⟨hκ, hw⟩
  · intro s _ z hz
    obtain ⟨hκ, hw, _⟩ := (hT z).mp hz
    rw [g.backupPointTests_iff, and_iff_right hκ, and_iff_right hw]
  · intro z hz
    obtain ⟨hκ, _, hreg⟩ := (hT z).mp hz
    exact g.expect_backupPointTests hf hb hP hκ hreg
  · exact g.backupPoint_sparse Y T (fun z hz => ((hT z).mp hz).1) hd

/-- The expected cost at a line whose prescribed target differs from its
label. This estimate holds for every palette, irrespective of its size. -/
theorem backup_lineCost_le (a : Dir F K) (Y : State K 𝕂 L) (z : Shade K 𝕂)
    (hz : z.2 ≠ g.label a Y.2.1) :
    (𝔼 s : Trial K 𝕂 A B C, (g.web L).lineCost (backup (flags f b s))
      (g.nextLine (flags f b s) W (table P s))
      (backupRate (Fintype.card K) (Fintype.card Fˣ) τ * Fintype.card 𝕂) a Y z) ≤
        backupCost (Fintype.card K) (Fintype.card Fˣ) * Fintype.card 𝕂 := by
  by_cases hκ : z.1 = 0
  · have hfalse (s : Trial K 𝕂 A B C) :
        ¬ g.nextLine (flags f b s) W (table P s) a ((g.web L).root a Y) z :=
      fun h => h.1 hκ
    simp only [Web.lineCost, hfalse, ite_false, Fintype.expect_const]
    exact mul_nonneg (backupCost_nonneg _ _) (Nat.cast_nonneg _)
  let m := Fintype.card K
  let u := Fintype.card Fˣ
  let d := backupWidth m u
  let T := univ.filter fun t => g.regular (Y.2.1 + g.axis a t) z.2
  have hd : Fintype.card (Dir F K) + 1 ≤ d := by
    rw [show Fintype.card (Dir F K) = m * u from Fintype.card_prod _ _]
    exact le_backupWidth Fintype.card_pos
  have herr : (univ : Finset 𝕂).card ≤ T.card + d :=
    (card_filter_add_card_filter_not (s := univ)
      (fun t => g.regular (Y.2.1 + g.axis a t) z.2)).ge.trans
      (Nat.add_le_add_left ((g.card_irregular_line_le hz univ).trans hd) _)
  refine Tests.costBound
    (fun s => g.nextLine (flags f b s) W (table P s) a ((g.web L).root a Y) z)
    (fun s t => backup (flags f b s) (g.slide a Y t) ∧
      (g.web L).pass (g.nextLine (flags f b s) W (table P s)) (g.slide a Y t) z)
    univ T (fun t => g.backupLineTests a (g.slide a Y t) z)
    f b (fun j e v => e ∉ P j v) m (Fintype.card 𝕂) d (backupRate m u τ)
    (backupRate m u τ * Fintype.card 𝕂) Fintype.card_pos
    (backupRate_pos hm ht).le (backupRate_le_one hm ht₀ ht)
    ?_ (filter_subset _ _) herr ?_ (fun _ _ _ _ => mem_univ _) ?_ ?_ ?_
  · rw [card_univ]
    exact Nat.le_mul_of_pos_left _ Fintype.card_pos
  · rw [card_univ, mul_comm, sub_self, abs_zero]
    exact Nat.cast_nonneg _
  · intro s ha t _
    rw [web_root, nextLine_line] at ha
    exact g.backupLineTests_iff f b P W s a Y z ha t
  · intro t ht
    exact g.expect_backupLineTests hf hb hP hκ (mem_filter.mp ht).2 a
  · exact g.backupLine_sparse a Y z T hκ ((Nat.le_succ _).trans hd)

end ADCP.General.Frame
