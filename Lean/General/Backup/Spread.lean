import General.Backup.Tests
import General.Probability.Spread

/-!
# Bounded overlap of the free backup coordinates

The first entry of a probe block recovers the offset for a fixed direction.
Consequently all offsets can be treated together at a point. Along a line
the erased mark excludes both directions of its pair, and the erased
mask entry excludes exactly the given direction at regular positions.
-/

noncomputable section
namespace ACPD.General.Frame
open Finset
open scoped Classical BigOperators

variable {F K 𝕂 : Type} {L : ℕ} [Field F] [AddCommGroup K] [Module F K]
    [Field 𝕂] [Algebra F 𝕂] [Fintype K] [DecidableEq K]
variable (g : Frame F K 𝕂)

theorem backupMark_shade_inj (Y : State K 𝕂 L) (a : Dir F K)
    {z z' : Shade K 𝕂} (hκ : z.1 ≠ 0)
    (h : g.backupMark Y z a = g.backupMark Y z' a) : z = z' := by
  rcases z with ⟨κ, w⟩
  rcases z' with ⟨κ', w'⟩
  have he : κ = κ' := add_left_cancel (congrArg Prod.fst h)
  subst κ'
  exact Prod.ext rfl (g.joint_target_injective (mate_ne hκ a).symm _ (congrArg Prod.snd h))

omit [DecidableEq K] in
theorem capture_shade_inj (Y : State K 𝕂 L) (a : Dir F K)
    {z z' : Shade K 𝕂} (hκ : z.1 ≠ 0)
    (h : g.capture a Y z.1 z.2 = g.capture a Y z'.1 z'.2) : z = z' := by
  rcases z with ⟨κ, w⟩
  rcases z' with ⟨κ', w'⟩
  have he : κ = κ' := smul_right_injective K (Units.ne_zero (a.2⁻¹))
    (add_left_cancel (congrArg Prod.fst h))
  subst κ'
  exact Prod.ext rfl (g.capture_target_injective a Y hκ h)

variable [Fintype F] [DecidableEq F] [DecidableEq 𝕂]

theorem backupPoint_sparse (Y : State K 𝕂 L) (T : Finset (Shade K 𝕂)) {d : ℕ}
    (hκ : ∀ z ∈ T, z.1 ≠ 0) (hd : Fintype.card (Dir F K) ≤ d) :
    Tests.sparse T (g.backupPointTests Y) d := by
  refine ⟨?_, Spread.empty T d, ?_⟩
  · refine Spread.cover univ (fun a z => g.backupMark Y z a) (card_univ.le.trans hd) ?_ ?_
    · intro z _ x hx
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
      exact ⟨a, ha, rfl⟩
    · exact fun a _ _ hz _ _ h => g.backupMark_shade_inj Y a (hκ _ hz) h
  · refine Spread.cover univ (fun a z => g.capture a Y z.1 z.2) (card_univ.le.trans hd) ?_ ?_
    · intro z _ x hx
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hi
      exact ⟨a, ha, rfl⟩
    · exact fun a _ _ hz _ _ h => g.capture_shade_inj Y a (hκ _ hz) h

theorem backupLine_sparse [CharP F 2] (a : Dir F K) (Y : State K 𝕂 L) (z : Shade K 𝕂)
    (T : Finset 𝕂) {d : ℕ} (hκ : z.1 ≠ 0) (hd : Fintype.card (Dir F K) ≤ d) :
    Tests.sparse T (fun t => g.backupLineTests a (g.slide a Y t) z) d := by
  refine ⟨?_, ?_, ?_⟩
  · refine Spread.cover (univ.filter fun b => a ≠ b ∧ a ≠ mate z.1 b)
      (fun b t => g.backupMark (g.slide a Y t) z b)
      ((card_le_univ _).trans hd) ?_ ?_
    · intro t _ x hx
      obtain ⟨hne, hx⟩ := mem_erase.mp hx
      obtain ⟨b, hb, rfl⟩ := mem_image.mp hx
      refine ⟨b, mem_filter.mpr ⟨hb, ?_, ?_⟩, rfl⟩
      · exact fun h => hne (congrArg (g.backupMark (g.slide a Y t) z) h.symm)
      · intro h
        exact hne ((g.backupMark_mate (g.slide a Y t) z b).symm.trans
          (congrArg (g.backupMark (g.slide a Y t) z) h.symm))
    · intro b hb x _ y _ h
      obtain ⟨hab, ham⟩ := (mem_filter.mp hb).2
      exact g.joint_add_axis_injective (mate_fst_ne hκ b).symm hab ham Y.2.1 z.2
        (congrArg Prod.snd h)
  · refine Spread.one (fun t => (Y.1, Y.2.1 + g.axis a t)) (Fintype.card_pos.trans_le hd)
      ?_ ?_
    · exact fun _ _ _ hx => mem_singleton.mp hx
    · exact fun _ _ _ _ h => g.axis_injective a (add_left_cancel (congrArg Prod.snd h))
  · refine Spread.cover (univ.erase a) (fun b t => g.capture b (g.slide a Y t) z.1 z.2)
      ((card_le_univ _).trans hd) ?_ ?_
    · intro t _ x hx
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
      obtain ⟨hne, hi⟩ := mem_erase.mp hi
      obtain ⟨b, hb, rfl⟩ := mem_image.mp hi
      exact ⟨b, mem_erase.mpr ⟨fun h => hne (congrArg (g.backupCheck (g.slide a Y t) z) h),
        hb⟩, rfl⟩
    · exact fun _ hb => (g.capture_slide_injective (mem_erase.mp hb).1 Y hκ z.2).injOn

end ACPD.General.Frame
