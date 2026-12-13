import General.Counting.LossMarks

/-!
# Mean excess of reports at a fixed output

Two distinct required directions read distinct marks unless the prescribed
long target is the label of the direction decoded from the offsets.
Only that one exceptional label is charged to each ordered pair.
-/

noncomputable section
namespace ACPD.General.Frame
open Finset Tests
open scoped Classical BigOperators

variable {F K 𝕂 A B C : Type} {L : ℕ} [Field F] [AddCommGroup K] [Module F K]
    [Field 𝕂] [Algebra F 𝕂] [Fintype K] [DecidableEq K] [Fintype 𝕂] [DecidableEq 𝕂]
    [Fintype A] [Nonempty A] [Fintype B] [Nonempty B] [Fintype C] [Nonempty C]
    (g : Frame F K 𝕂) {f : A → Prop} {b : B → Prop}
    (hf : (𝔼 s, ind (f s)) = markRate (Fintype.card K))

include hf

private theorem expect_needed_pair_le (X : State K 𝕂 L) (o : Report F K 𝕂 L)
    (a c : Dir F K) :
    (𝔼 s : Trial K 𝕂 A B C, ind (a ≠ c ∧ g.needed (flags f b s) X o a ∧
      g.needed (flags f b s) X o c)) ≤
        markRate (Fintype.card K) ^ 2 +
          ind (g.label (dirAt X.1 o.1 o.2.1) X.2.1 = o.2.2.1) := by
  let v := dirAt X.1 o.1 o.2.1
  by_cases he : g.label v X.2.1 = o.2.2.1
  · have hbad : ind (g.label v X.2.1 = o.2.2.1) = 1 := by simp [ind, he]
    exact (expect_le univ_nonempty fun _ _ => ind_le _).trans
      (hbad.ge.trans (le_add_of_nonneg_left (sq_nonneg _)))
  refine le_trans ?_ (le_add_of_nonneg_right (ind_nonneg _))
  by_cases hv : a ≠ c ∧ a.1 ≠ v.1 ∧ c.1 ≠ v.1
  · let place := fun e => (o.2.1, g.joint e v X.2.1 o.2.2.1)
    have hne : place a ≠ place c := fun h =>
      hv.1 (g.joint_left_inj hv.2.1 hv.2.2 (Ne.symm he) (congrArg Prod.snd h))
    refine le_of_eq (Eq.trans ?_ (expect_trial_pair (b := b) (C := C) hf hne))
    refine expect_congr rfl fun s _ => ind_iff ⟨?_, ?_⟩
    · exact fun h => ⟨h.2.1.2, h.2.2.2⟩
    · exact fun h => ⟨hv.1, ⟨hv.2.1, h.1⟩, ⟨hv.2.2, h.2⟩⟩
  · refine expect_le univ_nonempty fun s _ => ?_
    have hfalse : ¬ (a ≠ c ∧ g.needed (flags f b s) X o a ∧ g.needed (flags f b s) X o c) :=
      fun h => hv ⟨h.1, h.2.1.1, h.2.2.1⟩
    rw [ind, ite_eq_right hfalse]
    exact sq_nonneg _

variable [Fintype F] [DecidableEq F]

theorem expect_duplicates_at_le (X : State K 𝕂 L) (o : Report F K 𝕂 L) :
    (𝔼 s : Trial K 𝕂 A B C, g.duplicates (flags f b s) X o) ≤
      (Fintype.card (Dir F K) : ℝ)^2 * (markRate (Fintype.card K) ^ 2 +
        ind (g.label (dirAt X.1 o.1 o.2.1) X.2.1 = o.2.2.1)) := by
  simp only [duplicates, expect_sum_comm]
  refine (sum_le_sum (fun a _ => sum_le_sum (fun c _ =>
    g.expect_needed_pair_le (b := b) (C := C) hf X o a c))).trans ?_
  rw [sum_const, nsmul_eq_mul, sum_const, nsmul_eq_mul, card_univ, ← mul_assoc, ← sq]

/-- For every fixed report the exceptional decoded label has probability
exactly the reciprocal of the extension field size. -/
theorem expect_duplicates_le [NeZero L] (o : Report F K 𝕂 L) :
    (𝔼 s : Trial K 𝕂 A B C, 𝔼 X : State K 𝕂 L, g.duplicates (flags f b s) X o) ≤
      (Fintype.card (Dir F K) : ℝ)^2 *
        (markRate (Fintype.card K) ^ 2 + 1 / Fintype.card 𝕂) := by
  rw [expect_comm]
  refine (expect_le_expect fun X _ =>
    g.expect_duplicates_at_le (b := b) (C := C) hf X o).trans ?_
  rw [← mul_expect, expect_add_distrib, Fintype.expect_const,
    g.expect_label_of_offset L (fun i => dirAt i o.1 o.2.1) o.2.2.1]

end ACPD.General.Frame
