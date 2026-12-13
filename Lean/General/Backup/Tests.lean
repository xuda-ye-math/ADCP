import General.Policy.Rules
import General.Geometry.StarsCount

/-!
# Coordinates tested by a backup edge

At a point the extra coordinates consist of one mark per pair of mate
directions and one mask entry per direction. A live line already supplies
its own mark and mask entry. The remaining tests include the reserve coin.
-/

noncomputable section
namespace ADCP.General.Frame
open Finset
open scoped Classical BigOperators

variable {F K 𝕂 : Type} {L : ℕ} [Field F] [AddCommGroup K] [Module F K]
    [Field 𝕂] [Algebra F 𝕂] [Fintype K] [DecidableEq K]
variable (g : Frame F K 𝕂)

def backupMark (Y : State K 𝕂 L) (z : Shade K 𝕂) (a : Dir F K) : Place K 𝕂 :=
  (Y.1 + z.1, g.joint a (mate z.1 a) Y.2.1 z.2)

def backupCheck (Y : State K 𝕂 L) (z : Shade K 𝕂) (a : Dir F K) :
    (K × 𝕂) × Token F L :=
  (g.capture a Y z.1 z.2, a.2, Y.2.2 a.1)

@[simp] theorem backupMark_slide (Y : State K 𝕂 L) (z : Shade K 𝕂) (a : Dir F K) (t : 𝕂) :
    g.backupMark (g.slide a Y t) z a = g.backupMark Y z a := by
  simp [backupMark, slide]

@[simp] theorem backupCheck_slide (Y : State K 𝕂 L) (z : Shade K 𝕂) (a : Dir F K) (t : 𝕂) :
    g.backupCheck (g.slide a Y t) z a = g.backupCheck Y z a := by
  rw [backupCheck, backupCheck, capture_slide]
  rfl

@[simp] theorem backupMark_mate [CharP F 2] (Y : State K 𝕂 L) (z : Shade K 𝕂) (a : Dir F K) :
    g.backupMark Y z (mate z.1 a) = g.backupMark Y z a := by
  simp only [backupMark, joint_mate_mate]

theorem backupMark_eq_iff [CharP F 2] {Y : State K 𝕂 L} {z : Shade K 𝕂}
    (hκ : z.1 ≠ 0) (hr : g.regular Y.2.1 z.2) (a b : Dir F K) :
    g.backupMark Y z a = g.backupMark Y z b ↔ a = b ∨ a = mate z.1 b := by
  simp only [backupMark, Prod.mk.injEq, true_and, g.joint_mate_eq_iff hκ hr.2]

variable [Fintype F] [DecidableEq F] [DecidableEq 𝕂]

def backupPointTests (Y : State K 𝕂 L) (z : Shade K 𝕂) :
    Tests (Place K 𝕂) (K × 𝕂) (Token F L) where
  marks := univ.image (g.backupMark Y z)
  coins := ∅
  checks := univ.image (g.backupCheck Y z)

def backupLineTests (a : Dir F K) (Y : State K 𝕂 L) (z : Shade K 𝕂) :
    Tests (Place K 𝕂) (K × 𝕂) (Token F L) where
  marks := (g.backupPointTests Y z).marks.erase (g.backupMark Y z a)
  coins := {(Y.1, Y.2.1)}
  checks := (g.backupPointTests Y z).checks.erase (g.backupCheck Y z a)

section Counts
variable {Y : State K 𝕂 L} {z : Shade K 𝕂}

/-- Every mark has the two distinct preimages a and its mate. -/
theorem card_backup_marks [CharP F 2] (hκ : z.1 ≠ 0) (hr : g.regular Y.2.1 z.2) :
    (g.backupPointTests Y z).marks.card = Fintype.card (Dir F K) / 2 := by
  let f := g.backupMark Y z
  have hf (x : Place K 𝕂) (hx : x ∈ univ.image f) :
      (univ.filter fun a => f a = x).card = 2 := by
    obtain ⟨b, _, rfl⟩ := mem_image.mp hx
    have he : (univ.filter fun a => f a = f b) = {b, mate z.1 b} := by
      ext a
      simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton,
        f, g.backupMark_eq_iff hκ hr]
    rw [he, card_pair (mate_ne hκ b).symm]
  rw [← card_univ, card_eq_sum_card_image f univ, sum_const_nat hf, Nat.mul_div_cancel _ (by decide)]
  rfl

theorem card_backup_checks (hκ : z.1 ≠ 0) (hs : sum₁ Y.2.1 ≠ 0) :
    (g.backupPointTests Y z).checks.card = Fintype.card (Dir F K) := by
  change (univ.image (g.backupCheck Y z)).card = _
  rw [card_image_of_injective, card_univ]
  exact fun _ _ h => g.capture_injective hκ hs z.2 (congrArg Prod.fst h)

theorem backupCheck_injOn (hκ : z.1 ≠ 0) (hs : sum₁ Y.2.1 ≠ 0) :
    Set.InjOn Prod.fst ((g.backupPointTests Y z).checks : Set ((K × 𝕂) × Token F L)) := by
  intro x hx y hy he
  obtain ⟨a, _, rfl⟩ := mem_image.mp hx
  obtain ⟨b, _, rfl⟩ := mem_image.mp hy
  exact congrArg (g.backupCheck Y z) (g.capture_injective hκ hs z.2 he)

theorem card_backup_line_marks [CharP F 2] (hκ : z.1 ≠ 0)
    (hr : g.regular Y.2.1 z.2) (a : Dir F K) :
    (g.backupLineTests a Y z).marks.card = Fintype.card (Dir F K) / 2 - 1 := by
  have h : g.backupMark Y z a ∈ (g.backupPointTests Y z).marks :=
    mem_image_of_mem _ (mem_univ a)
  rw [backupLineTests, card_erase_of_mem h, g.card_backup_marks hκ hr]

theorem card_backup_line_checks (hκ : z.1 ≠ 0) (hs : sum₁ Y.2.1 ≠ 0) (a : Dir F K) :
    (g.backupLineTests a Y z).checks.card = Fintype.card (Dir F K) - 1 := by
  have h : g.backupCheck Y z a ∈ (g.backupPointTests Y z).checks :=
    mem_image_of_mem _ (mem_univ a)
  rw [backupLineTests, card_erase_of_mem h, g.card_backup_checks hκ hs]

theorem backupLineCheck_injOn (hκ : z.1 ≠ 0) (hs : sum₁ Y.2.1 ≠ 0) (a : Dir F K) :
    Set.InjOn Prod.fst ((g.backupLineTests a Y z).checks : Set ((K × 𝕂) × Token F L)) :=
  (g.backupCheck_injOn hκ hs).mono (fun _ h => (mem_erase.mp h).2)

end Counts

section Equivalence
variable {A B C : Type} (f : A → Prop) (b : B → Prop)
    (P : K × 𝕂 → C → Finset (Token F L)) (W : Finset 𝕂) (s : Trial K 𝕂 A B C)

theorem backupPointTests_iff (Y : State K 𝕂 L) (z : Shade K 𝕂) :
    (g.web L).pass (g.nextLine (flags f b s) W (table P s)) Y z ↔
      z.1 ≠ 0 ∧ z.2 ∈ W ∧
        (g.backupPointTests Y z).holds f b (fun j e u => e ∉ P j u) s := by
  rw [g.pass_next]
  simp only [Tests.holds, backupPointTests, forall_mem_image, mem_univ, true_implies,
    notMem_empty, false_implies, implies_true, true_and, backupMark, backupCheck, table, flags]

private theorem forall_erase_iff {I : Type} [DecidableEq I] {p : I → Prop} {x : I}
    (hx : p x) (S : Finset I) : (∀ i ∈ S.erase x, p i) ↔ ∀ i ∈ S, p i := by
  constructor
  · intro h i hi
    by_cases he : i = x
    · rwa [he]
    exact h i (mem_erase.mpr ⟨he, hi⟩)
  · exact fun h i hi => h i (mem_erase.mp hi).2

/-- On a demanded line, every position inherits the two erased tests. -/
theorem backupLineTests_iff (a : Dir F K) (Y : State K 𝕂 L) (z : Shade K 𝕂)
    (ha : g.nextLine (flags f b s) W (table P s) a Y z) (t : 𝕂) :
    backup (flags f b s) (g.slide a Y t) ∧
      (g.web L).pass (g.nextLine (flags f b s) W (table P s)) (g.slide a Y t) z ↔
        (g.backupLineTests a (g.slide a Y t) z).holds f b (fun j e u => e ∉ P j u) s := by
  rw [g.backupPointTests_iff, and_iff_right ha.1, and_iff_right ha.2.1]
  have hm : f (s.1 (g.backupMark (g.slide a Y t) z a)) := by
    rw [g.backupMark_slide]
    exact ha.2.2.1
  have hc : (g.backupCheck (g.slide a Y t) z a).2 ∉
      P (g.backupCheck (g.slide a Y t) z a).1 (s.2.2 (g.backupCheck (g.slide a Y t) z a).1) := by
    rw [g.backupCheck_slide]
    exact ha.2.2.2
  simp only [Tests.holds, backupLineTests, mem_singleton, forall_eq]
  rw [forall_erase_iff (p := fun i => f (s.1 i)) hm,
    forall_erase_iff (p := fun j : (K × 𝕂) × Token F L => j.2 ∉ P j.1 (s.2.2 j.1)) hc]
  simp only [backup, flags, backupPointTests, notMem_empty, false_implies, implies_true, true_and]
  tauto

end Equivalence
end ADCP.General.Frame
