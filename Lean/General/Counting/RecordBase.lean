import General.Counting.RecordShort
import General.Policy.Rules
import General.Matching.WebPick

/-!
# Assignments and records

A matched point reports its selected shade and the full short sum.
Unreserved points with proposals use one fixed marked direction. We
keep a record only when its color is in the palette and recovery from
the reported color is possible. The eventual encoder may act arbitrarily
on colors outside the palette.
-/

noncomputable section
namespace ACPD.General.Frame
open Finset Tests
open scoped Classical BigOperators

abbrev History (K 𝕂 : Type) (L t : ℕ) := Fin t → Web.Offer (State K 𝕂 L) K 𝕂
abbrev Action (F K 𝕂 : Type) [Field F] (L : ℕ) := (K × 𝕂) × Token F L
abbrev Report (F K 𝕂 : Type) [Field F] (L : ℕ) := Fˣ × Paint K 𝕂 L

variable {F K 𝕂 : Type} {L t₀ t₁ : ℕ} [Field F] [AddCommGroup K] [Module F K]
    [Field 𝕂] [Algebra F 𝕂] [Fintype K] [DecidableEq K]
variable (g : Frame F K 𝕂) (u : Flags K 𝕂) (W₀ W : Finset 𝕂)
    (w₀ : History K 𝕂 L t₀) (w₁ : History K 𝕂 L t₁) (U : Mask (K × 𝕂) F L)

/-- Choose using only the marks, independently of the permitted table. -/
def markedDir (Y : State K 𝕂 L) : Dir F K :=
  if h : ∃ a, g.singleMark u Y a then h.choose else (0, 1)

theorem markedDir_spec {Y : State K 𝕂 L} (h : ∃ a, g.singleMark u Y a) :
    g.singleMark u Y (g.markedDir u Y) := by
  rw [markedDir, dite_eq_left h]
  exact h.choose_spec

/-- The mark required by a proposal or by a paired probe at a fixed output. -/
def needed (X : State K 𝕂 L) (o : Report F K 𝕂 L) (a : Dir F K) : Prop :=
  let b := dirAt X.1 o.1 o.2.1
  a.1 ≠ b.1 ∧ u.mark (o.2.1, g.joint a b X.2.1 o.2.2.1)

variable [Fintype F] [DecidableEq F]

/-- Ordered pairs suffice to bound the excess number of records. -/
def duplicates (X : State K 𝕂 L) (o : Report F K 𝕂 L) : ℝ :=
  ∑ a, ∑ b, ind (a ≠ b ∧ g.needed u X o a ∧ g.needed u X o b)

variable [NeZero L]

/-- A matched point reports its translated offset, long target and short sum. -/
def coat (Y : State K 𝕂 L) (z : Shade K 𝕂) : Paint K 𝕂 L :=
  (Y.1 + z.1, z.2, ∑ i, Y.2.2 i)

variable [Fintype 𝕂] [DecidableEq 𝕂]

abbrev firstPick (Y : State K 𝕂 L) : Option (Shade K 𝕂) :=
  (g.web L).pick (g.primary u) (g.firstLine u W₀) w₀ Y

abbrev nextPick (Y : State K 𝕂 L) : Option (Shade K 𝕂) :=
  (g.web L).pick (backup u) (g.nextLine u W U) w₁ Y

/-- The unencoded assignment. Unmatched live points use the zero fallback. -/
def paint (Y : State K 𝕂 L) : Paint K 𝕂 L :=
  if g.primary u Y then (g.firstPick u W₀ w₀ Y).elim 0 (coat Y)
  else if backup u Y then (g.nextPick u W w₁ U Y).elim 0 (coat Y)
  else g.proposed (g.markedDir u Y) Y

/-- Three possibilities that can be recovered, for incoming direction a. -/
def recorded (a : Dir F K) (Y : State K 𝕂 L) (C : Paint K 𝕂 L) : Prop :=
  (∃ z, g.firstPick u W₀ w₀ Y = some z ∧ C = coat Y z) ∨
  (∃ b : Dir F K, a.1 ≠ b.1 ∧ g.singleMark u Y b ∧ g.label b Y.2.1 ∈ W ∧
    C = g.proposed b Y) ∨
  ∃ z, g.nextPick u W w₁ U Y = some z ∧ C = coat Y z

/-- Cost of discarding incoming actions at the destination. -/
def loss (a : Dir F K) (Y : State K 𝕂 L) : ℝ :=
  ind (g.primary u Y ∧ g.firstPick u W₀ w₀ Y = none) +
  ind (backup u Y ∧ g.nextPick u W w₁ U Y = none) +
  (∑ b : Dir F K, ind (b.1 = a.1 ∧ g.singleMark u Y b)) +
  ∑ b, ind (g.singleMark u Y b ∧ g.label b Y.2.1 ∉ W)

omit [NeZero L] in
theorem loss_nonneg (a : Dir F K) (Y : State K 𝕂 L) :
    0 ≤ g.loss u W₀ W w₀ w₁ U a Y :=
  add_nonneg (add_nonneg (add_nonneg (ind_nonneg _) (ind_nonneg _))
    (sum_nonneg fun _ _ => ind_nonneg _)) (sum_nonneg fun _ _ => ind_nonneg _)

theorem recorded_mem (hW : W₀ ⊆ W) {a : Dir F K} {Y : State K 𝕂 L} {C : Paint K 𝕂 L}
    (h : g.recorded u W₀ W w₀ w₁ U a Y C) : C.2.1 ∈ W := by
  rcases h with ⟨z, hz, rfl⟩ | ⟨b, _, _, hw, rfl⟩ | ⟨z, hz, rfl⟩
  · exact hW (((g.pass_first u W₀ Y z).mp ((g.web L).pick_some_spec hz).2).2.1)
  · exact hw
  · exact ((g.pass_next u W U Y z).mp ((g.web L).pick_some_spec hz).2).2.1

theorem recorded_of_loss_lt_one {a : Dir F K} {Y : State K 𝕂 L}
    (h : g.loss u W₀ W w₀ w₁ U a Y < 1) :
    g.recorded u W₀ W w₀ w₁ U a Y (g.paint u W₀ W w₀ w₁ U Y) := by
  let p := g.primary u Y ∧ g.firstPick u W₀ w₀ Y = none
  let n := backup u Y ∧ g.nextPick u W w₁ U Y = none
  let f := fun b : Dir F K => ind (b.1 = a.1 ∧ g.singleMark u Y b)
  let k := fun b => ind (g.singleMark u Y b ∧ g.label b Y.2.1 ∉ W)
  have hp := ind_nonneg p
  have hn := ind_nonneg n
  have hf : ∀ b, 0 ≤ f b := fun _ => ind_nonneg _
  have hk : ∀ b, 0 ≤ k b := fun _ => ind_nonneg _
  have hf' := sum_nonneg (s := univ) fun b _ => hf b
  have hk' := sum_nonneg (s := univ) fun b _ => hk b
  change ind p + ind n + (∑ b, f b) + ∑ b, k b < 1 at h
  unfold paint
  by_cases hy : g.primary u Y
  · rw [ite_eq_left hy]
    cases he : g.firstPick u W₀ w₀ Y with
    | some z => exact Or.inl ⟨z, he, rfl⟩
    | none =>
      have he' : ind p = 1 := by simp [ind, p, hy, he]
      linarith only [h, hn, hf', hk', he']
  rw [ite_eq_right hy]
  by_cases hr : backup u Y
  · rw [ite_eq_left hr]
    cases he : g.nextPick u W w₁ U Y with
    | some z => exact Or.inr (Or.inr ⟨z, he, rfl⟩)
    | none =>
      have he' : ind n = 1 := by simp [ind, n, hr, he]
      linarith only [h, hp, hf', hk', he']
  rw [ite_eq_right hr]
  have hm : ∃ b, g.singleMark u Y b := by
    by_contra hm
    exact hy ⟨hr, fun b hb => hm ⟨b, hb⟩⟩
  let b := g.markedDir u Y
  have hb : g.singleMark u Y b := g.markedDir_spec u hm
  refine Or.inr (Or.inl ⟨b, ?_, hb, ?_, rfl⟩)
  · intro he
    have he' : f b = 1 := by simp [f, ind, he, hb]
    have hs := single_le_sum (f := f) (fun i _ => hf i) (mem_univ b)
    linarith only [h, hp, hn, hs, hk', he']
  · by_contra he
    have he' : k b = 1 := by simp [k, ind, he, hb]
    have hs := single_le_sum (f := k) (fun i _ => hk i) (mem_univ b)
    linarith only [h, hp, hn, hs, hf', he']

end ACPD.General.Frame
