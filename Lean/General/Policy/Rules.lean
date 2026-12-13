import General.Geometry.StarsMate
import General.Probability.Tests

/-! # The two matching rules and their common randomness -/

noncomputable section
namespace ADCP.General
open Finset
open scoped Classical BigOperators

structure Flags (K 𝕂 : Type) where
  mark : Place K 𝕂 → Prop
  reserve : Place K 𝕂 → Prop

abbrev Trial (K 𝕂 A B C : Type) := Sample (Place K 𝕂) (K × 𝕂) A B C

section
variable {F K 𝕂 A B C : Type} [Field F] {L : ℕ}

def flags (a : A → Prop) (b : B → Prop) (u : Trial K 𝕂 A B C) : Flags K 𝕂 :=
  ⟨fun i => a (u.1 i), fun i => b (u.2.1 i)⟩

def table (P : K × 𝕂 → C → Finset (Token F L)) (u : Trial K 𝕂 A B C) :
    Mask (K × 𝕂) F L := fun j => P j (u.2.2 j)

end

namespace Frame
variable {F K 𝕂 : Type} {L : ℕ} [Field F] [AddCommGroup K] [Module F K]
    [Field 𝕂] [Algebra F 𝕂] [Fintype K] [DecidableEq K]
variable (g : Frame F K 𝕂) (u : Flags K 𝕂)

def singleMark (Y : State K 𝕂 L) (a : Dir F K) :=
  u.mark (Y.1, g.center a Y.2.1)

def primary (Y : State K 𝕂 L) :=
  ¬ u.reserve (Y.1, Y.2.1) ∧ ∀ a, ¬ g.singleMark u Y a

def firstLine (W₀ : Finset 𝕂) (a : Dir F K) (Y : State K 𝕂 L) (z : Shade K 𝕂) :=
  z.1 = 0 ∧ z.2 ∈ W₀ ∧ ¬ g.singleMark u Y a ∧
    ∀ b : Dir F K, a.1 ≠ b.1 → ¬ u.mark (Y.1, g.joint a b Y.2.1 z.2)

def backup (Y : State K 𝕂 L) :=
  u.reserve (Y.1, Y.2.1)

def nextLine (W : Finset 𝕂) (U : Mask (K × 𝕂) F L) (a : Dir F K) (Y : State K 𝕂 L)
    (z : Shade K 𝕂) :=
  z.1 ≠ 0 ∧ z.2 ∈ W ∧ u.mark (Y.1 + z.1, g.joint a (mate z.1 a) Y.2.1 z.2) ∧
    (a.2, Y.2.2 a.1) ∉ U (g.capture a Y z.1 z.2)

@[simp] theorem singleMark_line (Y : State K 𝕂 L) (a : Dir F K) :
    g.singleMark u (g.line a Y) a ↔ g.singleMark u Y a := by
  simp [singleMark, line]

@[simp] theorem firstLine_line (W₀ : Finset 𝕂) (a : Dir F K) (Y : State K 𝕂 L) (z : Shade K 𝕂) :
    g.firstLine u W₀ a (g.line a Y) z ↔ g.firstLine u W₀ a Y z := by
  simp [firstLine, singleMark, line]

@[simp] theorem nextLine_line (W : Finset 𝕂) (U : Mask (K × 𝕂) F L)
    (a : Dir F K) (Y : State K 𝕂 L) (z : Shade K 𝕂) :
    g.nextLine u W U a (g.line a Y) z ↔ g.nextLine u W U a Y z := by
  simp only [nextLine, capture_line]
  simp [line]

theorem pass_first (W₀ : Finset 𝕂) (Y : State K 𝕂 L) (z : Shade K 𝕂) :
    (g.web L).pass (g.firstLine u W₀) Y z ↔
      z.1 = 0 ∧ z.2 ∈ W₀ ∧ (∀ a, ¬ g.singleMark u Y a) ∧
        ∀ a b : Dir F K, a.1 ≠ b.1 → ¬ u.mark (Y.1, g.joint a b Y.2.1 z.2) := by
  simp only [Web.pass, web_root, firstLine_line]
  unfold firstLine
  constructor
  · intro h
    exact ⟨(h (0, 1)).1, (h (0, 1)).2.1, fun a => (h a).2.2.1, fun a => (h a).2.2.2⟩
  · rintro ⟨h, hw, hs, hd⟩ a
    exact ⟨h, hw, hs a, hd a⟩

theorem pass_next (W : Finset 𝕂) (U : Mask (K × 𝕂) F L) (Y : State K 𝕂 L) (z : Shade K 𝕂) :
    (g.web L).pass (g.nextLine u W U) Y z ↔
      z.1 ≠ 0 ∧ z.2 ∈ W ∧
        (∀ a, u.mark (Y.1 + z.1, g.joint a (mate z.1 a) Y.2.1 z.2)) ∧
        ∀ a, (a.2, Y.2.2 a.1) ∉ U (g.capture a Y z.1 z.2) := by
  simp only [Web.pass, web_root, nextLine_line]
  unfold nextLine
  constructor
  · intro h
    exact ⟨(h (0, 1)).1, (h (0, 1)).2.1, fun a => (h a).2.2.1, fun a => (h a).2.2.2⟩
  · rintro ⟨h, hw, hs, hd⟩ a
    exact ⟨h, hw, hs a, hd a⟩

end Frame
end ADCP.General
