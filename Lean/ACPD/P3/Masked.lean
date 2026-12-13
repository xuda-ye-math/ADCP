import ACPD.P3.Path

/-!
# Masked binary colorings at availability 2/3

We average over uniform pairs (word, bits). The mask marks the positions with
letter 2 in the word. Thus each coordinate is independently blocked with
probability 1/3, independently of the binary input.
-/
noncomputable section
open Filter
namespace ACPD

abbrev Bits (b : ℕ) := Fin b → ZMod 2
abbrev Coloring (b q : ℕ) := Bits b → Bits b → Fin q

def endA {b : ℕ} (x : Word b) : Bits b := fun i => if x i = 0 then 1 else 0
def endB {b : ℕ} (x : Word b) : Bits b := fun i => if x i = 2 then 1 else 0

def flip {b : ℕ} (x : Bits b) (i : Fin b) : Bits b :=
  Function.update x i (x i + 1)

open scoped Classical in
def available {b q : ℕ} (F : Coloring b q) (x B : Bits b) : Finset (Fin q) :=
  (Finset.univ.filter (fun i => B i = 0)).image (fun i => F (flip x i) B)

open scoped Classical in
def sensitive {b q : ℕ} (F : Coloring b q) (x B : Bits b) : Finset (Fin b) :=
  Finset.univ.filter (fun i => F x (flip B i) ≠ F x B)

def meanU {b q : ℕ} (F : Coloring b q) : ℝ :=
  (∑ w : Word b, ∑ x : Bits b, ((available F x (endB w)).card : ℝ)) / (3^b * 2^b)

def meanI {b q : ℕ} (F : Coloring b q) : ℝ :=
  (∑ w : Word b, ∑ x : Bits b, ((sensitive F x (endB w)).card : ℝ)) / (3^b * 2^b)

def GoodMasked (b : ℕ) (ε : ℝ) : Prop :=
  ∃ q : ℕ, 0 < q ∧ ∃ F : Coloring b q, |(q : ℝ) / b - 2 / 3| < ε ∧
    2 / 3 - ε < meanU F / b ∧ meanI F / b < ε

def MaskedSupply : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ B : ℕ, 0 < B →
    ∀ᶠ j : ℕ in atTop, GoodMasked (B * 2 ^ j) ε

end ACPD
