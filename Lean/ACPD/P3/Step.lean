import ACPD.P3.Masked

/-!
# The conclusion of one binary recursion step

This is a named proposition, with the actual finite quantities of the binary
model. It is a hypothesis only where explicitly listed as a theorem argument.
-/
noncomputable section
open Filter
namespace ACPD

def deficit {b q : ℕ} (F : Coloring b q) : ℝ := 1 - meanU F / q

def StepResult {b q : ℕ} (F : Coloring b q) (η : ℝ) (b' : ℕ) : Prop :=
  ∃ q' : ℕ, 0 < q' ∧ ∃ F' : Coloring b' q',
    meanU F / b - η ≤ meanU F' / b' ∧
    meanI F' / b' ≤ meanI F / b + η ∧
    deficit F' ≤ (deficit F)^2 + η

def BinaryStep : Prop :=
  ∀ (b q : ℕ), 0 < b → 0 < q → ∀ (F : Coloring b q),
    ∀ η : ℝ, 0 < η → ∀ᶠ k : ℕ in atTop, StepResult F η (b * 2^k)

end ACPD
