import Mixed.Product.Basic
import General.Actions.Batch

/-! # Realizing an exact rational fraction of the offered tokens -/

noncomputable section
namespace ACPD.Mixed
open Finset
open scoped Classical BigOperators

def RationalRate (τ : ℝ) : Prop :=
  ∃ a b : ℕ, 0 < b ∧ τ = (a:ℝ) / b

end ACPD.Mixed
