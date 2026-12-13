import ACPD.P3.Main
import ACPD.Binary.Existence

/-!
# The domination number of the Cartesian powers of P₃

Here γ is the minimum size of a subset of the ternary words whose closed
neighborhoods cover all words. The full sequence of dimensions is used.
-/

noncomputable section
namespace ACPD
open Filter
open scoped Topology Asymptotics

/-- The normalized domination density for P₃ tends to one. -/
theorem acpd_p3 :
    Tendsto (fun n : ℕ => (1 + (4 : ℝ) * n / 3) * gamma n / 3^n) atTop (𝓝 1) :=
  acpd_of_frozen frozen_supply

/-- Normalization by the leading term alone. -/
theorem acpd_p3_ratio :
    Tendsto (fun n : ℕ => 4 * (n : ℝ) * gamma n / 3^(n+1)) atTop (𝓝 1) :=
  ratio_of_acpd acpd_p3

/-- An equivalent formulation in asymptotic notation. -/
theorem gamma_p3_asymptotic :
    (fun n : ℕ => (gamma n : ℝ)) ~[atTop] (fun n : ℕ => (3 : ℝ)^(n+1) / (4*n)) := by
  apply Asymptotics.isEquivalent_of_tendsto_one
  apply acpd_p3_ratio.congr
  intro n
  rw [Pi.div_apply, div_div_eq_mul_div]
  ring

end ACPD
