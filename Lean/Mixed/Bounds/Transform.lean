import Mixed.Product.Basic

/-! # Laplace transform of the degree of a uniform vertex -/

noncomputable section
namespace ACPD.Mixed.Factor
open Finset
open scoped Classical BigOperators

def laplace (A : Factor) (p : ℝ) : ℝ := 𝔼 x : A.V, Real.exp (-p * A.deg x)

end ACPD.Mixed.Factor
