import Mixed.Product.Basic

/-!
# The data used in recursive repair

For a fixed reserve graph B and a set T of requested vertices in B,
the cost on A is the least fraction of centers in A □ B covering every
pair with second coordinate in T. The price is that cost on B alone.
-/

noncomputable section
namespace ADCP.Mixed
open Finset
open scoped Classical BigOperators

structure Demand where
  cost : Factor → ℝ
  mass : ℝ
  price : ℝ
  cost_nn : ∀ A, 0 ≤ cost A
  mass_nn : 0 ≤ mass
  price_nn : 0 ≤ price
  base : ∀ A, cost A ≤ price
  similar : ∀ {A B}, Factor.Similar A B → cost A = cost B
  repair : ∀ (A B : Factor) {Q : Type} [Fintype Q] [DecidableEq Q] [Nonempty Q] (f : A.V → Q),
    (Fintype.card Q:ℝ) * cost (A.box B) ≤ mass + ((Fintype.card Q:ℝ) - A.weight f) * cost B

end ADCP.Mixed
