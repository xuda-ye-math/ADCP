import Mathlib

/-!
# A finite interface for the fixed-table coloring problem

The index type J consists of blocks. The state type X is finite when we take
averages, but the move and rule definitions do not need any cardinality assumptions.
-/
noncomputable section
namespace ADCP
open Finset Filter

abbrev Table (J : Type) (q : ℕ) := J → Finset (Fin q)

/-- A block change toggles one parity and shifts its group label. -/
structure Movement (J X : Type) (q : ℕ) [DecidableEq J] where
  act : J → Fin q → Equiv.Perm X
  shift : (J → ZMod 2) → (J → Fin q) → Equiv.Perm X
  spec : ∀ (p : J → ZMod 2) (l : J → Fin q) (j : J) (v : Fin q) (ξ : X),
    shift (Function.update p j (p j + 1)) (Function.update l j v) ξ =
      act j (v - l j) (shift p l ξ)

/-- The same finite set of blocks determines the output for every table. -/
structure Rule (J X : Type) (q r : ℕ) where
  color : X → Table J q → Fin r
  query : X → Finset J
  localize : ∀ (x : X) (B B' : Table J q), (∀ j ∈ query x, B j = B' j) →
    color x B = color x B'

variable {J X : Type} {q r : ℕ} [Fintype J] [DecidableEq J]

def frozen (m : Movement J X q) (R : Rule J X q r) (x : X) (B : Table J q) : Finset (Fin r) :=
  univ.biUnion fun j => (B j).image fun c => R.color (m.act j c x) B

open scoped Classical in
def losses (m : Movement J X q) (R : Rule J X q r) (x : X) : ℕ :=
  ∑ j : J, ∑ c : Fin q, if j ∈ R.query (m.act j c x) then 1 else 0

end ADCP
