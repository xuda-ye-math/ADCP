import ACPD.Foundation.Graph

/-!
# Finite graph factors and products

`bundle` is a product on a dependent family. The vertex type and order of
each factor can vary freely. The list product `chain` uses the binary box
product of simple graphs.
-/

noncomputable section
namespace ACPD.Mixed
open Finset
open scoped Classical BigOperators

structure Factor where
  V : Type
  [fintype : Fintype V]
  [nonempty : Nonempty V]
  G : SimpleGraph V

attribute [instance] Factor.fintype Factor.nonempty

namespace Factor

def ofGraph {V : Type} [Fintype V] [Nonempty V] (G : SimpleGraph V) : Factor := ⟨V,G⟩

def unit : Factor := ofGraph (⊥ : SimpleGraph Unit)

def box (A B : Factor) : Factor := ofGraph (A.G □ B.G)

def chain : List Factor → Factor
  | [] => unit
  | A :: L => A.box (chain L)

def bundle {J : Type} [Fintype J] [DecidableEq J] (B : J → Factor) : Factor :=
  ofGraph (V := ∀ j, (B j).V) {
    Adj x y := ∃ j, (B j).G.Adj (x j) (y j) ∧ ∀ i, i ≠ j → x i = y i
    symm := by
      constructor
      rintro x y ⟨j,h,h'⟩
      exact ⟨j,h.symm,fun i hi => (h' i hi).symm⟩
    loopless := by
      constructor
      rintro x ⟨j,h,_⟩
      exact h.ne rfl
  }

def neighbors (A : Factor) (x : A.V) := univ.filter (A.G.Adj x)

def deg (A : Factor) (x : A.V) : ℝ := (A.neighbors x).card

def mean (A : Factor) : ℝ := 𝔼 x, A.deg x

def second (A : Factor) : ℝ := 𝔼 x, A.deg x ^ 2

def frac (A : Factor) : ℝ := dominationNumber A.G / (Fintype.card A.V : ℝ)

def density (A : Factor) := (1 + A.mean) * A.frac

def Similar (A B : Factor) := Nonempty (A.G ≃g B.G)

def admissible (A : Factor) (b : ℕ) :=
  (b:ℝ) ≤ A.mean ∧ A.mean ≤ 2 * b ∧ A.second ≤ 6 * (b:ℝ)^2

def seen {Q : Type} [DecidableEq Q] (A : Factor) (C : A.V → Q) (x : A.V) :=
  (A.neighbors x).image C

def weight {Q : Type} [DecidableEq Q] (A : Factor) (C : A.V → Q) : ℝ :=
  𝔼 x, ((A.seen C x).card : ℝ)

end Factor
end ACPD.Mixed
