import ADCP.Foundation.Graph
import ADCP.Foundation.Blocks

/-!
# Cartesian powers of a fixed finite simple graph

The word model is used in the counting arguments. A change of one
coordinate is an arbitrary edge of the underlying graph.
-/

noncomputable section
namespace ADCP.Power
open Filter Finset
open scoped BigOperators Classical

abbrev Vec (V : Type) (n : ℕ) := Fin n → V

variable {V : Type} {n b q : ℕ}

def Adj (G : SimpleGraph V) (x y : Vec V n) : Prop :=
  ∃ i : Fin n, G.Adj (x i) (y i) ∧ ∀ j, j ≠ i → x j = y j

def graph (G : SimpleGraph V) (n : ℕ) : SimpleGraph (Vec V n) where
  Adj := Adj G
  symm.symm x y := by
    rintro ⟨i, hi, heq⟩
    exact ⟨i, hi.symm, fun j hj => (heq j hj).symm⟩
  loopless.irrefl x := by
    rintro ⟨i, hi, _⟩
    exact hi.ne rfl

def Touch (G : SimpleGraph V) (x y : Vec V n) : Prop := x = y ∨ Adj G x y

def Dominates (G : SimpleGraph V) (S : Finset (Vec V n)) : Prop :=
  ∀ x, ∃ y ∈ S, Touch G x y

def Flips (G : SimpleGraph V) (p : V → ZMod 2) : Prop :=
  ∀ x y, G.Adj x y → p y = p x + 1

def NoIsolates (G : SimpleGraph V) : Prop := ∀ x, ∃ y, G.Adj x y

variable [Fintype V]

@[simp] theorem card_vec (V : Type) [Fintype V] (n : ℕ) :
    Fintype.card (Vec V n) = Fintype.card V ^ n := by simp [Vec]

def gamma (G : SimpleGraph V) (n : ℕ) : ℕ := dominationNumber (graph G n)

theorem gamma_spec (G : SimpleGraph V) (n : ℕ) :
    ∃ S : Finset (Vec V n), Dominates G S ∧ S.card = gamma G n := by
  obtain ⟨S, hS, hs⟩ := dominationNumber_spec (graph G n)
  exact ⟨S, isDominatingSet_iff.mp hS, hs⟩

theorem gamma_le {G : SimpleGraph V} {S : Finset (Vec V n)} (hS : Dominates G S) :
    gamma G n ≤ S.card :=
  dominationNumber_le (G := graph G n) (isDominatingSet_iff.mpr hS)

def density (G : SimpleGraph V) (n : ℕ) : ℝ :=
  (1 + n * averageDegree G) * gamma G n / (Fintype.card V : ℝ)^n

def available (G : SimpleGraph V) (F : Vec V b → Fin q) (x : Vec V b) : Finset (Fin q) :=
  (univ.filter (Adj G x)).image F

def meanU (G : SimpleGraph V) (F : Vec V b → Fin q) : ℝ :=
  𝔼 x : Vec V b, ((available G F x).card : ℝ)

def Sees (G : SimpleGraph V) (F : Vec V b → Fin q) (x : Vec V b) (c : Fin q) : Prop :=
  ∃ y, Adj G x y ∧ F y = c

def missing (G : SimpleGraph V) (F : Vec V b → Fin q) : ℕ :=
  (univ.filter (fun p : Vec V b × Fin q => ¬ Sees G F p.1 p.2)).card

def GoodPrefix (G : SimpleGraph V) (b : ℕ) (ε : ℝ) : Prop :=
  ∃ q : ℕ, 0 < q ∧ ∃ F : Vec V b → Fin q,
    (averageDegree G - ε) * b ≤ (q : ℝ) ∧
    (missing G F : ℝ) ≤ ε * b * (Fintype.card V : ℝ)^b

def PrefixSupply (G : SimpleGraph V) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ B : ℕ, 0 < B →
    ∀ᶠ j : ℕ in atTop, GoodPrefix G (B * 2 ^ j) ε

end ADCP.Power
