import Mixed.Product.Moments

/-!
# Surplus of open neighborhoods

A set of centers pays a fixed price per letter. Its surplus is the mass
of its open neighborhood less that price times its own mass.
-/

noncomputable section
namespace ADCP.Mixed.Factor
open Finset
open scoped Classical BigOperators

variable {A : Factor} {S : Finset A.V} {x : A.V}

def openSet (A : Factor) (S : Finset A.V) : Finset A.V :=
  S.biUnion A.neighbors

theorem mem_openSet : x ∈ A.openSet S ↔ ∃ y ∈ S, A.G.Adj x y := by
  simp [openSet, neighbors, SimpleGraph.adj_comm]

@[simp] theorem openSet_empty (A : Factor) : A.openSet ∅ = ∅ := biUnion_empty

/-- Maximum normalized surplus over all sets of letters, including the empty set. -/
def surplus (A : Factor) (r : ℝ) : ℝ :=
  univ.sup' univ_nonempty fun S : Finset A.V =>
    ((A.openSet S).card - r * S.card) / (Fintype.card A.V : ℝ)

def totalSurplus (L : List Factor) (r : ℝ) : ℝ :=
  (L.map fun A => A.surplus r).sum

theorem surplus_spec (A : Factor) (r : ℝ) :
    ∃ S : Finset A.V, ((A.openSet S).card - r * S.card) / (Fintype.card A.V : ℝ) =
      A.surplus r := by
  obtain ⟨S, _, h⟩ := exists_mem_eq_sup' univ_nonempty (fun S : Finset A.V =>
    ((A.openSet S).card - r * S.card) / (Fintype.card A.V : ℝ))
  exact ⟨S, h.symm⟩

theorem le_surplus (A : Factor) (r : ℝ) (S : Finset A.V) :
    ((A.openSet S).card - r * S.card) / (Fintype.card A.V : ℝ) ≤ A.surplus r :=
  le_sup' (fun T : Finset A.V =>
    ((A.openSet T).card - r * T.card) / (Fintype.card A.V : ℝ)) (mem_univ S)

theorem surplus_nonneg (A : Factor) (r : ℝ) : 0 ≤ A.surplus r := by
  simpa using A.le_surplus r ∅

theorem surplus_le {r a : ℝ} (h : ∀ S : Finset A.V,
    ((A.openSet S).card - r * S.card) / (Fintype.card A.V : ℝ) ≤ a) :
    A.surplus r ≤ a :=
  sup'_le _ _ fun S _ => h S

theorem card_openSet_le_surplus (A : Factor) (r : ℝ) (S : Finset A.V) :
    ((A.openSet S).card : ℝ) ≤ r * S.card + A.surplus r * Fintype.card A.V := by
  have h := (div_le_iff₀ (by positivity)).mp (A.le_surplus r S)
  linarith only [h]

theorem totalSurplus_nonneg (L : List Factor) (r : ℝ) : 0 ≤ totalSurplus L r := by
  refine List.sum_nonneg ?_
  intro a ha
  obtain ⟨A, _, rfl⟩ := List.mem_map.mp ha
  exact A.surplus_nonneg r

theorem totalSurplus_cons (A : Factor) (L : List Factor) (r : ℝ) :
    totalSurplus (A :: L) r = A.surplus r + totalSurplus L r := rfl

end ADCP.Mixed.Factor
