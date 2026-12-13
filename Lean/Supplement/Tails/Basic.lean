import Mixed.Product.Moments

/-!
# Tails of letter degrees in a Cartesian product

The degree tail counts incident edges at high-degree letters. The second
tail concerns letters one move away from a uniform word. Their maximum
degree is zero when the word has no available move.
-/

noncomputable section
namespace ADCP.Mixed.Factor
open Finset
open scoped Classical BigOperators

/-- Contribution of a single factor to the first-moment tail. -/
def letterTail (A : Factor) (D : ℝ) : ℝ :=
  𝔼 x, if D < A.deg x then A.deg x else 0

/-- Sum of the factor tails at a common threshold. -/
def degreeTail (L : List Factor) (D : ℝ) : ℝ :=
  (L.map fun A => A.letterTail D).sum

/-- Neighbors at which the degree exceeds the threshold. -/
def highNeighbors (A : Factor) (D : ℝ) (x : A.V) : Finset A.V :=
  (A.neighbors x).filter fun y => D < A.deg y

/-- Largest degree at the other end of a move in a single factor. -/
def neighborMax (A : Factor) (x : A.V) : ℝ :=
  (insert 0 ((A.neighbors x).image A.deg)).max' (insert_nonempty _ _)

/-- Maximum degree of a neighboring letter over all coordinates. -/
def wordJump : (L : List Factor) → (chain L).V → ℝ
  | [], _ => 0
  | A :: L, (x,z) => max (A.neighborMax x) (wordJump L z)

/-- Probability that some neighboring letter has degree greater than D. -/
def jumpTail (L : List Factor) (D : ℝ) : ℝ :=
  𝔼 x, if D < wordJump L x then (1 : ℝ) else 0

theorem degreeTail_nonneg (L : List Factor) (D : ℝ) : 0 ≤ degreeTail L D := by
  apply List.sum_nonneg
  intro x hx
  obtain ⟨A,_,rfl⟩ := List.mem_map.mp hx
  exact expect_nonneg fun y _ => ite_nonneg (A.deg_nonneg y) le_rfl

theorem degreeTail_le_mean (L : List Factor) (D : ℝ) : degreeTail L D ≤ (chain L).mean := by
  rw [mean_chain]
  refine List.sum_le_sum fun A _ => expect_le_expect fun x _ => ?_
  split
  · exact le_rfl
  exact A.deg_nonneg x

theorem degreeTail_antitone (L : List Factor) : Antitone (degreeTail L) := by
  intro D D' h
  refine List.sum_le_sum fun A _ => expect_le_expect fun x _ => ?_
  by_cases hx : D' < A.deg x
  · rw [ite_eq_left hx,ite_eq_left (h.trans_lt hx)]
  rw [ite_eq_right hx]
  exact ite_nonneg (A.deg_nonneg x) le_rfl

theorem jumpTail_nonneg (L : List Factor) (D : ℝ) : 0 ≤ jumpTail L D :=
  expect_nonneg fun _ _ => ite_nonneg zero_le_one le_rfl

theorem neighborMax_le_iff {A : Factor} {x : A.V} {D : ℝ} (hD : 0 ≤ D) :
    A.neighborMax x ≤ D ↔ ∀ y ∈ A.neighbors x, A.deg y ≤ D := by
  rw [neighborMax,max'_le_iff]
  simp [hD]

/-- Reversing directed edges into high-degree letters counts the degree tail. -/
theorem expect_highNeighbors (A : Factor) (D : ℝ) :
    (𝔼 x, ((A.highNeighbors D x).card : ℝ)) = A.letterTail D := by
  have h (y : A.V) :
      (∑ x, if A.G.Adj x y then (if D < A.deg y then (1 : ℝ) else 0) else 0) =
        if D < A.deg y then A.deg y else 0 := by
    rw [← sum_filter]
    have hy : (univ.filter fun x => A.G.Adj x y) = A.neighbors y := by
      ext x
      simp [neighbors,SimpleGraph.adj_comm]
    rw [hy,sum_const,nsmul_eq_mul]
    split <;> simp [deg]
  rw [letterTail,Fintype.expect_eq_sum_div_card,Fintype.expect_eq_sum_div_card]
  simp only [highNeighbors,← sum_boole,neighbors,sum_filter]
  rw [sum_comm]
  simp_rw [h]

end ADCP.Mixed.Factor
