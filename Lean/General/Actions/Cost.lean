import General.Actions.Interface

/-! # Block action capacity `T L = |Fˣ| L` and mean query transfer cost `T L C₁` (Section 4.5, Lemma 13) -/

noncomputable section
namespace ACPD.General.Labels
open Finset
open scoped Classical BigOperators

/-- Number of actions `T L = |Fˣ| L` owned by a single block (Section 4.2, eq. (4.8) (`eq:owner`)). -/
def capacity (F : Type) [Field F] [Fintype F] [DecidableEq F] (L : ℕ) : ℝ :=
  Fintype.card Fˣ * (L : ℝ)

lemma capacity_pos (F : Type) [Field F] [Fintype F] [DecidableEq F] (hL : 0 < L) :
    0 < capacity F L := by
  unfold capacity
  positivity

variable {F J X : Type} {L L' : ℕ} [Field F] [DecidableEq F] [Fintype F]
  [Fintype J] [DecidableEq J] (m : Moves F J X L) (π : Policy F J X L L')

def exceptions (x : X) : ℕ :=
  ∑ ν : J, ∑ c : Token F L, if ν ∈ π.query (m.act ν c x) then 1 else 0

variable [Fintype X]

theorem exceptions_mean :
    (𝔼 x : X, (exceptions m π x : ℝ)) = capacity F L * queryCost π := by
  have h (ν : J) (c : Token F L) :
      (𝔼 x, if ν ∈ π.query (m.act ν c x) then (1:ℝ) else 0) =
      (𝔼 y, if ν ∈ π.query y then (1:ℝ) else 0) :=
    Fintype.expect_equiv (m.act ν c) _ _ (fun _ => rfl)
  simp only [exceptions, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  rw [expect_sum_comm]
  simp_rw [expect_sum_comm, h, sum_const, card_univ, Fintype.card_prod, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_mul]
  rw [← mul_sum, ← expect_sum_comm]
  unfold queryCost capacity
  congr 1
  apply expect_congr rfl
  intro x _
  simp

end ACPD.General.Labels
