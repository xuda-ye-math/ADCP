import ADCP.Binary.Virtual

/-!
# A sufficient finite coloring statement

The mask for block j is sampled from a finite type A, independently across j.
The cost combines fixed-table shortfall and a penalty for querying many blocks.
-/
noncomputable section
open Finset Filter
open scoped BigOperators
namespace ADCP

variable {J X A : Type} {q r : ℕ}

def queryMean [Fintype X] (R : Rule J X q r) : ℝ :=
  𝔼 x : X, ((R.query x).card : ℝ)

def meanFrozen [Fintype J] [DecidableEq J] [Fintype X] [Fintype A]
    (m : Movement J X q) (R : Rule J X q r) (P : A → Finset (Fin q)) : ℝ :=
  𝔼 s : J → A, 𝔼 x : X, ((frozen m R x (fun j => P (s j))).card : ℝ)

/-- The shortfall is measured before a moving block updates its local table. -/
def FrozenResult [Fintype A] (P : A → Finset (Fin q)) (τ ε : ℝ) (k : ℕ) : Prop :=
  ∃ (J X : Type) (_ : Fintype J) (_ : DecidableEq J) (_ : Fintype X) (_ : Nonempty X),
    Fintype.card J = 2 ^ k ∧
    ∃ (m : Movement J X q) (r : ℕ) (_ : 0 < r) (R : Rule J X q r),
      (r : ℝ) / (Fintype.card J * (q:ℝ)) - 1 / (1 + (1 - τ)) ≤ ε ∧
      τ * (Fintype.card J * (q:ℝ)) - meanFrozen m R P + 2 * q * queryMean R ≤
        ε * (Fintype.card J * (q:ℝ))

def FrozenSupply : Prop :=
  ∀ (q : ℕ), 0 < q → ∀ (A : Type) [Fintype A] [Nonempty A] (P : A → Finset (Fin q)),
    ∀ τ : ℝ, 0 < τ → τ < 1 → (∀ c : Fin q, (𝔼 a : A, if c ∈ P a then (1:ℝ) else 0) = τ) →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop, FrozenResult P τ ε k

theorem losses_mean [Fintype J] [DecidableEq J] [Fintype X]
    (m : Movement J X q) (R : Rule J X q r) :
    (𝔼 x : X, (losses m R x : ℝ)) = q * queryMean R := by
  have h (j : J) (c : Fin q) :
      (𝔼 x, if j ∈ R.query (m.act j c x) then (1:ℝ) else 0) =
      (𝔼 y, if j ∈ R.query y then (1:ℝ) else 0) :=
    Fintype.expect_equiv (m.act j c) _ _ (fun _ => rfl)
  simp only [losses, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  rw [expect_sum_comm]
  simp_rw [expect_sum_comm, h, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← mul_sum, ← expect_sum_comm]
  unfold queryMean
  congr 1
  apply expect_congr rfl
  intro x _
  simp

end ADCP
