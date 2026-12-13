import General.Actions.Interface

/-!
# Uniform block compression on non-identical finite laws (Section 4.5, Lemma 14)

The row count `m` and compression ratio `J' / J ≤ 1 - α` are fixed before
the second-label alphabet size `L`, the block laws, and the block scale `b`.
-/

noncomputable section
namespace ACPD.General
open Finset
open scoped Classical BigOperators

open Filter

def envMean {F J X A : Type} [Field F] [Fintype J] [DecidableEq J] [Fintype X] [Fintype A]
    {L L' : ℕ} (m : Moves F J X L) (π : Policy F J X L L') (P : J → A → Finset (Token F L)) : ℝ :=
  𝔼 s : J → A, 𝔼 x : X, ((outcomes m π x (fun j => P j (s j))).card : ℝ)

/-- A single finite block-compression experiment with common marginal `τ`,
allowing different within-block correlations and any second-label size `L`. -/
def Ready (F J : Type) [Field F] [Fintype F] [DecidableEq F] [Fintype J] [DecidableEq J]
    (J' : ℕ) (τ c : ℝ) : Prop :=
  ∀ {L : ℕ} [NeZero L] {A : Type} [Fintype A] [Nonempty A]
    (P : J → A → Finset (Token F L)),
    (∀ j e, (𝔼 s, if e ∈ P j s then (1:ℝ) else 0) = τ) →
      ∃ (X : Type) (_ : Fintype X) (_ : Nonempty X) (a : Moves F J X L)
        (π : Policy F J X L (J'*L)),
      τ * (Fintype.card J * (Fintype.card Fˣ * (L:ℝ))) - envMean a π P +
        (Fintype.card Fˣ * (L:ℝ)) * queryCost π ≤
        c * (Fintype.card J * (Fintype.card Fˣ * (L:ℝ)))

def BatchSupply (F : Type) [Field F] [Fintype F] [DecidableEq F] : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 3 ≤ m → (∃ l : ℕ, m = Fintype.card F ^ l) →
    ∀ τ : ℝ, 0 < τ → τ < 1 → ∀ᶠ k : ℕ in atTop,
    ∃ (J : Type) (_ : Fintype J) (_ : DecidableEq J) (J' : ℕ),
      Fintype.card J = Fintype.card F ^ k ∧ 0 < J' ∧
      (J' : ℝ) ≤ 1 / (1 + (1-τ) / ((m:ℝ)-1)) * Fintype.card J ∧
      Ready F J J' τ (C / ((m:ℝ)-1)^2)

end ACPD.General
