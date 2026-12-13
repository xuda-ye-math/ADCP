import Mathlib

/-!
# Interface for finite-field label compression (Section 5)

The mixed-product interface in `Batch` allows different within-block laws.
An action token `(δ, s) : Token F L` records a nonzero first-label increment
`δ : Fˣ` and a short-label shift `s : Fin L` (corresponding to `U = ℤ / Lℤ`).
A policy `π` depends only on a small query set `Q(Y)` of table blocks.
-/

noncomputable section
namespace ADCP.General
open Finset Filter
open scoped Classical BigOperators

/-- Nonzero first-label increment `δ ∈ Fˣ` paired with a second-label shift in `U = Fin L`. -/
abbrev Token (F : Type) [Field F] (L : ℕ) := Fˣ × Fin L

/-- Table of permitted actions per block (in `General/Policy/Rules.lean`, the
second matching tests nonmembership `∉ U`, specializing the paper's general
permitted/excluded table notation to a single permitted mask `U`). -/
abbrev Mask (J F : Type) [Field F] (L : ℕ) := J → Finset (Token F L)

structure Moves (F J X : Type) [Field F] [DecidableEq J] (L : ℕ) where
  act : J → Token F L → Equiv.Perm X
  shift : (J → F) → (J → Fin L) → Equiv.Perm X
  spec : ∀ (P : J → F) (χ : J → Fin L) (ν : J) (δ : Fˣ) (u : Fin L) (ω : X),
    shift (Function.update P ν (P ν + (δ : F))) (Function.update χ ν u) ω =
      act ν (δ, u - χ ν) (shift P χ ω)

structure Policy (F J X : Type) [Field F] (L L' : ℕ) where
  color : X → Mask J F L → Fin L'
  query : X → Finset J
  localize : ∀ (Y : X) (U U' : Mask J F L), (∀ ν ∈ query Y, U ν = U' ν) →
    color Y U = color Y U'

variable {F J X A : Type} [Field F] {L L' : ℕ}

/-- Mean size of the queried block set `𝔼[|Q(Y)|]` (bounded by `C₁` in Section 5.3, Lemma 10). -/
def queryCost [Fintype X] (π : Policy F J X L L') : ℝ :=
  𝔼 Y : X, ((π.query Y).card : ℝ)

/-- Frozen-table output set `Û(X)` under the permitted-action mask `U`
(Section 5.4, eq. (5.23) (`eq:frozen`)). -/
def outcomes [Fintype J] [DecidableEq J] (m : Moves F J X L) (π : Policy F J X L L')
    (X : X) (U : Mask J F L) : Finset (Token F L') :=
  univ.biUnion fun ν => (U ν).image fun c => (c.1, π.color (m.act ν c X) U)

def expected [Fintype J] [DecidableEq J] [Fintype X] [Fintype A]
    (m : Moves F J X L) (π : Policy F J X L L') (P : A → Finset (Token F L)) : ℝ :=
  𝔼 s : J → A, 𝔼 X : X, ((outcomes m π X (fun ν => P (s ν))).card : ℝ)

variable [Fintype F] [DecidableEq F]

/-- The parameter `m` is the number of rows. The block count is `|J| = |F|^k`,
and each block owns `T L = |Fˣ| L` actions (Section 5.2, eq. (5.8) (`eq:owner`)). -/
def FiniteResult [Fintype A] (P : A → Finset (Token F L))
    (τ C : ℝ) (m k : ℕ) : Prop :=
  ∃ (J X : Type) (_ : Fintype J) (_ : DecidableEq J) (_ : Fintype X) (_ : Nonempty X),
    Fintype.card J = Fintype.card F ^ k ∧
    ∃ (a : Moves F J X L) (L' : ℕ) (_ : 0 < L') (π : Policy F J X L L'),
      (L' : ℝ) ≤ 1 / (1 + (1 - τ) / ((m:ℝ)-1)) * (Fintype.card J * (L:ℝ)) ∧
      τ * (Fintype.card J * (Fintype.card Fˣ * (L:ℝ))) - expected a π P +
        (Fintype.card Fˣ * (L:ℝ)) * queryCost π ≤
        C / ((m:ℝ)-1)^2 * (Fintype.card J * (Fintype.card Fˣ * (L:ℝ)))

/-- A fixed cost constant suffices for arbitrarily small relative reductions in the
label count (since `1 / (1 + (1 - τ) / (m - 1)) → 1` as `m → ∞`). -/
def Supply (F : Type) [Field F] [Fintype F] [DecidableEq F] : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 3 ≤ m → (∃ l : ℕ, m = Fintype.card F ^ l) →
    ∀ L : ℕ, 0 < L → ∀ (A : Type) [Fintype A] [Nonempty A] (P : A → Finset (Token F L)),
    ∀ τ : ℝ, 0 < τ → τ < 1 →
    (∀ c : Token F L, (𝔼 a : A, if c ∈ P a then (1:ℝ) else 0) = τ) →
    ∀ᶠ k : ℕ in atTop, FiniteResult P τ C m k

end ADCP.General
