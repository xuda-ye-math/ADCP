import General.Policy.Queries
import General.Counting.RecordBase

/-!
# Locality of the two matching assignments

The first matching and the choice of a marked direction are independent
of the permitted table. The backup pick is the only part of the final
color that can change with that table.
-/

noncomputable section
namespace ADCP.General.Frame
open Finset
open scoped Classical BigOperators

variable {F K 𝕂 : Type} {L r t₀ t₁ : ℕ} [Field F] [AddCommGroup K] [Module F K]
    [Field 𝕂] [Algebra F 𝕂] [Fintype F] [Fintype K] [Fintype 𝕂]
    [DecidableEq F] [DecidableEq K] [DecidableEq 𝕂] [NeZero L]
variable (g : Frame F K 𝕂) (u : Flags K 𝕂) (W₀ W : Finset 𝕂)
    (w₀ : History K 𝕂 L t₀) (w₁ : History K 𝕂 L t₁)
    (encode : Paint K 𝕂 L → Fin r)

theorem paint_congr (Y : State K 𝕂 L) {U U' : Mask (K × 𝕂) F L}
    (h : ∀ j ∈ g.query w₁ Y, U j = U' j) :
    g.paint u W₀ W w₀ w₁ U Y = g.paint u W₀ W w₀ w₁ U' Y := by
  unfold paint nextPick
  rw [g.pick_backup_congr u W w₁ Y h]

/-- The color and query set for fixed marks, reserve bits and offer histories. -/
def policy : Policy F (K × 𝕂) (State K 𝕂 L) L r where
  color Y U := encode (g.paint u W₀ W w₀ w₁ U Y)
  query := g.query w₁
  localize Y _ _ h := congrArg encode (g.paint_congr u W₀ W w₀ w₁ Y h)

theorem policy_color (Y : State K 𝕂 L) (U : Mask (K × 𝕂) F L) :
    (g.policy u W₀ W w₀ w₁ encode).color Y U = encode (g.paint u W₀ W w₀ w₁ U Y) := rfl

theorem policy_query (Y : State K 𝕂 L) :
    (g.policy u W₀ W w₀ w₁ encode).query Y = g.query w₁ Y := rfl

/-- Even with the first matching and all flags fixed, the expected query cost
`𝔼[|Q(Y)|]` is bounded by `C₁ = exp((r + 1) s₁)`, independent of `M = |𝕂|` and `L`
(Section 5.3, Lemma 10). -/
theorem expect_queryCost_le {s₁ : ℕ}
    (ht : t₁ ≤ s₁ * (Fintype.card K * Fintype.card (State K 𝕂 L))) :
    (𝔼 w₁ : History K 𝕂 L t₁, queryCost (g.policy u W₀ W w₀ w₁ encode)) ≤
      Real.exp (((Fintype.card (Dir F K) : ℝ) + 1) * s₁) :=
  g.expect_card_query_le ht

end ADCP.General.Frame
