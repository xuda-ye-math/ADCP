import General.Policy.QueriesPolicy
import General.Counting.Record

/-!
# Record counts for the local policy

At a fixed source and table, the encoded policy preserves every distinction
on the palette. Thus losses at the destination and duplicate records are
the only charges in the fixed-table count.
-/

noncomputable section
namespace ACPD.General.Frame
open Finset
open scoped Classical BigOperators

variable {F K 𝕂 : Type} {L r t₀ t₁ : ℕ} [Field F] [AddCommGroup K] [Module F K]
    [Field 𝕂] [Algebra F 𝕂] [Fintype F] [Fintype K] [Fintype 𝕂]
    [DecidableEq F] [DecidableEq K] [DecidableEq 𝕂] [NeZero L] [CharP F 2]

theorem policy_record_bound (g : Frame F K 𝕂) (u : Flags K 𝕂) (W₀ W : Finset 𝕂)
    (w₀ : History K 𝕂 L t₀) (w₁ : History K 𝕂 L t₁) (U : Mask (K × 𝕂) F L)
    (hW : W₀ ⊆ W) (encode : Paint K 𝕂 L → Fin r) (henc : Set.InjOn encode {z | z.2.1 ∈ W})
    (X : State K 𝕂 L) :
    (∑ j, ((U j).card : ℝ)) ≤
      ((outcomes (g.moves L) (g.policy u W₀ W w₀ w₁ encode) X U).card : ℝ) +
      (∑ j : K × 𝕂, ∑ c : Token F L, g.loss u W₀ W w₀ w₁ U (j.1, c.1)
        ((g.moves L).act j c X)) +
      ∑ o : Report F K 𝕂 L, g.duplicates u X o :=
  g.record_bound u W₀ W w₀ w₁ U hW encode henc (g.policy u W₀ W w₀ w₁ encode)
    (fun _ => rfl) X

end ACPD.General.Frame
