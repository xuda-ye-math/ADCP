import Mixed.Labels.Lift
import Mixed.Product.Reindex

/-!
# Transport to prescribed block and alphabet sizes

Injecting the second labels preserves all distinct visible tokens.
A finite policy can therefore be used on an enumerated family with a
larger prescribed output alphabet.
-/

noncomputable section
namespace ACPD.Mixed
open Finset General
open scoped Classical BigOperators

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

namespace HasLabel

variable {H : Factor} {L L' : ℕ} {u : ℝ}

/-- Unused second labels are allowed. -/
theorem enlarge (hd : HasLabel H F L u) (hL : L ≤ L') : HasLabel H F L' u := by
  obtain ⟨ψ,hψ⟩ := hd
  let e := Fin.castLEEmb hL
  let ψ' : Label H F L' := ⟨ψ.phase, fun x => e (ψ.label x)⟩
  let f : Token F L → Token F L' := fun a => (a.1, e a.2)
  have hf : Function.Injective f := by
    intro a b hab
    exact Prod.ext (Prod.mk.inj hab).1 (e.injective (Prod.mk.inj hab).2)
  refine ⟨ψ',hψ.trans (expect_le_expect fun x _ => Nat.cast_le.mpr ?_)⟩
  refine card_le_card_of_injOn f ?_ hf.injOn
  intro a ha
  obtain ⟨y,hy,hp,hl⟩ := ψ.mem_seen.mp ha
  exact ψ'.mem_seen.mpr ⟨y,hy,hp,congrArg e hl⟩

/-- Nonpositive weight requirements need only a nonempty alphabet. -/
theorem of_nonpos (hL : 0 < L) (hu : u ≤ 0) : HasLabel H F L u := by
  let ψ : Label H F L := ⟨fun _ => 0, fun _ => ⟨0,hL⟩⟩
  exact ⟨ψ,hu.trans (expect_nonneg fun _ _ => Nat.cast_nonneg _)⟩

end HasLabel

namespace Reduction

/-- Apply a policy for a rounded rate and transport from its indexing
type to the given enumeration of input factors. -/
theorem lift_enumerated {I : Type} [Fintype I] [DecidableEq I]
    {J J' J₀ L : ℕ} {τ t c δ : ℝ} (hL : 0 < L)
    (hI : Fintype.card I = J) (hJ₀ : J₀ ≤ J')
    (hs : Ready F I J₀ t c) (ht : RationalRate t) (hle : t ≤ τ)
    (hc : τ - δ ≤ t - c) (B : Fin J → Factor)
    (hB : ∀ j, HasLabel (B j) F L (τ * (Fintype.card Fˣ * (L:ℝ)))) :
    HasLabel (Factor.bundle B) F (J'*L)
      ((τ - δ) * (J * (Fintype.card Fˣ * (L:ℝ)))) := by
  let _ : NeZero L := ⟨hL.ne'⟩
  let e := Fintype.equivFinOfCardEq hI
  have hw := lift_ready hs ht (fun i => B (e i)) (fun i =>
    (hB (e i)).mono (mul_le_mul_of_nonneg_right hle (by positivity)))
  rw [hI] at hw
  have hu := HasLabel.of_similar (Factor.bundle_reindex e B).symm hw
  exact (hu.enlarge (Nat.mul_le_mul_right L hJ₀)).mono
    (mul_le_mul_of_nonneg_right hc (by positivity))

end Reduction
end ACPD.Mixed
