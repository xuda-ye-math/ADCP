import General.Probability.RealizeBase

/-!
# Row spaces and extension fields

The row space can be fixed before choosing the extension degree. Every
larger extension has room for the row space and one extra coefficient
outside its image, as required by the distinct-slope construction.
-/

noncomputable section
namespace ADCP.General
open scoped Classical

theorem exists_rows (F : Type) [Field F] [Fintype F] (l : ℕ) :
    ∃ (K : Type) (_ : AddCommGroup K) (_ : Module F K) (_ : Fintype K) (_ : DecidableEq K),
      Fintype.card K = Fintype.card F ^ l :=
  ⟨Fin l → F, inferInstance, inferInstance, inferInstance, inferInstance, by simp⟩

/-- The cardinality gap implies a dimension gap and provides an element off the image. -/
theorem frame_of_card_lt (F : Type) [Field F] [Fintype F]
    {K : Type} [AddCommGroup K] [Module F K] [Fintype K]
    {𝕂 : Type} [Field 𝕂] [Algebra F 𝕂] [Fintype 𝕂]
    (h : Fintype.card K < Fintype.card 𝕂) : Nonempty (Frame F K 𝕂) := by
  let _ : Module.Finite F K := .of_finite
  let _ : Module.Finite F 𝕂 := .of_finite
  have hd : Module.finrank F K < Module.finrank F 𝕂 := by
    rw [Module.card_eq_pow_finrank (K := F) (V := K),
      Module.card_eq_pow_finrank (K := F) (V := 𝕂)] at h
    exact lt_of_not_ge fun he => h.not_ge (Nat.pow_le_pow_right Fintype.card_pos he)
  obtain ⟨f, hf⟩ := finrank_le_iff_exists_linearMap.mp hd.le
  have hn : ¬ Function.Surjective f := fun he => h.not_ge (Fintype.card_le_of_surjective f he)
  obtain ⟨ζ, hζ⟩ := not_forall.mp hn
  exact ⟨⟨f, hf, ζ, hζ⟩⟩

/-- Extend the phase field to any degree strictly exceeding the row dimension. -/
theorem exists_frame (F : Type) [Field F] [Fintype F]
    {K : Type} [AddCommGroup K] [Module F K] [Fintype K]
    {l n : ℕ} (hK : Fintype.card K = Fintype.card F ^ l) (hn : l < n) :
    ∃ (𝕂 : Type) (_ : Field 𝕂) (_ : Algebra F 𝕂) (_ : Fintype 𝕂) (_ : DecidableEq 𝕂),
      Fintype.card 𝕂 = Fintype.card F ^ n ∧ Nonempty (Frame F K 𝕂) := by
  let p := ringChar F
  let _ : Fact p.Prime := ⟨CharP.char_is_prime F p⟩
  let _ : NeZero n := ⟨by omega⟩
  let 𝕂 := FiniteField.Extension F p n
  let _ : Fintype 𝕂 := Fintype.ofFinite 𝕂
  have hR : Fintype.card 𝕂 = Fintype.card F ^ n := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
    exact FiniteField.natCard_extension F p n
  refine ⟨𝕂, inferInstance, inferInstance, inferInstance, inferInstance, hR, frame_of_card_lt F ?_⟩
  rw [hK, hR]
  exact Nat.pow_lt_pow_right Fintype.one_lt_card hn

end ADCP.General
