import General.Policy.Rules
import General.Geometry.StarsCount

/-!
# Cross-row pairs

We choose an orientation just to count the distinct double centers.
The deletion of the pairs incident to one direction removes all directions
outside its row, one pair for each. No formula for the total count is needed.
-/

noncomputable section
namespace ADCP.General.Frame
open Finset
open scoped Classical BigOperators

section Pairs
variable (F K : Type) [Field F] [Fintype F] [DecidableEq F] [Fintype K] [DecidableEq K]

def pairs : Finset (Dir F K × Dir F K) :=
  univ.filter fun p => p.1.1 ≠ p.2.1 ∧
    Fintype.equivFin (Dir F K) p.1 < Fintype.equivFin (Dir F K) p.2

variable {F K}

def away (a : Dir F K) :=
  (pairs F K).filter fun p => a ≠ p.1 ∧ a ≠ p.2

def sorted (a b : Dir F K) : Dir F K × Dir F K :=
  if Fintype.equivFin (Dir F K) a < Fintype.equivFin (Dir F K) b then (a,b) else (b,a)

theorem mem_pairs {p : Dir F K × Dir F K} : p ∈ pairs F K ↔ p.1.1 ≠ p.2.1 ∧
    Fintype.equivFin (Dir F K) p.1 < Fintype.equivFin (Dir F K) p.2 := by
  simp [pairs]

theorem mem_away {a : Dir F K} {p : Dir F K × Dir F K} :
    p ∈ away a ↔ p ∈ pairs F K ∧ a ≠ p.1 ∧ a ≠ p.2 :=
  mem_filter

theorem sorted_mem {a b : Dir F K} (h : a.1 ≠ b.1) : sorted a b ∈ pairs F K := by
  rw [mem_pairs]
  unfold sorted
  split_ifs with hlt
  · exact ⟨h,hlt⟩
  · exact ⟨h.symm, lt_of_le_of_ne (le_of_not_gt hlt)
      (fun he => h (congrArg Prod.fst ((Fintype.equivFin _).injective he.symm)))⟩

omit [DecidableEq K] in
theorem sorted_inj (a : Dir F K) : Function.Injective (sorted a) := by
  intro b c h
  unfold sorted at h
  split_ifs at h <;> simp only [Prod.mk.injEq] at h <;> grind

theorem sameRow_card (a : Dir F K) :
    (univ.filter fun b : Dir F K => a.1 = b.1).card = Fintype.card Fˣ := by
  have he : (univ.filter fun b : Dir F K => a.1 = b.1) =
      univ.image (fun d : Fˣ => (a.1,d)) := by
    ext ⟨i,d⟩
    simp
  rw [he, card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h), card_univ]

theorem incidence (a : Dir F K) :
    pairs F K \ away a =
    (univ.filter fun b : Dir F K => a.1 ≠ b.1).image (sorted a) := by
  ext ⟨b,c⟩
  simp only [mem_sdiff, mem_away, mem_image, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨h,h'⟩
    obtain ⟨hbc,hl⟩ := mem_pairs.mp h
    by_cases hb : a = b
    · subst b
      exact ⟨c,hbc,ite_eq_left hl⟩
    · have ha : a = c := by
        by_contra hne
        exact h' ⟨h,hb,hne⟩
      subst c
      exact ⟨b,hbc.symm,ite_eq_right (not_lt.mpr hl.le)⟩
  · rintro ⟨d,hd,he⟩
    have hp := sorted_mem hd
    rw [he] at hp
    refine ⟨hp, fun h => ?_⟩
    have hne : a ≠ b ∧ a ≠ c := h.2
    unfold sorted at he
    split at he <;> simp only [Prod.mk.injEq] at he <;> tauto

theorem away_card (a : Dir F K) :
    (away a).card + (univ.erase a).card =
      (pairs F K).card + (Fintype.card Fˣ - 1) := by
  have he := congrArg Finset.card (incidence a)
  have hsub : away a ⊆ pairs F K := filter_subset _ _
  rw [card_sdiff_of_subset hsub, card_image_of_injective _ (sorted_inj a)] at he
  have hle : (away a).card ≤ (pairs F K).card := card_le_card hsub
  have hf := card_filter_add_card_filter_not (s := univ) (fun b : Dir F K => a.1 = b.1)
  rw [sameRow_card, card_univ] at hf
  change (pairs F K).card - (away a).card = (univ.filter fun b : Dir F K => ¬a.1 = b.1).card at he
  rw [card_erase_of_mem (mem_univ a), card_univ]
  have hT := Fintype.card_pos (α := Fˣ)
  omega

end Pairs
end ADCP.General.Frame
