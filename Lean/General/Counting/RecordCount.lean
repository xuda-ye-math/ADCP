import General.Counting.RecordRecover

/-!
# Counting repeated reports

At each nonempty fiber, reserve one action as a representative. Every
remaining action gives an ordered pair of marked directions. The first
direction decodes that action, so these pairs are all different.
-/

noncomputable section
namespace ACPD.General.Frame
open Finset Tests
open scoped Classical BigOperators

theorem sum_ind_card {I : Type} (S : Finset I) (p : I → Prop) [DecidablePred p] :
    (∑ i ∈ S, ind (p i)) = ((S.filter p).card : ℝ) := by
  refine Eq.trans (sum_congr rfl fun i _ => ?_) (sum_boole p S)
  by_cases h : p i <;> simp [ind, h]

theorem sum_ind_mem {I : Type} [Fintype I] [DecidableEq I] (S : Finset I) :
    (∑ i, ind (i ∈ S)) = (S.card : ℝ) := by
  rw [sum_ind_card, filter_mem_eq_inter, univ_inter]

variable {F K 𝕂 : Type} {L t₀ t₁ : ℕ} [Field F] [AddCommGroup K] [Module F K]
    [Field 𝕂] [Algebra F 𝕂] [Fintype K] [DecidableEq K] [NeZero L]
    [Fintype F] [DecidableEq F] [Fintype 𝕂] [DecidableEq 𝕂]
variable (g : Frame F K 𝕂) (u : Flags K 𝕂) (W₀ W : Finset 𝕂)
    (w₀ : History K 𝕂 L t₀) (w₁ : History K 𝕂 L t₁) (U : Mask (K × 𝕂) F L)

theorem decoded_card {X : State K 𝕂 L} {o : Report F K 𝕂 L} {S : Finset (Action F K 𝕂 L)}
    (h : ∀ e ∈ S, ∃ tag, g.decoded u W₀ W w₀ w₁ U X o tag e) :
    (S.card : ℝ) ≤ ind S.Nonempty + g.duplicates u X o := by
  let pair := fun p : Dir F K × Dir F K =>
    p.1 ≠ p.2 ∧ g.needed u X o p.1 ∧ g.needed u X o p.2
  have hd := sum_ind_card univ pair
  rw [Fintype.sum_prod_type] at hd
  change g.duplicates u X o = ((univ.filter pair).card : ℝ) at hd
  rw [hd]
  by_cases hn : S.Nonempty
  · obtain ⟨e₀, he₀⟩ := hn
    obtain ⟨i, hi⟩ := h e₀ he₀
    have assign : ∀ e ∈ S.erase e₀, ∃ p ∈ univ.filter pair,
        g.decoded u W₀ W w₀ w₁ U X o (some p.1) e := by
      intro e he
      obtain ⟨hne, he'⟩ := mem_erase.mp he
      obtain ⟨j, hj⟩ := h e he'
      obtain ⟨a, b, hab, ha, hb, hd'⟩ := g.decoded_pair u W₀ W w₀ w₁ U hne hj hi
      exact ⟨(a, b), mem_filter.mpr ⟨mem_univ _, hab, ha, hb⟩, hd'⟩
    choose! f hf hdec using assign
    have hs : (S.erase e₀).card ≤ (univ.filter pair).card := by
      refine card_le_card_of_injOn f (fun e he => hf e he) ?_
      intro e he e' he' heq
      have de := hdec e he
      rw [heq] at de
      exact g.decoded_unique u W₀ W w₀ w₁ U de (hdec e' he')
    have hs' : ind S.Nonempty = 1 := by simp [ind, show S.Nonempty from ⟨e₀, he₀⟩]
    rw [hs', add_comm, ← card_erase_add_one he₀, Nat.cast_add, Nat.cast_one]
    exact add_le_add (Nat.cast_le.mpr hs) le_rfl
  · rw [not_nonempty_iff_eq_empty.mp hn, card_empty, Nat.cast_zero]
    exact add_nonneg (ind_nonneg _) (Nat.cast_nonneg _)

theorem decoded_sum {X : State K 𝕂 L} {S : Finset (Action F K 𝕂 L)}
    {f : Action F K 𝕂 L → Report F K 𝕂 L}
    (h : ∀ e ∈ S, ∃ tag, g.decoded u W₀ W w₀ w₁ U X (f e) tag e) :
    (S.card : ℝ) ≤ ((S.image f).card : ℝ) + ∑ o, g.duplicates u X o := by
  have hc : (∑ o, ((S.filter fun e => f e = o).card : ℝ)) = S.card := by
    rw [← Nat.cast_sum, sum_card_fiberwise_eq_card_filter]
    simp
  rw [← hc, ← sum_ind_mem (S.image f), ← sum_add_distrib]
  refine sum_le_sum fun o _ => ?_
  have he : (S.filter fun e => f e = o).Nonempty ↔ o ∈ S.image f := by
    simp [Finset.Nonempty]
  rw [← ind_iff he]
  refine g.decoded_card u W₀ W w₀ w₁ U ?_
  intro e he
  obtain ⟨heS, rfl⟩ := mem_filter.mp he
  exact h e heS

end ACPD.General.Frame
