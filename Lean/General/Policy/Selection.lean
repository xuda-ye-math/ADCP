import General.Policy.Matchings

/-!
# Fixing the seed without fixing the environment

Marks, reserves and offer histories are frozen. The input mask is still
allowed to vary. In particular this step produces one policy, with its
whole table of rules, valid for the original independent input law.
-/

noncomputable section
namespace ACPD.General
open Finset
open scoped Classical BigOperators

variable {I J A B C D E Q : Type}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype A] [Nonempty A] [Fintype B] [Nonempty B] [Fintype C] [Nonempty C]
    [Fintype D] [Nonempty D] [Fintype E] [Nonempty E]

omit [Nonempty C] in
theorem fix_seed (make : (I → A) → (I → B) → D → E → Q)
    (f : Q → (J → C) → ℝ) {L : ℝ}
    (h : (𝔼 s : Sample I J A B C, 𝔼 d, 𝔼 e, f (make s.1 s.2.1 d e) s.2.2) ≤ L) :
    ∃ v : Q, (𝔼 y, f v y) ≤ L := by
  rw [← univ_product_univ, expect_product] at h
  obtain ⟨a,_,ha⟩ := exists_le_of_expect_le univ_nonempty h
  rw [← univ_product_univ, expect_product] at ha
  obtain ⟨b,_,hb⟩ := exists_le_of_expect_le univ_nonempty ha
  rw [expect_comm] at hb
  obtain ⟨d,_,hd⟩ := exists_le_of_expect_le univ_nonempty hb
  rw [expect_comm] at hd
  obtain ⟨e,_,he⟩ := exists_le_of_expect_le univ_nonempty hd
  exact ⟨make a b d e,he⟩

theorem input_card {U : Type} [Fintype U] [DecidableEq U] (P : J → C → Finset U)
    {τ : ℝ} (hP : ∀ j e, (𝔼 v, Tests.ind (e ∈ P j v)) = τ) :
    (𝔼 s : Sample I J A B C, ∑ j, ((P j (s.2.2 j)).card : ℝ)) =
      τ * (Fintype.card J * (Fintype.card U:ℝ)) := by
  have h₁ (j : J) : (𝔼 v, ((P j v).card : ℝ)) = Fintype.card U * τ := by
    have he (v : C) : ((P j v).card : ℝ) = ∑ e : U, Tests.ind (e ∈ P j v) := by
      simp_rw [← Frame.ind_of_ite, sum_boole, filter_mem_eq_inter, univ_inter]
    simp_rw [he, expect_sum_comm, hP, sum_const, card_univ, nsmul_eq_mul]
  have h₂ (j : J) : (𝔼 y : J → C, ((P j (y j)).card : ℝ)) = Fintype.card U * τ :=
    (Blocks.expect_eval J j (fun v => ((P j v).card : ℝ))).trans (h₁ j)
  rw [← univ_product_univ, expect_product, ← univ_product_univ]
  simp_rw [expect_product, expect_sum_comm, h₂, sum_const, card_univ, nsmul_eq_mul,
    Fintype.expect_const]
  ring

end ACPD.General
