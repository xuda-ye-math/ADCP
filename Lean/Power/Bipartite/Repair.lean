import Power.Foundation.Repair
import Power.Foundation.Basic

/-!
# Suffix codes and repair of missing prefix colors

A binary syndrome on the suffix gives a dominating set. Each coordinate
contributes its label times the side of the bipartition occupied by the letter.
An edge in that coordinate changes the syndrome by precisely its label.
-/

noncomputable section
namespace ADCP.Power
open Finset
open scoped Classical

variable {V : Type} {G : SimpleGraph V} {p : V → ZMod 2}

private abbrev Checks (f : ℕ) := Fin f → ZMod 2

private theorem card_checks (f : ℕ) : Fintype.card (Checks f) = 2 ^ f := by
  simp [Checks, ZMod.card]

private def syndrome {d f : ℕ} (p : V → ZMod 2) (L : Fin d → Checks f)
    (x : Vec V d) : Checks f :=
  ∑ i, fun k => p (x i) * L i k

private theorem syndrome_move (hp : Flips G p) (hn : NoIsolates G)
    {d f : ℕ} (L : Fin d → Checks f) (x : Vec V d) (i : Fin d) :
    ∃ y, Adj G x y ∧ syndrome p L y = syndrome p L x + L i := by
  obtain ⟨v, hv⟩ := hn (x i)
  let y := Function.update x i v
  refine ⟨y, ⟨i, ?_, ?_⟩, ?_⟩
  · simpa [y] using hv
  · intro j hj
    simp [y, hj]
  · unfold syndrome
    rw [← sum_erase_add _ _ (mem_univ i), ← sum_erase_add univ _ (mem_univ i), add_assoc]
    congr 1
    · refine sum_congr rfl fun j hj => ?_
      simp [y, (mem_erase.mp hj).1]
    · funext k
      simp [y, hp _ _ hv, add_mul]

variable [Fintype V]

/-- Give every nonzero syndrome its own coordinate, leaving spare coordinates
with zero label. Every syndrome then occurs in every closed neighborhood. -/
private theorem suffix_code (hp : Flips G p) (hn : NoIsolates G)
    {d f : ℕ} (hf : 2 ^ f ≤ d + 1) :
    ∃ C : Vec V d → Checks f, ∀ c, Dominates G (univ.filter fun x => C x = c) := by
  have hcard : Fintype.card {a : Checks f // a ≠ 0} ≤ Fintype.card (Fin d) := by
    rw [Fintype.card_subtype_compl (fun a : Checks f => a = 0), card_checks, Fintype.card_fin]
    simp
    omega
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
  let L := Function.extend e Subtype.val (fun _ => (0 : Checks f))
  refine ⟨syndrome p L, fun c x => ?_⟩
  by_cases h : c = syndrome p L x
  · exact ⟨x, mem_filter.mpr ⟨mem_univ _, h.symm⟩, Or.inl rfl⟩
  let a : {a : Checks f // a ≠ 0} := ⟨c - syndrome p L x, sub_ne_zero.mpr h⟩
  obtain ⟨y, hxy, hy⟩ := syndrome_move hp hn L x (e a)
  refine ⟨y, mem_filter.mpr ⟨mem_univ _, ?_⟩, Or.inr hxy⟩
  rw [hy, show L (e a) = c - syndrome p L x from e.injective.extend_apply _ _ a,
    add_sub_cancel]

/-- A suffix of any length has a dominating set of density at most
`2 / (d + 1)`. This includes the empty suffix. -/
theorem suffix_bound (hp : Flips G p) (hn : NoIsolates G) (d : ℕ) :
    (d + 1) * gamma G d ≤ 2 * Fintype.card V ^ d := by
  let f := Nat.log 2 (d + 1)
  obtain ⟨C, hC⟩ := suffix_code hp hn (d := d) (f := f) (Nat.pow_log_le_self 2 (by omega))
  have hs := sum_le_sum (s := univ) (fun c _ => gamma_le (hC c))
  rw [sum_card_fiberwise_eq_card_filter] at hs
  have h : 2 ^ f * gamma G d ≤ Fintype.card V ^ d := by
    simpa [card_checks] using hs
  have hpow : d + 1 ≤ 2 * 2 ^ f := by
    rw [mul_comm, ← pow_succ]
    exact (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (d + 1)).le
  calc
    _ ≤ 2 * 2 ^ f * gamma G d := Nat.mul_le_mul_right _ hpow
    _ = 2 * (2 ^ f * gamma G d) := mul_assoc _ _ _
    _ ≤ _ := Nat.mul_le_mul_left _ h

/-- Repair the missing prefix colors with `d` extra coordinates. -/
theorem repair [Nonempty V] (hp : Flips G p) (hn : NoIsolates G)
    {b d Q : ℕ} (hQ : 0 < Q) (C : Vec V b → Fin Q) :
    (gamma G (b + d) : ℝ) / (Fintype.card V : ℝ) ^ (b + d) ≤
      (1 + 2 * (missing G C : ℝ) / ((Fintype.card V : ℝ) ^ b * ((d : ℝ) + 1))) / Q := by
  have hc : (Q : ℝ) * gamma G (b + d) ≤
      (Fintype.card V : ℝ) ^ b * (Fintype.card V : ℝ) ^ d + (missing G C : ℝ) * gamma G d := by
    exact_mod_cast repair_count G (d := d) C
  have hs : ((d : ℝ) + 1) * gamma G d ≤ 2 * (Fintype.card V : ℝ) ^ d := by
    exact_mod_cast suffix_bound hp hn d
  have h₁ := mul_le_mul_of_nonneg_right hc (show 0 ≤ (d : ℝ) + 1 by positivity)
  have h₂ := mul_le_mul_of_nonneg_left hs (show 0 ≤ (missing G C : ℝ) by positivity)
  rw [pow_add]
  field_simp
  linarith only [h₁, h₂]

end ADCP.Power
