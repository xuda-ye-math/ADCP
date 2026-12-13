import ADCP.P3.Path

/-!
# Suffix codes and repair of missing prefix colors

A binary syndrome on a suffix gives a dominating set. For each prefix color,
pair all missing prefixes with this same suffix set. Summing the resulting
bounds on `gamma` over colors keeps the counting in the natural numbers.
-/

noncomputable section
namespace ADCP
open Finset

private abbrev Checks (f : ℕ) := Fin f → ZMod 2

private theorem card_checks (f : ℕ) : Fintype.card (Checks f) = 2 ^ f := by
  simp [Checks, ZMod.card]

/-- At an endpoint the letter contributes its coordinate label, and at the
middle it contributes zero. -/
private def syndrome {d f : ℕ} (L : Fin d → Checks f) (x : Word d) : Checks f :=
  ∑ i, if x i = 1 then 0 else L i

private theorem syndrome_move {d f : ℕ} (L : Fin d → Checks f) (x : Word d) (i : Fin d) :
    ∃ y, Adj x y ∧ syndrome L y = syndrome L x + L i := by
  let y : Word d := Function.update x i (if x i = 1 then 0 else 1)
  refine ⟨y, ⟨i, ?_, ?_⟩, ?_⟩
  · by_cases hx : x i = 1 <;> simp [y, hx]
  · intro j hj
    simp [y, hj]
  · unfold syndrome
    rw [← sum_erase_add _ _ (mem_univ i), ← sum_erase_add univ _ (mem_univ i), add_assoc]
    congr 1
    · refine sum_congr rfl fun j hj => ?_
      simp [y, (mem_erase.mp hj).1]
    · have h : L i + L i = 0 := by
        funext k
        exact CharTwo.add_self_eq_zero (L i k)
      by_cases hx : x i = 1 <;> simp [y, hx, h]

/-- Give every nonzero syndrome its own coordinate, leaving spare coordinates
with zero label. Every syndrome then occurs in every closed neighborhood. -/
private theorem suffix_code {d f : ℕ} (hf : 2 ^ f ≤ d + 1) :
    ∃ C : Word d → Checks f, ∀ c, Dominates (univ.filter fun x => C x = c) := by
  have hcard : Fintype.card {a : Checks f // a ≠ 0} ≤ Fintype.card (Fin d) := by
    rw [Fintype.card_subtype_compl (fun a : Checks f => a = 0), card_checks, Fintype.card_fin]
    simp
    omega
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
  let L := Function.extend e Subtype.val (fun _ => (0 : Checks f))
  refine ⟨syndrome L, fun c x => ?_⟩
  by_cases h : c = syndrome L x
  · exact ⟨x, mem_filter.mpr ⟨mem_univ _, h.symm⟩, Or.inl rfl⟩
  let a : {a : Checks f // a ≠ 0} := ⟨c - syndrome L x, sub_ne_zero.mpr h⟩
  obtain ⟨y, hxy, hy⟩ := syndrome_move L x (e a)
  refine ⟨y, mem_filter.mpr ⟨mem_univ _, ?_⟩, Or.inr hxy⟩
  rw [hy, show L (e a) = c - syndrome L x from e.injective.extend_apply _ _ a,
    add_sub_cancel]

/-- A suffix of any length admits a dominating set of density at most
`2 / (d + 1)`. This includes the empty suffix. -/
theorem suffix_bound (d : ℕ) : (d + 1) * gamma d ≤ 2 * 3 ^ d := by
  let f := Nat.log 2 (d + 1)
  obtain ⟨C, hC⟩ := suffix_code (d := d) (f := f) (Nat.pow_log_le_self 2 (by omega))
  have hs := sum_le_sum (s := univ) (fun c _ => gamma_le (hC c))
  rw [sum_card_fiberwise_eq_card_filter] at hs
  have h : 2 ^ f * gamma d ≤ 3 ^ d := by
    simpa [card_checks] using hs
  have hpow : d + 1 ≤ 2 * 2 ^ f := by
    rw [mul_comm, ← pow_succ]
    exact (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (d + 1)).le
  calc
    _ ≤ 2 * 2 ^ f * gamma d := Nat.mul_le_mul_right _ hpow
    _ = 2 * (2 ^ f * gamma d) := mul_assoc _ _ _
    _ ≤ _ := Nat.mul_le_mul_left _ h

private theorem append_adj_left {b d : ℕ} {x y : Word b} (h : Adj x y) (z : Word d) :
    Adj (Fin.append x z) (Fin.append y z) := by
  obtain ⟨i, hi, he⟩ := h
  refine ⟨Fin.castAdd d i, by simpa only [Fin.append_left] using hi, ?_⟩
  refine Fin.addCases (fun j hj => ?_) (fun j _ => ?_)
  · rw [Fin.append_left, Fin.append_left]
    exact he j fun hji => hj (congrArg _ hji)
  · rw [Fin.append_right, Fin.append_right]

private theorem append_touch_right {b d : ℕ} (x : Word b) {z t : Word d} (h : Touch z t) :
    Touch (Fin.append x z) (Fin.append x t) := by
  rcases h with rfl | ⟨i, hi, he⟩
  · exact Or.inl rfl
  refine Or.inr ⟨Fin.natAdd b i, by simpa only [Fin.append_right] using hi, ?_⟩
  refine Fin.addCases (fun j _ => ?_) (fun j hj => ?_)
  · rw [Fin.append_left, Fin.append_left]
  · rw [Fin.append_right, Fin.append_right]
    exact he j fun hji => hj (congrArg _ hji)

open scoped Classical in
/-- For one target color, take all suffixes at prefixes of this color, and
only the dominating suffixes at prefixes whose neighbors miss the color. -/
private theorem repair_color {b d Q : ℕ} (C : Word b → Fin Q) (c : Fin Q)
    {S : Finset (Word d)} (hS : Dominates S) :
    gamma (b + d) ≤ (univ.filter fun x => C x = c).card * 3 ^ d +
      (univ.filter fun x => ¬ Sees C x c).card * S.card := by
  let A := univ.filter fun x => C x = c
  let B := univ.filter fun x => ¬ Sees C x c
  let pairs : Finset (Word b × Word d) := A ×ˢ univ ∪ B ×ˢ S
  let join := fun p : Word b × Word d => Fin.append p.1 p.2
  have hdom : Dominates (pairs.image join) := by
    intro w
    let x : Word b := fun i => w (Fin.castAdd d i)
    let z : Word d := fun j => w (Fin.natAdd b j)
    have hw : Fin.append x z = w := Fin.append_castAdd_natAdd
    rw [← hw]
    by_cases h : Sees C x c
    · obtain ⟨y, hxy, hy⟩ := h
      have hp : (y, z) ∈ pairs := mem_union_left _ <|
        mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, hy⟩, mem_univ _⟩
      exact ⟨_, mem_image_of_mem join hp, Or.inr (append_adj_left hxy z)⟩
    · obtain ⟨t, ht, hzt⟩ := hS z
      have hp : (x, t) ∈ pairs := mem_union_right _ <|
        mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, h⟩, ht⟩
      exact ⟨_, mem_image_of_mem join hp, append_touch_right x hzt⟩
  calc
    _ ≤ (pairs.image join).card := gamma_le hdom
    _ ≤ pairs.card := card_image_le
    _ ≤ (A ×ˢ (univ : Finset (Word d))).card + (B ×ˢ S).card := card_union_le _ _
    _ = _ := by rw [card_product, card_product, card_univ, card_word]

/-- Sum the repair estimate over all target colors. -/
theorem repair_count {b d Q : ℕ} (C : Word b → Fin Q) :
    Q * gamma (b + d) ≤ 3 ^ b * 3 ^ d + missing C * gamma d := by
  classical
  obtain ⟨S, hS, hs⟩ := gamma_spec d
  have hmiss : (∑ c, (univ.filter fun x => ¬ Sees C x c).card) = missing C := by
    simp only [missing, card_filter, Fintype.sum_prod_type_right]
  have h := sum_le_sum (s := univ) (fun c _ => repair_color C c hS)
  rw [sum_add_distrib, ← sum_mul, ← sum_mul, hmiss, sum_card_fiberwise_eq_card_filter, hs] at h
  simpa using h

/-- Repair the missing prefix colors with `d` extra coordinates. -/
theorem repair {b d Q : ℕ} (hQ : 0 < Q) (C : Word b → Fin Q) :
    (gamma (b+d) : ℝ) / 3 ^ (b+d) ≤
      (1 + 2 * (missing C : ℝ) / (3 ^ b * ((d : ℝ) + 1))) / Q := by
  have hc : (Q : ℝ) * gamma (b+d) ≤ 3 ^ b * 3 ^ d + (missing C : ℝ) * gamma d := by
    exact_mod_cast repair_count (d := d) C
  have hs : ((d : ℝ) + 1) * gamma d ≤ 2 * 3 ^ d := by
    exact_mod_cast suffix_bound d
  have h₁ := mul_le_mul_of_nonneg_right hc (show 0 ≤ (d : ℝ) + 1 by positivity)
  have h₂ := mul_le_mul_of_nonneg_left hs (show 0 ≤ (missing C : ℝ) by positivity)
  rw [pow_add]
  field_simp
  linarith only [h₁, h₂]

end ADCP
