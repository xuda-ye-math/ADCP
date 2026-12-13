import General.Probability.RealizeField

/-!
# Finite random choices and nested palettes

The mark uses a single distinguished element of a finite square. The reserve
bit samples from a disjoint union. One summand consists of all samples missing
a fixed token and the other consists of m−1 copies of the original sample
space. This realizes the exact probability without any rounding.
-/

noncomputable section
namespace ACPD.General
open Finset
open scoped Classical BigOperators

variable {m L : ℕ} {τ : ℝ}

private theorem reserve_probability (hm : 3 ≤ m) (ht : τ < 1) {N : ℝ} (hN : 0 < N) :
    ((1-τ) * N) / ((1-τ) * N + N * ((m : ℝ)-1)) = 1 - ratio m τ := by
  have hd := rows_sub_one_pos hm
  have hb := sub_pos.mpr ht
  have he := add_pos one_pos (div_pos hb hd)
  rw [one_sub_ratio hm ht, ratio]
  field_simp
  ring

theorem exists_coins {F C : Type} [Field F] [DecidableEq F] [Fintype C] [Nonempty C]
    (hm : 3 ≤ m) (hq : 0 < L) (P : C → Finset (Token F L)) (ht : τ < 1)
    (hP : ∀ c : Token F L, (𝔼 s, if c ∈ P s then (1 : ℝ) else 0) = τ) :
    ∃ (A B : Type) (_ : Fintype A) (_ : Nonempty A) (_ : Fintype B) (_ : Nonempty B)
      (a : A → Prop) (b : B → Prop),
      (𝔼 s, Tests.ind (a s)) = markRate m ∧ (𝔼 s, Tests.ind (b s)) = 1 - ratio m τ := by
  have hm' : 0 < m - 1 := by omega
  let A := Fin ((m - 1)^2)
  let u : A := ⟨0, by positivity⟩
  let a : A → Prop := fun s => s = u
  have ha : (𝔼 s, Tests.ind (a s)) = markRate m := by
    rw [Fintype.expect_eq_sum_div_card]
    simp only [a, Tests.ind, sum_boole]
    have he : (univ.filter fun i => i = u) = {u} := by ext; simp
    simp [he, A, markRate, Nat.cast_sub (by omega : 1 ≤ m)]
  let z : Token F L := (1, ⟨0, hq⟩)
  let S := univ.filter fun s : C => z ∉ P s
  have hS : (S.card : ℝ) = (1-τ) * Fintype.card C := by
    have hz := hP z
    rw [Fintype.expect_eq_sum_div_card, sum_boole, div_eq_iff (by positivity)] at hz
    have hcard : (S.card : ℝ) + ((univ.filter fun s => z ∈ P s).card : ℝ) = Fintype.card C := by
      unfold S
      rw [add_comm, ← Nat.cast_add, card_filter_add_card_filter_not, card_univ]
    linarith only [hz, hcard]
  let B := ↥S ⊕ (C × Fin (m - 1))
  let b : B → Prop := Sum.elim (fun _ => True) (fun _ => False)
  let s := Classical.arbitrary C
  refine ⟨A, B, inferInstance, ⟨u⟩, inferInstance, ⟨Sum.inr (s, ⟨0, hm'⟩)⟩, a, b, ha, ?_⟩
  rw [Fintype.expect_eq_sum_div_card]
  simp only [B, Fintype.sum_sum_type]
  simp [b, Tests.ind, Nat.cast_sub (by omega : 1 ≤ m), hS]
  exact reserve_probability hm ht (show 0 < (Fintype.card C : ℝ) by positivity)

/-- Choose the main palette as a subset of the full palette. The floor is
taken only after accounting for all the other phase directions. -/
theorem exists_palettes (𝕂 : Type) [Fintype 𝕂] (hm : 3 ≤ m) (ht : τ < 1) (T : ℕ) :
    ∃ W₀ W : Finset 𝕂, W₀ ⊆ W ∧ W.card = ⌊ratio m τ * Fintype.card 𝕂⌋₊ ∧
      W₀.card = ⌊ratio m τ * Fintype.card 𝕂 * (1-markRate m)^(T-1)⌋₊ := by
  have hρ := ratio_pos hm ht
  have hsize : ⌊ratio m τ * Fintype.card 𝕂⌋₊ ≤ (univ : Finset 𝕂).card := by
    rw [card_univ]
    exact Nat.floor_le_of_le (mul_le_of_le_one_left (Nat.cast_nonneg _) (ratio_lt_one hm ht).le)
  obtain ⟨W, _, hW⟩ := exists_subset_card_eq hsize
  have hsmall : ⌊ratio m τ * Fintype.card 𝕂 * (1-markRate m)^(T-1)⌋₊ ≤ W.card := by
    rw [hW]
    exact Nat.floor_mono (mul_le_of_le_one_right (by positivity)
      (pow_le_one₀ (sub_nonneg.mpr (markRate_lt_one hm).le)
        (sub_le_self _ (markRate_pos hm).le)))
  obtain ⟨W₀, hsub, hW₀⟩ := exists_subset_card_eq hsmall
  exact ⟨W₀, W, hsub, hW, hW₀⟩

end ACPD.General
