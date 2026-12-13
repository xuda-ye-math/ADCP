import ACPD.P3.Blocks
import ACPD.P3.LocalCode
import ACPD.Binary.Virtual

/-!
# Realizing virtual moves by binary flips

For each fixed choice of codes and initial shift, the compressed state and the
table define a coloring on the long input. A flip only changes the table in
its own block, so a rule that does not query this block sees no table change.
-/

noncomputable section
namespace ACPD.Lift
open Finset Blocks LocalCode

variable {J X : Type} {b q r : ℕ} [Fintype J] [DecidableEq J]

/-- One binary parity per block. -/
def parities (J : Type) [Fintype J] (b : ℕ) (x : Bits (Fintype.card J * b)) : J → ZMod 2 :=
  fun ν => parity (split J b x ν)

/-- The current inner labels, encoded by the permutation of the current parity. -/
def labels (F : Coloring b q) (π : J → Code q) (x B : Bits (Fintype.card J * b)) : J → Fin q :=
  fun ν => label F (π ν) (split J b x ν) (split J b B ν)

/-- Each row records all increments that a free coordinate in that block can realize. -/
def table (F : Coloring b q) (π : J → Code q) (x B : Bits (Fintype.card J * b)) : Table J q :=
  fun ν => moves F (π ν) (split J b x ν) (split J b B ν)

/-- The initial state `ξ` is shifted using the block parities and encoded labels. -/
def state (m : Movement J X q) (F : Coloring b q) (π : J → Code q) (ξ : X)
    (x B : Bits (Fintype.card J * b)) : X :=
  m.shift (parities J b x) (labels F π x B) ξ

/-- The lifted binary coloring at a fixed choice of all its randomness. -/
def color (m : Movement J X q) (R : Rule J X q r) (F : Coloring b q) (π : J → Code q)
    (ξ : X) : Coloring (Fintype.card J * b) r :=
  fun x B => R.color (state m F π ξ x B) (table F π x B)

section Realization
variable (m : Movement J X q) (R : Rule J X q r) (F : Coloring b q) (π : J → Code q)
  (ξ : X) (x B : Bits (Fintype.card J * b))

lemma parities_flip (ν : J) (i : Fin b) :
    parities J b (flip x (coord J b (ν, i))) =
      Function.update (parities J b x) ν (parities J b x ν + 1) := by
  funext μ
  by_cases h : μ = ν
  · subst μ
    simp [parities, parity_flip]
  · simp [parities, h]

lemma labels_flip (ν : J) (i : Fin b) :
    labels F π (flip x (coord J b (ν, i))) B =
      Function.update (labels F π x B) ν
        (label F (π ν) (flip (split J b x ν) i) (split J b B ν)) := by
  funext μ
  by_cases h : μ = ν
  · subst μ
    simp [labels]
  · simp [labels, h]

omit [DecidableEq J] in
lemma table_flip_ne {ν μ : J} (i : Fin b) (h : μ ≠ ν) :
    table F π (flip x (coord J b (ν, i))) B μ = table F π x B μ := by
  simp [table, h]

omit [DecidableEq J] in
lemma table_mask_flip_ne {ν μ : J} (i : Fin b) (h : μ ≠ ν) :
    table F π x (flip B (coord J b (ν, i))) μ = table F π x B μ := by
  simp [table, h]

/-- The abstract shift identity gives the compressed state after any binary flip. -/
lemma state_flip (ν : J) (i : Fin b) :
    state m F π ξ (flip x (coord J b (ν, i))) B =
      m.act ν (label F (π ν) (flip (split J b x ν) i) (split J b B ν) - labels F π x B ν)
        (state m F π ξ x B) := by
  unfold state
  rw [parities_flip, labels_flip, m.spec]

/-- Every permitted virtual move is realized by a free binary coordinate.
The new table agrees with the old one off the moving block. -/
theorem realize (ν : J) (c : Fin q) (hc : c ∈ table F π x B ν) :
    ∃ i : Fin b, B (coord J b (ν, i)) = 0 ∧
      state m F π ξ (flip x (coord J b (ν, i))) B = m.act ν c (state m F π ξ x B) ∧
      ∀ μ, μ ≠ ν → table F π (flip x (coord J b (ν, i))) B μ = table F π x B μ := by
  obtain ⟨i, hi, rfl⟩ := (mem_moves_iff F (π ν) (split J b x ν) (split J b B ν) c).mp hc
  exact ⟨i, hi, state_flip m F π ξ x B ν i, fun _ h => table_flip_ne F π x B i h⟩

/-- A destination that does not query the moving block gives the same color
with the actual table as with the frozen table. -/
theorem mem_available (ν : J) (c : Fin q) (hc : c ∈ table F π x B ν)
    (hν : ν ∉ R.query (m.act ν c (state m F π ξ x B))) :
    R.color (m.act ν c (state m F π ξ x B)) (table F π x B) ∈
      available (color m R F π ξ) x B := by
  obtain ⟨i, hi, hs, ht⟩ := realize m F π ξ x B ν c hc
  refine mem_image.mpr ⟨coord J b (ν, i), mem_filter.mpr ⟨mem_univ _, hi⟩, ?_⟩
  unfold color
  rw [hs]
  exact R.localize _ _ _ fun μ hμ => ht μ (fun h => hν (h ▸ hμ))

/-- Counting possible losses over all moves also covers blocked moves. -/
theorem frozen_le :
    (frozen m R (state m F π ξ x B) (table F π x B)).card ≤
      (available (color m R F π ξ) x B).card + losses m R (state m F π ξ x B) := by
  let s := state m F π ξ x B
  let bad := univ.filter fun p : J × Fin q => p.1 ∈ R.query (m.act p.1 p.2 s)
  let out := fun p : J × Fin q => R.color (m.act p.1 p.2 s) (table F π x B)
  have hbad : bad.card = losses m R s := by
    simp only [bad, card_filter, Fintype.sum_prod_type, losses]
  have hsub : frozen m R s (table F π x B) ⊆
      available (color m R F π ξ) x B ∪ bad.image out := by
    intro a ha
    obtain ⟨ν, _, hv⟩ := mem_biUnion.mp ha
    obtain ⟨c, hc, rfl⟩ := mem_image.mp hv
    by_cases hν : ν ∈ R.query (m.act ν c s)
    · have hp : (ν, c) ∈ bad := mem_filter.mpr ⟨mem_univ _, hν⟩
      exact mem_union_right _ (mem_image_of_mem out hp)
    · exact mem_union_left _ (mem_available m R F π ξ x B ν c hc hν)
  exact (card_le_card hsub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left (card_image_le.trans hbad.le) _))

/-- The frozen colors cannot outnumber the permitted moves. Since each
permutation preserves cardinalities, this is also a bound by inner label counts. -/
theorem frozen_le_sum [NeZero q] (s : X) :
    (frozen m R s (table F π x B)).card ≤
      ∑ ν, (available F (split J b x ν) (split J b B ν)).card := by
  apply card_biUnion_le.trans
  refine sum_le_sum fun ν _ => ?_
  exact card_image_le.trans (card_moves F (π ν) (split J b x ν) (split J b B ν)).le

end Realization

section Sensitivity
variable (m : Movement J X q) (R : Rule J X q r) (F : Coloring b q) (π : J → Code q)
  (ξ : X) (x B : Bits (Fintype.card J * b))

/-- If a mask flip preserves its inner color, the compressed state stays fixed. -/
lemma state_mask_flip (ν : J) (i : Fin b)
    (hi : F (split J b x ν) (flip (split J b B ν) i) = F (split J b x ν) (split J b B ν)) :
    state m F π ξ x (flip B (coord J b (ν, i))) = state m F π ξ x B := by
  have hl : labels F π x (flip B (coord J b (ν, i))) = labels F π x B := by
    funext μ
    by_cases h : μ = ν
    · subst μ
      simp only [labels, split_flip_same]
      exact label_flip_eq F (π ν) _ _ _ hi
    · simp [labels, h]
  rw [state, hl, state]

/-- An unqueried block cannot affect the lifted color by a mask flip that
preserves the inner color. -/
lemma color_mask_flip (ν : J) (i : Fin b)
    (hν : ν ∉ R.query (state m F π ξ x B))
    (hi : F (split J b x ν) (flip (split J b B ν) i) = F (split J b x ν) (split J b B ν)) :
    color m R F π ξ x (flip B (coord J b (ν, i))) = color m R F π ξ x B := by
  unfold color
  rw [state_mask_flip m F π ξ x B ν i hi]
  exact R.localize _ _ _ fun μ hμ =>
    table_mask_flip_ne F π x B i (fun h => hν (h ▸ hμ))

/-- All sensitive mask bits either change an inner label or lie in a queried block. -/
theorem sensitive_le :
    (sensitive (color m R F π ξ) x B).card ≤
      (∑ ν, (sensitive F (split J b x ν) (split J b B ν)).card) +
        b * (R.query (state m F π ξ x B)).card := by
  let Q := R.query (state m F π ξ x B)
  have hQ : b * Q.card = ∑ ν : J, ∑ _i : Fin b, if ν ∈ Q then 1 else 0 := by
    simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, ← mul_sum, ← card_filter,
      filter_mem_eq_inter, univ_inter]
  rw [hQ, ← sum_add_distrib]
  simp only [sensitive, card_filter]
  rw [← (coord J b).sum_comp, Fintype.sum_prod_type]
  refine sum_le_sum fun ν _ => ?_
  rw [← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  by_cases hν : ν ∈ Q
  · rw [ite_eq_left hν]
    split_ifs <;> omega
  by_cases hi : F (split J b x ν) (flip (split J b B ν) i) =
      F (split J b x ν) (split J b B ν)
  · simp [color_mask_flip m R F π ξ x B ν i hν hi, hν, hi]
  · rw [ite_eq_left hi]
    split_ifs <;> omega

end Sensitivity
end ACPD.Lift
