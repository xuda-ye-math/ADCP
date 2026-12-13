import ACPD.P3.Masked

/-!
# Overlay of two masked colorings

A common shift suffices. For each fixed word, translating its A bits or its B
bits by the uniform shift gives a uniform binary vector. The two contributions
to the loss are added, so their joint distribution need not be a product.
-/

noncomputable section
open Filter Finset
open scoped Classical
namespace ACPD
namespace Overlay

variable {b q : ℕ}

/-- Exchange the endpoint letters and keep the middle letter fixed. -/
def swap (b : ℕ) : Equiv.Perm (Word b) where
  toFun w i := 2 - w i
  invFun w i := 2 - w i
  left_inv w := by funext i; exact (show ∀ a : Fin 3, 2 - (2 - a) = a by decide) (w i)
  right_inv w := by funext i; exact (show ∀ a : Fin 3, 2 - (2 - a) = a by decide) (w i)

@[simp] lemma endA_swap (w : Word b) : endA (swap b w) = endB w := by
  funext i
  exact (show ∀ a : Fin 3, (if 2 - a = 0 then (1 : ZMod 2) else 0) =
    (if a = 2 then 1 else 0) by decide) (w i)

@[simp] lemma endB_swap (w : Word b) : endB (swap b w) = endA w := by
  funext i
  exact (show ∀ a : Fin 3, (if 2 - a = 2 then (1 : ZMod 2) else 0) =
    (if a = 0 then 1 else 0) by decide) (w i)

lemma moveA (w : Word b) (i : Fin b) (h : endB w i = 0) :
    ∃ v, Adj w v ∧ endA v = flip (endA w) i ∧ endB v = endB w := by
  let v := Function.update w i (if w i = 0 then 1 else 0)
  have hi : w i ≠ 2 := by simpa [endB] using h
  refine ⟨v, ⟨i, ?_, ?_⟩, ?_, ?_⟩
  · simp only [v, Function.update_self]
    revert hi
    generalize w i = a
    decide +revert
  · intro j hj
    simp [v, hj]
  · funext j
    by_cases hj : j = i
    · subst j
      simp only [endA, flip, v, Function.update_self]
      revert hi
      generalize w i = a
      decide +revert
    · simp [endA, flip, v, hj]
  · funext j
    by_cases hj : j = i
    · subst j
      simp only [endB, v, Function.update_self]
      revert hi
      generalize w i = a
      decide +revert
    · simp [endB, v, hj]

lemma moveB (w : Word b) (i : Fin b) (h : endA w i = 0) :
    ∃ v, Adj w v ∧ endA v = endA w ∧ endB v = flip (endB w) i := by
  obtain ⟨v, ⟨j, hj, he⟩, ha, hb⟩ := moveA (swap b w) i (by simpa using h)
  simp only [endA_swap, endB_swap] at ha hb
  refine ⟨swap b v, ⟨j, ?_, ?_⟩, by rw [endA_swap, hb], by rw [endB_swap, ha]⟩
  · have hm : ∀ x : Word b, swap b x j = 1 ↔ x j = 1 :=
      fun x => (show ∀ a : Fin 3, 2 - a = 1 ↔ a = 1 by decide) (x j)
    rw [hm] at hj
    rwa [ne_eq, hm]
  · intro k hk
    calc
      w k = 2 - swap b w k := (show ∀ a : Fin 3, a = 2 - (2 - a) by decide) (w k)
      _ = 2 - v k := by rw [he k hk]
      _ = swap b v k := rfl

lemma flip_shift (x M : Bits b) (i : Fin b) : flip x i + M = flip (x + M) i := by
  funext j
  by_cases hj : j = i
  · subst j
    simp [flip, add_right_comm]
  · simp [flip, hj]

def parity (x : Bits b) : ZMod 2 := ∑ i, x i

lemma parity_flip (x : Bits b) (i : Fin b) : parity (flip x i) = parity x + 1 := by
  unfold parity flip
  rw [sum_update_of_mem (mem_univ i), ← univ.sum_erase_add x (mem_univ i),
    sdiff_singleton_eq_erase]
  abel

/- Removing indices can lose at most one color per index. -/
def kept (F : Coloring b q) (x B : Bits b) (T : Finset (Fin b)) : Finset (Fin q) :=
  (univ.filter (fun i => B i = 0 ∧ i ∉ T)).image (fun i => F (flip x i) B)

lemma card_available_le (F : Coloring b q) (x B : Bits b) (T : Finset (Fin b)) :
    (available F x B).card ≤ (kept F x B T).card + T.card := by
  let f := fun i => F (flip x i) B
  have h : available F x B ⊆ kept F x B T ∪ T.image f := by
    intro c hc
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hc
    rcases mem_filter.mp hi with ⟨_, hi⟩
    by_cases hit : i ∈ T
    · exact mem_union_right _ (mem_image_of_mem f hit)
    · exact mem_union_left _ (mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ i, hi, hit⟩))
  exact (card_le_card h).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))

def seen {Q : ℕ} (C : Word b → Fin Q) (w : Word b) : Finset (Fin Q) :=
  univ.filter (Sees C w)

lemma missing_eq_sum {Q : ℕ} (C : Word b → Fin Q) :
    (missing C : ℝ) = ∑ w, ((Q : ℝ) - (seen C w).card) := by
  rw [missing, card_filter, Fintype.sum_prod_type, Nat.cast_sum]
  refine sum_congr rfl fun w _ => ?_
  have h := card_filter_add_card_filter_not (s := univ) (Sees C w)
  rw [card_univ, Fintype.card_fin] at h
  rw [← card_filter, seen, eq_sub_iff_add_eq, ← Nat.cast_add, add_comm, h]

def encode (q : ℕ) : ZMod 2 × Fin q ≃ Fin (2 * q) :=
  Fintype.equivOfCardEq (by simp [ZMod.card])

/-- All colors with fixed parity and a fixed translation of the second label. -/
def layer (p : ZMod 2) (t : Fin q) (S : Finset (Fin q)) : Finset (Fin (2 * q)) :=
  S.image fun c => encode q (p, c + t)

lemma card_layer (p : ZMod 2) (t : Fin q) (S : Finset (Fin q)) :
    (layer p t S).card = S.card := by
  apply card_image_of_injective
  intro a b h
  exact add_right_cancel (congrArg Prod.snd ((encode q).injective h))

lemma layers_disjoint (p : ZMod 2) (r s : Fin q) (S T : Finset (Fin q)) :
    Disjoint (layer (p + 1) r S) (layer p s T) := by
  rw [disjoint_left]
  intro c hc hc'
  obtain ⟨a, _, rfl⟩ := mem_image.mp hc
  obtain ⟨d, _, hd⟩ := mem_image.mp hc'
  have hp : p = p + 1 := congrArg Prod.fst ((encode q).injective hd)
  exact one_ne_zero (add_left_cancel (hp.symm.trans (add_zero p).symm))

def color (F : Coloring b q) (M : Bits b) (w : Word b) : Fin (2 * q) :=
  encode q (parity (endA w), F (endA w + M) (endB w) + F (endB w + M) (endA w))

lemma first_layer (F : Coloring b q) (M : Bits b) (w : Word b) :
    layer (parity (endA w) + 1) (F (endB w + M) (endA w))
      (kept F (endA w + M) (endB w) (sensitive F (endB w + M) (endA w))) ⊆
      seen (color F M) w := by
  intro c hc
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hc
  obtain ⟨i, hi, rfl⟩ := mem_image.mp ha
  obtain ⟨_, hi, hs⟩ := mem_filter.mp hi
  obtain ⟨v, hv, ha, hb⟩ := moveA w i hi
  simp [sensitive] at hs
  refine mem_filter.mpr ⟨mem_univ _, v, hv, ?_⟩
  rw [color, ha, hb, flip_shift, parity_flip, hs]

lemma second_layer (F : Coloring b q) (M : Bits b) (w : Word b) :
    layer (parity (endA w)) (F (endA w + M) (endB w))
      (kept F (endB w + M) (endA w) (sensitive F (endA w + M) (endB w))) ⊆
      seen (color F M) w := by
  intro c hc
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hc
  obtain ⟨i, hi, rfl⟩ := mem_image.mp ha
  obtain ⟨_, hi, hs⟩ := mem_filter.mp hi
  obtain ⟨v, hv, ha, hb⟩ := moveB w i hi
  simp [sensitive] at hs
  refine mem_filter.mpr ⟨mem_univ _, v, hv, ?_⟩
  rw [color, ha, hb, flip_shift, hs, add_comm (F (endA w + M) (endB w))]

def loss (F : Coloring b q) (x B : Bits b) : ℝ :=
  (q : ℝ) - (available F x B).card + (sensitive F x B).card

lemma loss_bound (F : Coloring b q) (M : Bits b) (w : Word b) :
    ((2 * q : ℕ) : ℝ) - (seen (color F M) w).card ≤
      loss F (endA w + M) (endB w) + loss F (endB w + M) (endA w) := by
  have hs := card_le_card (union_subset (first_layer F M w) (second_layer F M w))
  rw [card_union_of_disjoint (layers_disjoint _ _ _ _ _), card_layer, card_layer] at hs
  have ha := card_available_le F (endA w + M) (endB w) (sensitive F (endB w + M) (endA w))
  have hb := card_available_le F (endB w + M) (endA w) (sensitive F (endA w + M) (endB w))
  unfold loss
  rify at hs ha hb
  push_cast
  linarith

/-- The endpoint symmetry makes the two total losses equal, shift by shift. -/
lemma missing_le (F : Coloring b q) (M : Bits b) :
    (missing (color F M) : ℝ) ≤ 2 * ∑ w, loss F (endA w + M) (endB w) := by
  rw [missing_eq_sum]
  apply le_trans (sum_le_sum (fun w _ => loss_bound F M w))
  rw [sum_add_distrib, two_mul]
  have h := Equiv.sum_comp (swap b) (fun w => loss F (endA w + M) (endB w))
  simp only [endA_swap, endB_swap] at h
  rw [h]

lemma sum_loss (F : Coloring b q) :
    (∑ M : Bits b, ∑ w, loss F (endA w + M) (endB w)) =
      2 ^ b * ((q : ℝ) - meanU F + meanI F) * 3 ^ b := by
  rw [sum_comm]
  have hs (w : Word b) :
      (∑ M : Bits b, loss F (endA w + M) (endB w)) = ∑ x, loss F x (endB w) :=
    Equiv.sum_comp (Equiv.addLeft (endA w)) (fun x => loss F x (endB w))
  have hc : Fintype.card (Bits b) = 2 ^ b := by simp [Bits, ZMod.card]
  simp_rw [hs]
  unfold loss meanU meanI
  simp only [sum_add_distrib, sum_sub_distrib, sum_const, card_univ, hc, card_word, nsmul_eq_mul]
  push_cast
  field_simp

end Overlay

/-- Combining both classes of moves costs at most twice the mean masked loss. -/
theorem overlay {b q : ℕ} (F : Coloring b q) :
    ∃ C : Word b → Fin (2 * q),
      (missing C : ℝ) ≤ 2 * ((q : ℝ) - meanU F + meanI F) * 3 ^ b := by
  have h : (∑ M : Bits b, ∑ w, Overlay.loss F (endA w + M) (endB w)) ≤
      ∑ _M : Bits b, ((q : ℝ) - meanU F + meanI F) * 3 ^ b := by
    rw [Overlay.sum_loss, sum_const, card_univ, nsmul_eq_mul]
    have hc : Fintype.card (Bits b) = 2 ^ b := by simp [Bits, ZMod.card]
    rw [hc, Nat.cast_pow, Nat.cast_ofNat, mul_assoc (2 ^ b : ℝ)]
  obtain ⟨M, _, hm⟩ := exists_le_of_sum_le univ_nonempty h
  refine ⟨Overlay.color F M, (Overlay.missing_le F M).trans ?_⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hm (by norm_num)

theorem goodPrefix_of_masked {b : ℕ} (hb : 0 < b) {ε : ℝ} (hε : 0 < ε)
    (h : GoodMasked b (ε / 6)) : GoodPrefix b ε := by
  obtain ⟨q, hq, F, hq', hu, hi⟩ := h
  obtain ⟨C, hc⟩ := overlay F
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  obtain ⟨hl, hr⟩ := abs_lt.mp hq'
  have hlo := (lt_div_iff₀ hb').mp (lt_sub_iff_add_lt.mp hl)
  have hhi := (div_lt_iff₀ hb').mp (sub_lt_iff_lt_add.mp hr)
  have hu' := (lt_div_iff₀ hb').mp hu
  have hi' := (div_lt_iff₀ hb').mp hi
  refine ⟨2 * q, by positivity, C, ?_, hc.trans ?_⟩
  · push_cast
    linarith only [hlo, mul_pos hε hb']
  · apply mul_le_mul_of_nonneg_right _ (by positivity)
    linarith only [hhi, hu', hi']

/-- A supply of good masked colorings suffices for the path prefix construction. -/
theorem prefix_of_masked (h : MaskedSupply) : PrefixSupply := by
  intro ε hε B hB
  filter_upwards [h (ε / 6) (by positivity) B hB] with j hj
  exact goodPrefix_of_masked (by positivity) hε hj

end ACPD
