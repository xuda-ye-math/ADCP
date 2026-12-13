import Mixed.Product.Moments

/-!
# Repairing missing colors on a Cartesian product

A partial cover only has to dominate a specified target set. The centers may
lie anywhere in the graph. In the product, fixing a desired prefix color
covers all suffix targets at prefixes seeing that color. The other prefixes
receive their own copy of a minimum partial cover of the suffix.
-/

noncomputable section
namespace ACPD.Mixed.Factor
open Finset
open scoped Classical BigOperators

variable {A B : Factor}

def Covers (A : Factor) (T S : Finset A.V) : Prop :=
  ∀ x ∈ T, ∃ y ∈ S, x = y ∨ A.G.Adj x y

def coverNumber (A : Factor) (T : Finset A.V) : ℕ :=
  sInf {k : ℕ | ∃ S, A.Covers T S ∧ S.card = k}

def coverFraction (A : Factor) (T : Finset A.V) : ℝ :=
  A.coverNumber T / (Fintype.card A.V : ℝ)

theorem coverNumber_spec (A : Factor) (T : Finset A.V) :
    ∃ S, A.Covers T S ∧ S.card = A.coverNumber T := by
  apply Nat.sInf_mem (s := {k : ℕ | ∃ S, A.Covers T S ∧ S.card = k})
  exact ⟨_, T, fun x hx => ⟨x, hx, Or.inl rfl⟩, rfl⟩

theorem coverNumber_le {T S : Finset A.V} (h : A.Covers T S) :
    A.coverNumber T ≤ S.card :=
  Nat.sInf_le ⟨S, h, rfl⟩

theorem coverNumber_univ (A : Factor) : A.coverNumber univ = dominationNumber A.G := by
  have h (S : Finset A.V) : A.Covers univ S ↔ IsDominatingSet A.G S := by
    simp [Covers, isDominatingSet_iff]
  simp only [coverNumber, dominationNumber, h]

theorem coverFraction_univ (A : Factor) : A.coverFraction univ = A.frac := by
  rw [coverFraction, coverNumber_univ, frac]

theorem coverFraction_nonneg (A : Factor) (T : Finset A.V) : 0 ≤ A.coverFraction T := by
  unfold coverFraction
  positivity

theorem coverFraction_le {T S : Finset A.V} (h : A.Covers T S) :
    A.coverFraction T ≤ (S.card : ℝ) / Fintype.card A.V :=
  div_le_div_of_nonneg_right (Nat.cast_le.mpr (coverNumber_le h)) (by positivity)

theorem coverFraction_le_size (A : Factor) (T : Finset A.V) :
    A.coverFraction T ≤ (T.card : ℝ) / Fintype.card A.V :=
  coverFraction_le fun x hx => ⟨x, hx, Or.inl rfl⟩

theorem coverFraction_mono {T U : Finset A.V} (h : T ⊆ U) :
    A.coverFraction T ≤ A.coverFraction U := by
  obtain ⟨S, hS, hs⟩ := A.coverNumber_spec U
  refine (coverFraction_le (S := S) fun x hx => hS x (h hx)).trans_eq ?_
  rw [hs, coverFraction]

theorem coverFraction_union (A : Factor) (T U : Finset A.V) :
    A.coverFraction (T ∪ U) ≤ A.coverFraction T + A.coverFraction U := by
  obtain ⟨S, hS, hs⟩ := A.coverNumber_spec T
  obtain ⟨R, hR, hr⟩ := A.coverNumber_spec U
  have h : A.Covers (T ∪ U) (S ∪ R) := by
    intro x hx
    rcases mem_union.mp hx with hx | hx
    · obtain ⟨y, hy, hxy⟩ := hS x hx
      exact ⟨y, mem_union_left _ hy, hxy⟩
    · obtain ⟨y, hy, hxy⟩ := hR x hx
      exact ⟨y, mem_union_right _ hy, hxy⟩
  refine (coverFraction_le h).trans ?_
  rw [coverFraction, coverFraction, ← add_div, ← hs, ← hr, ← Nat.cast_add]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_union_le _ _)) (by positivity)

theorem frac_nonneg (A : Factor) : 0 ≤ A.frac :=
  (A.coverFraction_univ ▸ A.coverFraction_nonneg univ)

theorem frac_le_one (A : Factor) : A.frac ≤ 1 := by
  have hn : (Fintype.card A.V : ℝ) ≠ 0 := by positivity
  simpa only [coverFraction_univ, card_univ, div_self hn] using A.coverFraction_le_size univ

private theorem touch_right (A : Factor) (x : A.V) {z t : B.V}
    (h : z = t ∨ B.G.Adj z t) : (x,z) = (x,t) ∨ (A.box B).G.Adj (x,z) (x,t) :=
  h.imp (congrArg (Prod.mk x)) SimpleGraph.boxProd_adj_right.mpr

theorem coverFraction_box_le_right (A B : Factor) (T : Finset B.V) :
    (A.box B).coverFraction (univ ×ˢ T) ≤ B.coverFraction T := by
  obtain ⟨S, hS, hs⟩ := B.coverNumber_spec T
  have h : (A.box B).Covers (univ ×ˢ T) (univ ×ˢ S) := by
    rintro ⟨x,z⟩ hz
    obtain ⟨t, ht, hzt⟩ := hS z (mem_product.mp hz).2
    exact ⟨(x,t), mem_product.mpr ⟨mem_univ _, ht⟩, touch_right A x hzt⟩
  refine (coverFraction_le h).trans_eq ?_
  change (((univ : Finset A.V) ×ˢ S).card : ℝ) / Fintype.card (A.box B).V = _
  rw [card_product, card_univ, hs, card_box, Nat.cast_mul, Nat.cast_mul,
    mul_div_mul_left _ _ (by positivity)]
  rfl

theorem frac_box_le_right (A B : Factor) : (A.box B).frac ≤ B.frac := by
  rw [← coverFraction_univ, ← coverFraction_univ B]
  have h := A.coverFraction_box_le_right B univ
  rw [univ_product_univ] at h
  exact h

theorem frac_box_le_left (A B : Factor) : (A.box B).frac ≤ A.frac :=
  (box_comm A B).frac.trans_le (frac_box_le_right _ _)

variable {Q : Type} [DecidableEq Q]

theorem weight_le_mean (A : Factor) (f : A.V → Q) : A.weight f ≤ A.mean :=
  expect_le_expect fun _ _ => Nat.cast_le.mpr card_image_le

theorem weight_le_card [Fintype Q] (A : Factor) (f : A.V → Q) :
    A.weight f ≤ Fintype.card Q :=
  expect_le univ_nonempty fun x _ => Nat.cast_le.mpr (card_le_univ (A.seen f x))

private theorem repair_color (f : A.V → Q) (c : Q) {T S : Finset B.V} (hS : B.Covers T S) :
    (A.box B).coverNumber (univ ×ˢ T) ≤ (univ.filter fun x => f x = c).card * T.card +
      (univ.filter fun x => c ∉ A.seen f x).card * S.card := by
  let U := univ.filter fun x => f x = c
  let W := univ.filter fun x => c ∉ A.seen f x
  have h : (A.box B).Covers (univ ×ˢ T) (U ×ˢ T ∪ W ×ˢ S) := by
    rintro ⟨x,z⟩ hz
    have hz' : z ∈ T := (mem_product.mp hz).2
    by_cases hc : c ∈ A.seen f x
    · obtain ⟨y, hy, hfy⟩ := mem_image.mp hc
      exact ⟨(y,z), mem_union_left _ (mem_product.mpr
        ⟨mem_filter.mpr ⟨mem_univ _, hfy⟩, hz'⟩),
        Or.inr (SimpleGraph.boxProd_adj_left.mpr (mem_filter.mp hy).2)⟩
    · obtain ⟨t, ht, hzt⟩ := hS z hz'
      exact ⟨(x,t), mem_union_right _ (mem_product.mpr
        ⟨mem_filter.mpr ⟨mem_univ _, hc⟩, ht⟩), touch_right A x hzt⟩
  refine (coverNumber_le h).trans ((card_union_le _ _).trans_eq ?_)
  exact congrArg₂ (· + ·) (card_product U T) (card_product W S)

variable [Fintype Q]

/-- Total number of missing incidences, counted by color. -/
theorem sum_missing (A : Factor) (f : A.V → Q) :
    (∑ c : Q, ((univ.filter fun x => c ∉ A.seen f x).card : ℝ)) =
      (Fintype.card Q - A.weight f) * Fintype.card A.V := by
  have he (x : A.V) :
      ((univ.filter fun c => c ∉ A.seen f x).card : ℝ) = Fintype.card Q - (A.seen f x).card := by
    rw [eq_sub_iff_add_eq, add_comm, ← Nat.cast_add]
    congr 1
    simpa only [filter_mem_eq_inter, univ_inter, card_univ] using
      card_filter_add_card_filter_not (s := univ) (fun c => c ∈ A.seen f x)
  calc
    _ = ∑ x, ((univ.filter fun c => c ∉ A.seen f x).card : ℝ) := by
      simp only [card_filter, Nat.cast_sum]
      rw [sum_comm]
    _ = _ := by
      simp_rw [he]
      rw [sum_sub_distrib, sum_const, nsmul_eq_mul, card_univ, weight,
        Fintype.expect_eq_sum_div_card, sub_mul, div_mul_cancel₀ _ (by positivity), mul_comm]

/-- A prefix labeling repairs a partial suffix cover without any condition
on the vertices outside the suffix target. -/
theorem repair_partial (f : A.V → Q) (T : Finset B.V) :
    (Fintype.card Q : ℝ) * (A.box B).coverFraction (univ ×ˢ T) ≤
      (T.card : ℝ) / Fintype.card B.V + (Fintype.card Q - A.weight f) * B.coverFraction T := by
  obtain ⟨S, hS, hs⟩ := B.coverNumber_spec T
  have h := sum_le_sum (s := univ) (fun c _ => repair_color f c hS)
  rw [sum_add_distrib, ← sum_mul, ← sum_mul, sum_card_fiberwise_eq_card_filter, hs] at h
  have hc : (Fintype.card Q : ℝ) * (A.box B).coverNumber (univ ×ˢ T) ≤
      (Fintype.card A.V : ℝ) * T.card +
      (∑ c : Q, ((univ.filter fun x => c ∉ A.seen f x).card : ℝ)) * B.coverNumber T := by
    simp only [sum_const, card_univ, smul_eq_mul, mem_univ, filter_true] at h
    exact_mod_cast h
  rw [sum_missing] at hc
  unfold coverFraction
  rw [card_box, Nat.cast_mul]
  field_simp
  linarith only [hc]

theorem repair {A B : Factor} {Q : Type} [Fintype Q] [DecidableEq Q] [Nonempty Q] (f : A.V → Q) :
    (Fintype.card Q : ℝ) * (A.box B).frac ≤
      1 + (Fintype.card Q - A.weight f) * B.frac := by
  rw [← coverFraction_univ, ← coverFraction_univ B]
  have h := repair_partial (B := B) f univ
  rw [univ_product_univ, card_univ, div_self (by positivity)] at h
  exact h

end ACPD.Mixed.Factor
