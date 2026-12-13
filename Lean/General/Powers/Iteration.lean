import General.Powers.IterStep

/-!
# Iteration with a linear reserve

For a block of length b write u for its weight and t for its palette
capacity. Maintain the inequality u ≥ a b + α t. If the capacity exceeds
w b then the degree bound forces a definite fraction of the palette to be
missing. A reduction saves at least h t per copy in capacity, releasing
enough of the reserve α t to pay the entire weight loss. Thus the capacity
per coordinate decreases geometrically until we can take one final lift
with an arbitrary sufficiently large exponent.
-/

noncomputable section
namespace ACPD.General.Labels
open Filter
open scoped Classical Topology

variable {V F : Type} [Field F] [Fintype F] [DecidableEq F] [Fintype V] [Nonempty V]
  {G : SimpleGraph V} {a w α β h : ℝ} {b L : ℕ}

def Target (F : Type) [Field F] [Fintype F] [DecidableEq F] (G : SimpleGraph V)
    (b : ℕ) (a w : ℝ) : Prop :=
  ∃ L : ℕ, 0 < L ∧ ∃ D : Labels V F b L,
    a * b ≤ D.weight G ∧ capacity F L ≤ w * b

omit [Nonempty V] in
private lemma shift_target (l : ℕ)
    (hs : ∀ᶠ k : ℕ in atTop, Target F G (b * Fintype.card F ^ l * Fintype.card F ^ k) a w) :
    ∀ᶠ k : ℕ in atTop, Target F G (b * Fintype.card F ^ k) a w := by
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.mp hs
  filter_upwards [eventually_ge_atTop (l+k₀)] with k hk
  have ht := hk₀ (k-l) (by omega)
  rw [mul_assoc, ← pow_add, Nat.add_sub_of_le (by omega : l ≤ k)] at ht
  exact ht

omit [Nonempty V] in
private lemma reserve_pos (ha : 0 ≤ a) (hα : 0 < α) (hq : 0 < L)
    (D : Labels V F b L) (hr : a * b + α * capacity F L ≤ D.weight G) :
    0 < D.weight G :=
  (add_pos_of_nonneg_of_pos (mul_nonneg ha (Nat.cast_nonneg _))
    (mul_pos hα (capacity_pos F hq))).trans_le hr

omit [Nonempty V] in
/-- Once the size bound holds, one last lift spends only the available reserve. -/
private lemma final_lift (hs : Reduction F G α β h) (ha : 0 ≤ a) (hα : 0 < α) (hh : h < 1)
    (hq : 0 < L) (D : Labels V F b L) (ht : D.weight G < capacity F L)
    (hr : a * b + α * capacity F L ≤ D.weight G)
    (hw : capacity F L ≤ w * b) :
    ∀ᶠ k : ℕ in atTop, Target F G (b * Fintype.card F ^ k) a w := by
  filter_upwards [hs hq D (reserve_pos ha hα hq D hr) ht] with k hk
  obtain ⟨r, hq', E, _, hc, _, hu⟩ := hk
  let J := Fintype.card F ^ k
  have hJ : 0 ≤ (J : ℝ) := Nat.cast_nonneg _
  refine ⟨r, hq', E, ?_, ?_⟩
  · have hcost := mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hα.le hh.le)
      (capacity_pos F hq).le
    have hl : a * b ≤ D.weight G - α * h * capacity F L := by linarith only [hcost, hr]
    rw [Nat.cast_mul, ← mul_assoc, mul_comm]
    exact (mul_le_mul_of_nonneg_left hl hJ).trans hu
  · rw [Nat.cast_mul, ← mul_assoc, mul_comm]
    exact hc.trans (mul_le_mul_of_nonneg_left hw hJ)

/-- After at most n reductions the capacity bound holds, possibly earlier. -/
private lemma iterate (hs : Reduction F G α β h) (ha : 0 ≤ a) (hα : 0 < α)
    (hh : h < 1) (hβ : β ≤ 1) (hw : averageDegree G ≤ (1-β) * w)
    (n : ℕ) (hq : 0 < L) (D : Labels V F b L) (ht : D.weight G < capacity F L)
    (hr : a * b + α * capacity F L ≤ D.weight G)
    (hn : (1-h)^n * capacity F L ≤ w * b) :
    ∀ᶠ k : ℕ in atTop, Target F G (b * Fintype.card F ^ k) a w := by
  induction n generalizing b L with
  | zero =>
    rw [pow_zero, one_mul] at hn
    exact final_lift hs ha hα hh hq D ht hr hn
  | succ n ih =>
    rcases le_or_gt (capacity F L) (w * b) with hsmall | hlarge
    · exact final_lift hs ha hα hh hq D ht hr hsmall
    have hτ : D.weight G / capacity F L ≤ 1 - β := by
      rw [div_le_iff₀ (capacity_pos F hq)]
      calc
        _ ≤ (b : ℝ) * averageDegree G := D.weight_le_degree G
        _ ≤ (b : ℝ) * ((1-β) * w) := mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg _)
        _ = (1-β) * (w * b) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hlarge.le (sub_nonneg.mpr hβ)
    obtain ⟨l, r, hq', E, ht', _, hc, hu⟩ := (hs hq D (reserve_pos ha hα hq D hr) ht).exists
    let J := Fintype.card F ^ l
    have hJ : 0 ≤ (J : ℝ) := Nat.cast_nonneg _
    have hsave := hc hτ
    apply shift_target l
    apply ih hq' E ht'
    · rw [Nat.cast_mul]
      linarith only [mul_le_mul_of_nonneg_left hr hJ,
        mul_le_mul_of_nonneg_left hsave hα.le, hu]
    · rw [pow_succ] at hn
      rw [Nat.cast_mul]
      have hp := pow_nonneg (sub_nonneg.mpr hh.le) n
      linarith only [mul_le_mul_of_nonneg_left hn hJ,
        mul_le_mul_of_nonneg_left hsave hp]

/-- The initial palette may depend on the whole starting block. A sufficiently
small positive price covers its full capacity out of the allowed error. -/
theorem targets (hs : Supply F) (p : V ↪ F) (hμ : 0 < averageDegree G)
    (hb : 0 < b) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ averageDegree G) :
    ∀ᶠ k : ℕ in atTop, Target F G (b * Fintype.card F ^ k)
      (averageDegree G - δ) (averageDegree G + δ) := by
  obtain ⟨C, _, hstep⟩ := step_of_supply G hs
  obtain ⟨L, hq, D, hu, ht⟩ := initial G p b
  have hcap := capacity_pos F hq
  let α := δ * b / capacity F L
  let β := δ / (averageDegree G + δ)
  have hα : 0 < α := by unfold α; positivity
  have hβ : 0 < β := by unfold β; positivity
  have hβ' : β ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  obtain ⟨h, hh, hh', hred⟩ := reduction_of_step hstep hα hβ hβ'
  have hw : averageDegree G ≤ (1-β) * (averageDegree G + δ) := by
    unfold β
    rw [sub_mul, one_mul, div_mul_cancel₀ _ (by positivity)]
    linarith
  have hr : (averageDegree G - δ) * b + α * capacity F L ≤ D.weight G := by
    unfold α
    rw [hu, div_mul_cancel₀ _ hcap.ne']
    exact le_of_eq (by ring)
  have he := tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr hh'.le)
    (sub_lt_self (1:ℝ) hh)
  obtain ⟨n, hn⟩ := (he.eventually (gt_mem_nhds
    (show 0 < (averageDegree G + δ) * b / capacity F L by positivity))).exists
  exact iterate hred (sub_nonneg.mpr hδ') hα hh' hβ' hw n hq D ht hr
    ((lt_div_iff₀ hcap).mp hn).le

end ACPD.General.Labels
