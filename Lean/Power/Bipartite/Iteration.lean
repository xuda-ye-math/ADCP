import Power.Foundation.Basic

/-!
# Squaring the fraction of missing colors

In a direct recursion on the graph, every edge flips the block parity.
The mean number of distinct colors can be as large as the total number
of colors. Adding one unused color after each lift ensures a strictly
positive deficit, at a relative cost tending to zero with the block count.
-/

noncomputable section
namespace ACPD.Power
open Filter Finset
open scoped BigOperators Topology Classical

variable {V : Type} [Fintype V] {b q : ℕ} {G : SimpleGraph V} {ε r : ℝ}

/-- The two estimates required from the finite rule. -/
def LiftStep (G : SimpleGraph V) : Prop :=
  ∀ {b q : ℕ}, 0 < q → ∀ F : Vec V b → Fin q,
    0 < meanU G F → meanU G F < (q : ℝ) →
    ∀ ε : ℝ, 0 < ε →
    ∀ᶠ k : ℕ in atTop, ∃ s : ℕ, 0 < s ∧ ∃ Y : Vec V (2^k * b) → Fin s,
      (s : ℝ) / ((2^k : ℕ) * (q : ℝ)) - 1 / (1 + (1 - meanU G F / q)) ≤ ε ∧
      (meanU G F / q) * ((2^k : ℕ) * (q : ℝ)) - meanU G Y ≤
        ε * ((2^k : ℕ) * (q : ℝ))

def Ready (G : SimpleGraph V) (b : ℕ) (ε r : ℝ) : Prop :=
  ∃ q : ℕ, 0 < q ∧ ∃ F : Vec V b → Fin q, 0 < meanU G F ∧
    meanU G F < (q : ℝ) ∧ (averageDegree G - ε) * b < meanU G F ∧
    (1-r) * q < meanU G F

def pad (F : Vec V b → Fin q) : Vec V b → Fin (q+1) := fun x => (F x).castSucc

theorem meanU_pad (G : SimpleGraph V) (F : Vec V b → Fin q) :
    meanU G (pad F) = meanU G F := by
  unfold meanU
  apply expect_congr rfl
  intro x _
  have h : available G (pad F) x = (available G F x).image Fin.castSucc := by
    rw [available, available, image_image]
    rfl
  rw [h, card_image_of_injective _ (Fin.castSucc_injective _)]

variable [Nonempty V]

theorem meanU_le_colors (G : SimpleGraph V) (F : Vec V b → Fin q) :
    meanU G F ≤ (q : ℝ) := by
  refine le_trans ?_ (Fintype.expect_const (ι := Vec V b) (q : ℝ)).le
  exact expect_le_expect fun x _ => Nat.cast_le.mpr
    ((card_le_univ (available G F x)).trans_eq (Fintype.card_fin q))

theorem meanU_pad_lt (G : SimpleGraph V) (F : Vec V b → Fin q) :
    meanU G (pad F) < ((q+1 : ℕ) : ℝ) := by
  rw [meanU_pad, Nat.cast_add, Nat.cast_one]
  linarith [meanU_le_colors G F]

/-- Choose a single tolerance before seeing the number of blocks. -/
private lemma room {x a r : ℝ} (hx : 0 < x) (hx' : x < 1)
    (ha : a < x) (hr : 1 - r < x) :
    ∃ η : ℝ, 0 < η ∧ 0 < x-η ∧ a < x-η ∧
      (1-r^2) * (1 / (1 + (1-x)) + 2*η) < x-η := by
  have hs : (1-r^2) * (1 / (1 + (1-x))) < x := by
    rw [← mul_div_assoc, mul_one, div_lt_iff₀ (by linarith)]
    nlinarith [sq_lt_sq' (by linarith : -r < 1-x) (by linarith : 1-x < r)]
  obtain ⟨η, hη, hh⟩ := exists_between (lt_min hx
    (lt_min (sub_pos.mpr ha) (show 0 < (x-(1-r^2) * (1 / (1 + (1-x)))) / 3 by linarith)))
  obtain ⟨hy, hy', ht⟩ := (lt_min_iff.mp hh).imp_right lt_min_iff.mp
  refine ⟨η, hη, by linarith, by linarith, ?_⟩
  linarith only [ht, mul_nonneg (sq_nonneg r) hη.le]

/-- One extra label is affordable after the dyadic block count is large. -/
private lemma large_count (q : ℕ) (hq : 0 < q) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ k : ℕ in atTop, 1 ≤ η * (((2^k : ℕ) : ℝ) * q) := by
  have hh : Tendsto (fun k : ℕ => ((2^k : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_pow_atTop_atTop_of_one_lt
      (show (1 : ℕ) < 2 by decide))
  filter_upwards [hh.eventually (eventually_ge_atTop (1 / (η * q)))] with k hk
  have h : 1 / (η * (q : ℝ)) ≤ ((2^k : ℕ) : ℝ) := hk
  linarith only [(div_le_iff₀ (by positivity : 0 < η * (q : ℝ))).mp h]

theorem ready_step (hs : LiftStep G) (hr : 0 < r) (hr' : r < 1)
    (h : Ready G b ε r) : ∀ᶠ k : ℕ in atTop, Ready G (b * 2^k) ε (r^2) := by
  obtain ⟨q, hq, F, hu, hu', ha, hd⟩ := h
  let x := meanU G F / q
  let a := (averageDegree G - ε) * b / q
  have hqr : 0 < (q : ℝ) := by positivity
  have hx : 0 < x := div_pos hu hqr
  have hx' : x < 1 := (div_lt_one hqr).mpr hu'
  have hax : a < x := (div_lt_div_iff_of_pos_right hqr).mpr ha
  have hrx : 1-r < x := (lt_div_iff₀ hqr).mpr hd
  obtain ⟨η, hη, hpos, hrate, hnew⟩ := room hx hx' hax hrx
  filter_upwards [hs hq F hu hu' η hη, large_count q hq hη] with k hk hb
  obtain ⟨s, _, Y, hcount, hseen⟩ := hk
  let J : ℝ := ((2^k : ℕ) : ℝ)
  let D : ℝ := J * q
  have hD : 0 < D := by unfold D J; positivity
  have hU : (x-η) * D ≤ meanU G Y := by
    change x * D - meanU G Y ≤ η * D at hseen
    linarith
  have hQ : ((s+1 : ℕ) : ℝ) ≤ (1 / (1+(1-x)) + 2*η) * D := by
    change (s : ℝ) / D - 1 / (1+(1-x)) ≤ η at hcount
    change 1 ≤ η * D at hb
    rw [Nat.cast_succ]
    linarith only [hb, (div_le_iff₀ hD).mp (sub_le_iff_le_add.mp hcount)]
  rw [Nat.mul_comm b]
  refine ⟨s+1, by omega, pad Y, ?_, meanU_pad_lt G Y, ?_, ?_⟩
  · rw [meanU_pad]
    exact (mul_pos hpos hD).trans_le hU
  · rw [meanU_pad]
    have hscale : (averageDegree G - ε) * ((2^k * b : ℕ) : ℝ) = a * D := by
      unfold a D J
      rw [Nat.cast_mul]
      field_simp
    rw [hscale]
    exact (mul_lt_mul_of_pos_right hrate hD).trans_le hU
  · rw [meanU_pad]
    have hn : 0 ≤ 1-r^2 := by nlinarith
    refine (mul_le_mul_of_nonneg_left hQ hn).trans_lt ?_
    rw [← mul_assoc]
    exact (mul_lt_mul_of_pos_right hnew hD).trans_le hU

/-- Keep each previous choice fixed and vary the exponent of the final lift. -/
theorem ready_iterate (hs : LiftStep G) (hr : 0 < r) (hr' : r < 1)
    (h : Ready G b ε r) (j : ℕ) :
    ∀ᶠ k : ℕ in atTop, Ready G (b * 2^k) ε (r ^ (2 ^ (j+1) : ℕ)) := by
  induction j with
  | zero => simpa using ready_step hs hr hr' h
  | succ j ih =>
    obtain ⟨k₀, hk₀⟩ := ih.exists
    obtain ⟨m, hm⟩ := eventually_atTop.mp
      (ready_step hs (by positivity) (pow_lt_one₀ hr.le hr' (by positivity)) hk₀)
    filter_upwards [eventually_ge_atTop (k₀ + m)] with k hk
    have h' := hm (k - k₀) (by omega)
    rw [mul_assoc, ← pow_add, Nat.add_sub_of_le (by omega : k₀ ≤ k),
      ← pow_mul, ← pow_succ] at h'
    exact h'

end ACPD.Power
