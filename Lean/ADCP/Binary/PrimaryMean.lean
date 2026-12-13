import ADCP.Binary.First
import ADCP.Foundation.Blocks

/-!
# Expected primary pairs and initial matching vertices

The primary count uses the uniform failure bound separately at each palette
color. For the matching, translation of the zeroth coordinate makes the base
label uniform on regular points. Translation of the recorded label gives
the same uniformity for valid lines. Only single-action marginals of the
sampled table enter these two calculations.
-/

noncomputable section
namespace ADCP.Palette
open Cone Finset ADCP.Geometry
open scoped Classical BigOperators

section Marginal
variable {K H A : Type} {q : ℕ} [Fintype K] [DecidableEq K] [Fintype H] [DecidableEq H]
  [Fintype A] [Nonempty A] (P : A → Finset (Fin q)) {τ : ℝ}
  (hP : ∀ c : Fin q, (𝔼 a : A, if c ∈ P a then (1 : ℝ) else 0) = τ)

include hP in
theorem expect_sampled_false (e : Act K (H × Fin q)) :
    (𝔼 s : K × K × H → A, if sampled K H P s e = false then (1 : ℝ) else 0) = τ := by
  simp only [sampled, blocked, decide_eq_false_iff_not, not_not]
  exact (Blocks.expect_eval (K × K × H) (e.row, e.u, e.v.1)
    (fun a => if e.v.2 ∈ P a then (1 : ℝ) else 0)).trans (hP e.v.2)

include hP in
theorem expect_sampled_true (e : Act K (H × Fin q)) :
    (𝔼 s : K × K × H → A, if sampled K H P s e = true then (1 : ℝ) else 0) = 1 - τ := by
  have h (s : K × K × H → A) :
      (if sampled K H P s e = true then (1 : ℝ) else 0) =
        1 - (if sampled K H P s e = false then 1 else 0) := by
    cases sampled K H P s e <;> simp
  simp_rw [h]
  rw [expect_sub_distrib, Fintype.expect_const, expect_sampled_false P hP e]

end Marginal

private theorem expect_filtered {X Y : Type} [Fintype X] (T : Finset Y)
    (p : X → Y → Prop) [∀ x y, Decidable (p x y)] (t : ℝ)
    (hp : ∀ y, (𝔼 x, if p x y then (1 : ℝ) else 0) = t) :
    (𝔼 x, ((T.filter (p x)).card : ℝ)) = t * T.card := by
  simp only [← sum_boole, expect_sum_comm, hp, sum_const, nsmul_eq_mul, mul_comm t]

section Translation

/-- A family of translations preserving the domain makes the selected fraction
of the domain exactly the fraction of selected labels. -/
private theorem selected_fraction {X W : Type} [AddCommGroup W] [Fintype W] [DecidableEq W]
    (T : Finset X) (g : X → W) (S : Finset W)
    (shift : ∀ z : W, ∃ e : Equiv.Perm X, (∀ x, x ∈ T ↔ e x ∈ T) ∧
      ∀ x ∈ T, g (e x) = g x + z) :
    ((T.filter fun x => g x ∈ S).card : ℝ) =
      ((S.card : ℝ) / Fintype.card W) * T.card := by
  have hs (z : W) : (T.filter fun x => g x + z ∈ S).card =
      (T.filter fun x => g x ∈ S).card := by
    obtain ⟨e, he, hg⟩ := shift z
    refine card_bijective e e.bijective fun x => ?_
    rw [mem_filter, mem_filter, ← he x]
    exact and_congr_right fun hx => by rw [hg x hx]
  have hN : (T.filter fun x => g x ∈ S).card * Fintype.card W = T.card * S.card := by
    calc
      _ = ∑ _z : W, (T.filter fun x => g x ∈ S).card := by simp [mul_comm]
      _ = ∑ z : W, ∑ x ∈ T, if g x + z ∈ S then 1 else 0 := by
        simp only [← card_filter, hs]
      _ = _ := by
        rw [sum_comm]
        refine sum_const_nat fun x _ => ?_
        have h := Equiv.sum_comp (Equiv.addLeft (g x)) (fun z => if z ∈ S then 1 else 0)
        change (∑ z : W, if g x + z ∈ S then 1 else 0) =
          ∑ z : W, if z ∈ S then 1 else 0 at h
        simpa only [← card_filter, filter_mem_eq_inter, univ_inter] using h
  rw [div_mul_eq_mul_div, eq_div_iff (by positivity), mul_comm (S.card : ℝ)]
  exact_mod_cast hN

variable {K W : Type} [Field K] [Fintype K] [DecidableEq K] [AddCommGroup W] [Fintype W]

private def shiftZero (z : W) : Equiv.Perm (Point K W) where
  toFun y := vary y 0 z
  invFun y := vary y 0 (-z)
  left_inv y := by
    refine Point.ext rfl rfl ?_
    funext i
    by_cases h : i = 0 <;> simp [vary, h]
  right_inv y := by
    refine Point.ext rfl rfl ?_
    funext i
    by_cases h : i = 0 <;> simp [vary, h]

/-- On a regular point the omitted coordinate is nonzero, so varying row
zero translates the group label by exactly the amount added. -/
theorem card_points_selected [DecidableEq W] (S : Finset W) :
    (((validPoints : Finset (Point K W)).filter fun y => (base y).w ∈ S).card : ℝ) =
      ((S.card : ℝ) / Fintype.card W) * (validPoints : Finset (Point K W)).card := by
  refine selected_fraction _ (fun y => (base y).w) S fun z => ⟨shiftZero z, ?_, ?_⟩
  · intro y
    rw [mem_validPoints, mem_validPoints]
    rfl
  · intro y hy
    exact base_vary (slope_ne (mem_validPoints.mp hy)).symm z

theorem card_points_unselected [DecidableEq W] (S : Finset W) :
    (((validPoints : Finset (Point K W)).filter fun y => (base y).w ∉ S).card : ℝ) =
      (1 - (S.card : ℝ) / Fintype.card W) * (validPoints : Finset (Point K W)).card := by
  have h := congrArg (Nat.cast : ℕ → ℝ)
    (card_filter_add_card_filter_not (s := (validPoints : Finset (Point K W)))
      (fun y => (base y).w ∈ S))
  rw [Nat.cast_add, card_points_selected] at h
  linarith only [h]

private def shiftLine (z : W) : Equiv.Perm (Line K W) where
  toFun l := {l with w := l.w + z}
  invFun l := {l with w := l.w - z}
  left_inv l := by simp
  right_inv l := by simp

private lemma shiftLine_mem (z : W) {l : Line K W} (hl : l ∈ validLines) :
    shiftLine z l ∈ validLines := by
  obtain ⟨y, i, w, hi, rfl⟩ := mem_validLines.mp hl
  exact mem_validLines.mpr ⟨y, i, w + z, hi, rfl⟩

/-- Every line shape appears with all group labels. -/
theorem card_lines_selected [DecidableEq W] (S : Finset W) :
    (((validLines : Finset (Line K W)).filter fun l => l.w ∈ S).card : ℝ) =
      ((S.card : ℝ) / Fintype.card W) * (validLines : Finset (Line K W)).card := by
  refine selected_fraction _ Line.w S fun z => ⟨shiftLine z, ?_, fun _ _ => rfl⟩
  intro l
  refine ⟨shiftLine_mem z, fun h => ?_⟩
  simpa [shiftLine] using shiftLine_mem (-z) h

theorem card_validPoints_real [CharP K 2] (hm : 4 ≤ Fintype.card K) :
    ((validPoints : Finset (Point K W)).card : ℝ) =
      (1 - 1 / (Fintype.card K : ℝ))^2 * Fintype.card (Point K W) := by
  have h := congrArg (Nat.cast : ℕ → ℝ) (card_validPoints (W := W) hm)
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub (show 1 ≤ Fintype.card K by omega),
    Nat.cast_one] at h
  have hpos : (0 : ℝ) < Fintype.card K := by positivity
  field_simp
  linarith only [h]

end Translation

section Primary
variable {K W : Type} [Fintype K] [Fintype W]

/-- A palette of group labels leaves both field coordinates free. -/
theorem card_palette_colors [DecidableEq W] (S : Finset W) :
    (univ.filter fun c : Color K W => c.w ∈ S).card = (Fintype.card K)^2 * S.card := by
  let e : Color K W ≃ (K × K) × W :=
    ⟨fun c => ((c.c, c.δ), c.w), fun t => ⟨t.1.1, t.1.2, t.2⟩, fun _ => rfl, fun _ => rfl⟩
  rw [sq, ← Fintype.card_prod, ← card_univ, ← card_product]
  exact card_bijective e e.bijective fun c => by simp [e]

variable [Field K] [DecidableEq K] [CharP K 2] [AddCommGroup W]

private theorem good_sources (hm : 4 ≤ Fintype.card K) (c : Color K W) :
    (1 - 3 / (Fintype.card K : ℝ)) * Fintype.card (Point K W) ≤
      ((univ.filter fun y : Point K W => GoodFor y c).card : ℝ) := by
  have bad : ((univ.filter fun y : Point K W => ¬GoodFor y c).card : ℝ) * Fintype.card K ≤
      3 * (Fintype.card (Point K W) : ℝ) := by exact_mod_cast failure_bound hm c
  have partition := congrArg (Nat.cast : ℕ → ℝ)
    (card_filter_add_card_filter_not (s := univ) (fun y : Point K W => GoodFor y c))
  rw [Nat.cast_add, card_univ] at partition
  have hm' : 0 < (Fintype.card K : ℝ) := by positivity
  rw [sub_mul, one_mul, div_mul_eq_mul_div]
  linarith only [partition, (le_div_iff₀ hm').mpr bad]

private theorem good_pairs [DecidableEq W] (S : Finset W) (hm : 4 ≤ Fintype.card K) :
    (1 - 3 / (Fintype.card K : ℝ)) * Fintype.card (Point K W) * (Fintype.card K : ℝ)^2 *
      S.card ≤ ((univ.filter fun p : Point K W × Color K W =>
        GoodFor p.1 p.2 ∧ p.2.w ∈ S).card : ℝ) := by
  let C := univ.filter fun c : Color K W => c.w ∈ S
  have hpair : (univ.filter fun p : Point K W × Color K W =>
      GoodFor p.1 p.2 ∧ p.2.w ∈ S).card =
      ∑ c ∈ C, (univ.filter fun y => GoodFor y c).card := by
    unfold C
    rw [card_filter, Fintype.sum_prod_type_right, sum_filter]
    refine sum_congr rfl fun c _ => ?_
    by_cases hc : c.w ∈ S
    · simp only [hc, and_true, ite_true, card_filter]
    · simp [hc]
  rw [hpair, Nat.cast_sum]
  calc
    _ = ∑ _c ∈ C, (1 - 3 / (Fintype.card K : ℝ)) * Fintype.card (Point K W) := by
      rw [sum_const, nsmul_eq_mul, show C.card = _ from card_palette_colors S]
      push_cast
      ring
    _ ≤ _ := sum_le_sum fun c _ => good_sources hm c

end Primary

section Means
variable {K H A : Type} {q : ℕ} [NeZero q]
  [Field K] [CharP K 2] [Fintype K] [DecidableEq K]
  [AddCommGroup H] [Fintype H] [DecidableEq H] [Fintype A] [Nonempty A]
  (P : A → Finset (Fin q)) (S : Finset (H × Fin q)) {τ : ℝ}
  (hm : 4 ≤ Fintype.card K)
  (hP : ∀ c : Fin q, (𝔼 a : A, if c ∈ P a then (1 : ℝ) else 0) = τ)

include hm hP in
/-- Each valid primary pair survives the single-action test with probability τ. -/
theorem expect_firstSet_ge (hτ : 0 < τ) :
    (𝔼 s : K × K × H → A, ((firstSet S (sampled K H P s)).card : ℝ)) ≥
      (1 - 3 / (Fintype.card K : ℝ)) * τ * Fintype.card (Point K (H × Fin q)) *
        (Fintype.card K : ℝ)^2 * S.card := by
  let T := univ.filter fun p : Point K (H × Fin q) × Color K (H × Fin q) =>
    GoodFor p.1 p.2 ∧ p.2.w ∈ S
  let test := fun s (p : Point K (H × Fin q) × Color K (H × Fin q)) =>
    sampled K H P s (preferred p.1 p.2) = false
  have he (s : K × K × H → A) : firstSet S (sampled K H P s) = T.filter (test s) := by
    ext p
    simp [firstSet, T, test, and_assoc]
  simp_rw [he]
  rw [expect_filtered T test τ (fun p => expect_sampled_false P hP (preferred p.1 p.2))]
  have ht : (1 - 3 / (Fintype.card K : ℝ)) * Fintype.card (Point K (H × Fin q)) *
      (Fintype.card K : ℝ)^2 * S.card ≤ (T.card : ℝ) := good_pairs S hm
  linarith only [mul_le_mul_of_nonneg_left ht hτ.le]

include hm hP in
/-- The active lines use selected labels and a blocked probe. The active
points use the complementary set of base labels. -/
theorem expect_initial_eq :
    (𝔼 s : K × K × H → A, ((initial S (sampled K H P s)).card : ℝ)) =
      (1 - τ) * ((S.card : ℝ) / Fintype.card (H × Fin q)) * ((Fintype.card K : ℝ) - 2) *
        (1 - 1 / (Fintype.card K : ℝ))^2 * Fintype.card (Point K (H × Fin q)) +
      (1 - (S.card : ℝ) / Fintype.card (H × Fin q)) *
        (1 - 1 / (Fintype.card K : ℝ))^2 * Fintype.card (Point K (H × Fin q)) := by
  let Y := (validPoints : Finset (Point K (H × Fin q))).filter fun y => (base y).w ∉ S
  let Z := (validLines : Finset (Line K (H × Fin q))).filter fun l => l.w ∈ S
  let test := fun s (l : Line K (H × Fin q)) => sampled K H P s (probe l) = true
  have he (s : K × K × H → A) :
      initial S (sampled K H P s) = Y.disjSum (Z.filter (test s)) := by
    ext v
    cases v <;> simp [mem_initial, live, Y, Z, test, and_assoc]
  simp_rw [he, card_disjSum, Nat.cast_add]
  rw [expect_add_distrib, Fintype.expect_const,
    expect_filtered Z test (1 - τ) (fun l => expect_sampled_true P hP (probe l))]
  unfold Y Z
  rw [card_points_unselected, card_lines_selected, card_validLines, Nat.cast_mul,
    Nat.cast_sub (show 2 ≤ Fintype.card K by omega), Nat.cast_ofNat, card_validPoints_real hm]
  ring

include hm hP in
theorem expect_initial_ge :
    (𝔼 s : K × K × H → A, ((initial S (sampled K H P s)).card : ℝ)) ≥
      (1 - τ) * ((S.card : ℝ) / Fintype.card (H × Fin q)) * ((Fintype.card K : ℝ) - 2) *
        (1 - 1 / (Fintype.card K : ℝ))^2 * Fintype.card (Point K (H × Fin q)) +
      (1 - (S.card : ℝ) / Fintype.card (H × Fin q)) *
        (1 - 1 / (Fintype.card K : ℝ))^2 * Fintype.card (Point K (H × Fin q)) :=
  (expect_initial_eq P S hm hP).ge

end Means
end ADCP.Palette
