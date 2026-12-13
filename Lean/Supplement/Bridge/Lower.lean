import Supplement.Bridge.Weight

/-!
# Two disjoint groups of centers

Centers within one step of the path power project to a cover of that
power. All the targets with at least three clique letters require the
remaining centers.
-/

noncomputable section
namespace ADCP.Mixed.Bridge
open Factor Finset
open scoped Classical BigOperators

variable {m n : ℕ} [NeZero m]

def back : Letter m → Fin m
  | .inl _ => 0
  | .inr i => i

private lemma back_letter (i : Fin m) {y : Letter m} (h : (joined m).Adj (.inr i) y) :
    i = back y ∨ (SimpleGraph.pathGraph m).Adj i (back y) := by
  cases y with
  | inl j => exact .inl (Fin.ext h.1)
  | inr j => exact .inr h

def onPath (x : Fin n → Fin m) : Tuple m n := fun i => .inr (x i)

private lemma back_word (x : Fin n → Fin m) (y : Tuple m n)
    (h : onPath x = y ∨ Power.Adj (joined m) (onPath x) y) :
    x = back ∘ y ∨ Power.Adj (SimpleGraph.pathGraph m) x (back ∘ y) := by
  rcases h with rfl | ⟨i,hi,hj⟩
  · exact .inl rfl
  have he (j) (hji : j ≠ i) : x j = (back ∘ y) j :=
    congrArg back (hj j hji)
  rcases back_letter (x i) hi with heq | hadj
  · exact .inl (funext fun j => if h : j = i then h ▸ heq else he j h)
  exact .inr ⟨i,hadj,he⟩

private theorem near_cover {S : Finset (Tuple m n)}
    (hS : IsDominatingSet (words (letterGraph m) n).G S) :
    dominationNumber (words (path m) n).G ≤ (S.filter fun y => 1/2 ≤ weight y).card := by
  let T := S.filter fun y => 1/2 ≤ weight y
  let C := T.image fun y => back ∘ y
  have hc : IsDominatingSet (words (path m) n).G C := by
    apply isDominatingSet_iff.mpr
    intro x
    obtain ⟨y,hy,h⟩ := isDominatingSet_iff.mp hS (onPath x)
    have hw := weight_close (x := onPath x) (y := y) h
    have hx : weight (onPath x) = 1 := by simp [weight, onPath, score]
    have ht : y ∈ T := mem_filter.mpr ⟨hy,by linarith⟩
    exact ⟨_,mem_image.mpr ⟨y,ht,rfl⟩,back_word x y h⟩
  exact (dominationNumber_le hc).trans card_image_le

theorem split_lower (m : ℕ) [NeZero m] (n : ℕ) :
    dominationNumber (words (path m) n).G +
      (words (letterGraph m) n).coverNumber (far m n) ≤
      dominationNumber (words (letterGraph m) n).G := by
  obtain ⟨S,hS,hs⟩ := dominationNumber_spec (words (letterGraph m) n).G
  have hf : (words (letterGraph m) n).Covers (far m n)
      (S.filter fun y => ¬ 1/2 ≤ weight y) := by
    intro x hx
    obtain ⟨y,hy,h⟩ := isDominatingSet_iff.mp hS x
    have hw := weight_close (x := y) (y := x) (h.imp Eq.symm SimpleGraph.Adj.symm)
    have hx' := (mem_filter.mp hx).2
    refine ⟨y,mem_filter.mpr ⟨hy,?_⟩,h⟩
    linarith
  exact (Nat.add_le_add (near_cover hS) (coverNumber_le hf)).trans
    ((card_filter_add_card_filter_not _).trans hs).le

theorem split_fraction (m : ℕ) [NeZero m] (n : ℕ) :
    (words (path m) n).frac / 2^n +
      (words (letterGraph m) n).coverFraction (far m n) ≤ (words (letterGraph m) n).frac := by
  have hc : Fintype.card (words (letterGraph m) n).V =
      Fintype.card (words (path m) n).V * 2^n := by
    rw [words_card, letter_order, words_card, path_order, mul_comm 2 m, mul_pow]
  rw [frac, frac, coverFraction, hc, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
    div_div, ← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast split_lower m n

def scale (m n : ℕ) : ℝ := 1 + (n:ℝ) * (((m:ℝ)+1)/2)

theorem scale_pos (m n : ℕ) : 0 < scale m n := by
  unfold scale
  positivity

def centered (m n : ℕ) : ℝ :=
  normalizedDominationDensity (joined m) n - scale m n / (2^n * (2*(n:ℝ)+1))

theorem centered_eq (m : ℕ) [NeZero m] (n : ℕ) :
    centered m n = scale m n * ((words (letterGraph m) n).frac - 1/(2^n * (2*(n:ℝ)+1))) := by
  rw [centered, words_normalized (letterGraph m) n, mean_eq, mul_sub, mul_one_div]
  rfl

/-- A finite additive lower bound, uniform in the size of the clique. -/
theorem lower (m : ℕ) [NeZero m] (n : ℕ) (hm : 3 ≤ m) :
    scale m n / (scale m n + m) * (1 - 8 * (3/4:ℝ)^n) ≤ centered m n := by
  let H := words (letterGraph m) n
  have hs := scale_pos m n
  have hfar : 1 - 8 * (3/4:ℝ)^n ≤ (scale m n + m) * H.coverFraction (far m n) := by
    have hl := lower_partial H (far m n) (D := (m:ℝ)) (by positivity)
      (fun x _ y => words_deg_diff (by positivity) (degree_le m hm) x y)
    have hm' : 1 + H.mean = scale m n := by
      rw [show H = words (letterGraph m) n from rfl, words_mean, mean_eq]
      rfl
    rw [hm'] at hl
    exact le_trans (by
      have he := far_fraction m n
      linarith only [he,sq_nonneg (((far m n).card:ℝ) / Fintype.card H.V - 1)]) hl
  have hpath : 1/(2^n * (2*(n:ℝ)+1)) ≤ (words (path m) n).frac / 2^n := by
    have hp := path_lower m n
    field_simp
    linarith
  rw [centered_eq, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  calc
    _ ≤ scale m n * ((scale m n + m) * H.coverFraction (far m n)) :=
      mul_le_mul_of_nonneg_left hfar hs.le
    _ ≤ _ := by
      rw [mul_comm (scale m n + m) (H.coverFraction _), ← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply mul_le_mul_of_nonneg_left _ hs.le
      dsimp [H]
      linarith only [split_fraction m n, hpath]

end ADCP.Mixed.Bridge
