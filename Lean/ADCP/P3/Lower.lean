import ADCP.P3.Path

/-!
# A weighted lower bound for domination in powers of the path

A vertex of degree `d` receives weight `2m - (d + 2)`, where `m = 2 + 4n/3`.
The average weight is `m`. Degrees change by at most one along an edge, so a
closed neighborhood of size `k` has weight at most `k(2m-k) ≤ m²`. This yields
a finite-dimensional bound without a concentration estimate.
-/

noncomputable section
open Filter Finset

namespace ADCP
namespace Lower

variable {n : ℕ}

/-- Positions occupied by a given letter. -/
def positions (x : Word n) (a : Fin 3) : Finset (Fin n) :=
  univ.filter fun i => x i = a

/-- The three letters occur equally often over all words. -/
theorem sum_middle (n : ℕ) :
    3 * (∑ x : Word n, (positions x 1).card) = 3 ^ n * n := by
  have hs (a : Fin 3) :
      (∑ x : Word n, (positions x 1).card) = ∑ x : Word n, (positions x a).card := by
    apply Fintype.sum_equiv ((Equiv.refl (Fin n)).arrowCongr (Equiv.swap 1 a))
    intro x
    simp [positions, Equiv.arrowCongr_apply, Equiv.swap_apply_eq_iff]
  have hx (x : Word n) : (∑ a : Fin 3, (positions x a).card) = n := by
    simpa [positions] using sum_card_fiberwise_eq_card_filter univ univ x
  calc
    _ = ∑ _a : Fin 3, ∑ x : Word n, (positions x 1).card := by simp
    _ = ∑ a : Fin 3, ∑ x : Word n, (positions x a).card :=
      sum_congr rfl fun a _ => hs a
    _ = _ := by rw [sum_comm]; simp [hx]

open scoped Classical in
/-- Closed neighborhood of a center. -/
def ball (y : Word n) : Finset (Word n) := univ.filter fun x => Touch x y

@[simp] theorem mem_ball {x y : Word n} : x ∈ ball y ↔ Touch x y := by
  simp [ball]

theorem card_ball_le (y : Word n) : (ball y).card ≤ n + (positions y 1).card + 1 := by
  let f (i : Fin n) := Function.update y i (if y i = 1 then 0 else 1)
  let g (i : Fin n) := Function.update y i 2
  have hsub : ball y ⊆ insert y (univ.image f ∪ (positions y 1).image g) := by
    intro x hx
    rcases mem_ball.mp hx with rfl | ⟨i, hi, he⟩
    · exact mem_insert_self _ _
    have hup : Function.update y i (x i) = x := by
      funext j
      by_cases hj : j = i
      · subst j; exact Function.update_self _ _ _
      · exact (Function.update_of_ne hj _ _).trans (he j hj).symm
    apply mem_insert_of_mem
    apply mem_union.mpr
    by_cases hy : y i = 1
    · have hx' : x i = 0 ∨ x i = 2 := by
        have hne : x i ≠ 1 := fun h => hi.mp h hy
        omega
      rcases hx' with h | h
      · exact Or.inl (mem_image.mpr ⟨i, mem_univ i, by simpa [f, hy, h] using hup⟩)
      · exact Or.inr (mem_image.mpr ⟨i, by simp [positions, hy], by simpa [g, h] using hup⟩)
    · exact Or.inl (mem_image.mpr ⟨i, mem_univ i, by simpa [f, hy, hi.mpr hy] using hup⟩)
  refine (card_le_card hsub).trans ((card_insert_le _ _).trans ?_)
  exact Nat.add_le_add_right ((card_union_le _ _).trans (Nat.add_le_add
    (card_image_le.trans (by simp)) card_image_le)) 1

theorem middle_le_of_touch {x y : Word n} (h : Touch x y) :
    (positions y 1).card ≤ (positions x 1).card + 1 := by
  rcases h with rfl | ⟨i, _, he⟩
  · exact Nat.le_succ _
  have hsub : positions y 1 ⊆ insert i (positions x 1) := by
    intro j hj
    by_cases hji : j = i
    · exact hji ▸ mem_insert_self _ _
    · apply mem_insert_of_mem
      simpa [positions, he j hji] using hj
  exact (card_le_card hsub).trans (card_insert_le _ _)

/-- The mean degree plus two. -/
def scale (n : ℕ) : ℝ := 2 + 4 * n / 3

def weight (x : Word n) : ℝ := 2 * scale n - (n + ((positions x 1).card : ℝ) + 2)

theorem weight_nonneg (x : Word n) : 0 ≤ weight x := by
  have h : ((positions x 1).card : ℝ) ≤ n := by
    exact_mod_cast (show (positions x 1).card ≤ n by simpa using card_le_univ (positions x 1))
  unfold weight scale
  linarith [Nat.cast_nonneg (α := ℝ) n]

theorem sum_weight (n : ℕ) :
    (∑ x : Word n, weight x) = (3 : ℝ) ^ n * scale n := by
  have h : (3 : ℝ) * (∑ x : Word n, ((positions x 1).card : ℝ)) = 3 ^ n * n := by
    exact_mod_cast sum_middle n
  simp only [weight, sum_sub_distrib, sum_add_distrib, sum_const, nsmul_eq_mul,
    card_univ, card_word, Nat.cast_pow, Nat.cast_ofNat, scale]
  linarith

theorem ball_weight_le (y : Word n) :
    (∑ x ∈ ball y, weight x) ≤ scale n ^ 2 := by
  have h (x : Word n) (hx : x ∈ ball y) : weight x ≤ 2 * scale n - (ball y).card := by
    unfold weight
    apply sub_le_sub_left
    have hc := card_ball_le y
    have hm := middle_le_of_touch (mem_ball.mp hx)
    exact_mod_cast (show (ball y).card ≤ n + (positions x 1).card + 2 by omega)
  refine (sum_le_card_nsmul _ _ _ h).trans ?_
  rw [nsmul_eq_mul]
  nlinarith [sq_nonneg (scale n - (ball y).card)]

theorem cover_weight_le {S : Finset (Word n)} (hS : Dominates S) :
    (∑ x : Word n, weight x) ≤ (S.card : ℝ) * scale n ^ 2 := by
  classical
  calc
    _ ≤ ∑ x : Word n, ∑ y ∈ S, if x ∈ ball y then weight x else 0 := by
      apply sum_le_sum
      intro x _
      obtain ⟨y, hy, hxy⟩ := hS x
      have hnon (z : Word n) (_ : z ∈ S) : 0 ≤ if x ∈ ball z then weight x else 0 :=
        ite_nonneg (weight_nonneg x) le_rfl
      simpa [hxy] using single_le_sum hnon hy
    _ = ∑ y ∈ S, ∑ x ∈ ball y, weight x := by
      rw [sum_comm]
      simp [← sum_filter, ball]
    _ ≤ _ := by
      simpa only [nsmul_eq_mul] using
        sum_le_card_nsmul S (fun y => ∑ x ∈ ball y, weight x)
          (scale n ^ 2) (fun y _ => ball_weight_le y)

end Lower

/-- A lower bound valid in every dimension, including dimension zero. -/
theorem gamma_lower (n : ℕ) :
    (3 : ℝ) ^ n / (2 + 4 * n / 3) ≤ gamma n := by
  obtain ⟨S, hS, hcard⟩ := gamma_spec n
  have h := Lower.cover_weight_le hS
  rw [Lower.sum_weight, hcard, sq, ← mul_assoc] at h
  have hm : 0 < Lower.scale n := by unfold Lower.scale; positivity
  exact (div_le_iff₀ hm).mpr (le_of_mul_le_mul_right h hm)

/-- The normalized domination number is at most `1/(2+4n/3)` below one. -/
theorem density_lower_bound (n : ℕ) :
    1 - 1 / (2 + 4 * (n : ℝ) / 3) ≤ density n := by
  unfold density
  calc
    _ = (1 + (4 : ℝ) * n / 3) * (3 ^ n / (2 + 4 * n / 3)) / 3 ^ n := by
      have hm : (2 : ℝ) + 4 * n / 3 ≠ 0 := by positivity
      field_simp
      ring
    _ ≤ _ := by gcongr; exact gamma_lower n

theorem density_lower (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, 1 - ε ≤ density n := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (1 / ε))]
    with n hn
  refine (sub_le_sub_left ?_ 1).trans (density_lower_bound n)
  apply (div_le_iff₀ (by positivity)).mpr
  have h : 1 / ε ≤ 2 + 4 * (n : ℝ) / 3 := by
    change 1 / ε ≤ (n : ℝ) at hn
    linarith [Nat.cast_nonneg (α := ℝ) n]
  rw [mul_comm]
  exact (div_le_iff₀ hε).mp h

end ADCP
