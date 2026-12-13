import Supplement.Bridge.Clique
import Supplement.Bridge.Lower
import Supplement.Bridge.Path.Upper

/-!
# An additive estimate uniform in both parameters

Subtract the contribution of the path power before taking limits.
The comparison then has errors tending to zero even when the
subtracted quantity is unbounded.
-/

noncomputable section
namespace ACPD.Mixed.Bridge
open Factor

theorem lower_simple (m n : ℕ) (hm : 3 ≤ m) (hn : 1 ≤ n) :
    1 - 2/(n:ℝ) - 8*(3/4:ℝ)^n ≤ centered m n := by
  have : NeZero m := ⟨by omega⟩
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  have ht := scale_pos m n
  apply le_trans _ (lower m n hm)
  have h₁ : 1 - 2/(n:ℝ) ≤ scale m n / (scale m n + m) := by
    rw [le_div_iff₀ (by positivity)]
    field_simp
    unfold scale
    nlinarith
  have h₂ : scale m n / (scale m n + m) ≤ 1 :=
    (div_le_one (by positivity)).mpr (by simp)
  rw [mul_sub, mul_one]
  exact sub_le_sub h₁ (mul_le_of_le_one_left (by positivity) h₂)

private lemma normalize {m n t a b x y : ℝ} (hm : 1 < m) (hn : 0 ≤ n)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ht' : 2*t ≤ (m+1)*(n+1)) (ht'' : t ≤ (n+1)*m) :
    t * (a/(m-1)*(2/(n+1)) + b/m*x + 2*n/m*y) ≤
      a*(1+2/(m-1)) + b*((n+1)*x) + 2*((n^2+n)*y) := by
  have h₁ : t * (a/(m-1)*(2/(n+1))) ≤ a*(1+2/(m-1)) := by
    have hp : 0 < m-1 := by linarith
    have h := mul_le_mul_of_nonneg_left ht' ha
    field_simp
    linarith
  have h₂ : t * (b/m*x) ≤ b*((n+1)*x) := by
    have h := mul_le_mul_of_nonneg_left ht'' (show 0 ≤ b*x by positivity)
    field_simp
    linarith
  have h₃ : t * (2*n/m*y) ≤ 2*((n^2+n)*y) := by
    have h := mul_le_mul_of_nonneg_left ht'' (show 0 ≤ n*y by positivity)
    field_simp
    linarith
  rw [mul_add, mul_add]
  exact add_le_add (add_le_add h₁ h₂) h₃

theorem upper_simple {ε : ℝ} (he : 0 < ε) :
    ∃ B : ℝ, ∀ m n : ℕ, 2 ≤ m →
      centered m n ≤
        (1+ε)^2 * (1+2/((m:ℝ)-1)) + B*((n+1:ℝ)*(3/4:ℝ)^n) +
          2*(((n:ℝ)^2+n)*(1/2:ℝ)^n) := by
  obtain ⟨B,hB,h⟩ := clique_cost he
  refine ⟨B, ?_⟩
  intro m n hm
  have : NeZero m := ⟨by omega⟩
  have hm' : (1:ℝ) < m := by exact_mod_cast hm
  have ht := scale_pos m n
  rw [centered_eq]
  apply le_trans _ (normalize (t := scale m n) hm' (Nat.cast_nonneg n) (sq_nonneg _) hB
    (by positivity) (by positivity) (by unfold scale; linarith)
    (by unfold scale; nlinarith))
  apply mul_le_mul_of_nonneg_left _ ht.le
  have hp := div_le_div_of_nonneg_right (path_upper m hm n) (show (0:ℝ) ≤ 2^n by positivity)
  rw [add_div, div_div, mul_comm (2*(n:ℝ)+1)] at hp
  rw [div_pow (1:ℝ) 2 n, one_pow, mul_one_div]
  linarith only [h m hm n, hp]

end ACPD.Mixed.Bridge
