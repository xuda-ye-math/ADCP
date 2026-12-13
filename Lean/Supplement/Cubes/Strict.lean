import Supplement.Cubes.Double
import Supplement.Cubes.Six

/-!
# Strict increase of the binary domination numbers

Doubling from dimension zero gives the Hamming lengths. If comparison
with the next sphere bound is inconclusive, start in dimension six,
double, and leave one additional coordinate free at each step.
-/

noncomputable section
namespace ADCP.Mixed
namespace Cube

theorem hamming (r : ℕ) : (2 : ℝ)^r * g (2^r - 1) ≤ 1 := by
  induction r with
  | zero =>
    rw [pow_zero, one_mul]
    exact Factor.frac_le_one _
  | succ r ih =>
    have he : 2^(r+1) - 1 = 2 * (2^r - 1) + 1 := by
      have : 0 < 2^r := pow_pos (by decide) r
      rw [pow_succ]
      omega
    rw [he, pow_succ, mul_assoc]
    exact (mul_le_mul_of_nonneg_left (doubled _) (by positivity)).trans ih

theorem before_hamming (r : ℕ) (hr : 2 ≤ r) :
    (2 : ℝ)^r * g (2^(r+1) - 2) < 1 := by
  induction r, hr using Nat.le_induction with
  | base => norm_num; exact six
  | succ r hr ih =>
    have he : 2 * (2^(r+1) - 2) + 1 ≤ 2^(r+1+1) - 2 := by
      have : 2 ≤ 2^(r+1) := by
        rw [pow_succ]
        have : 0 < 2^r := by positivity
        omega
      rw [pow_succ _ (r+1)]
      omega
    rw [pow_succ (2:ℝ) r, mul_assoc]
    apply lt_of_le_of_lt _ ih
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact (mul_le_mul_of_nonneg_left (decreasing he) (by norm_num)).trans (doubled _)

theorem below_next (n : ℕ) (hn : 3 ≤ n) : ((n:ℝ)+2) * g n < 2 := by
  let r := Nat.log 2 (n+1)
  have hr : 2 ≤ r := Nat.le_log_of_pow_le (by decide) (by norm_num; omega)
  have lo : 2^r ≤ n+1 := Nat.pow_log_le_self _ (by omega)
  have hi : n+2 ≤ 2^(r+1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (n+1)
  rcases hi.eq_or_lt with h | h
  · have h' : (n : ℝ) + 2 = 2^(r+1) := by exact_mod_cast h
    have he : 2^(r+1)-2 = n := by omega
    have hg := before_hamming r hr
    rw [he] at hg
    rw [h', pow_succ]
    linarith
  have h' : (n:ℝ) + 2 < 2^(r+1) := by exact_mod_cast h
  have hmono : g n ≤ g (2^r - 1) := decreasing (by omega)
  calc
    _ ≤ (n+2:ℝ) * g (2^r-1) := mul_le_mul_of_nonneg_left hmono (by positivity)
    _ < 2 := by
      have hb := mul_le_mul_of_nonneg_left (hamming r) (by positivity : 0 ≤ (n:ℝ)+2)
      rw [pow_succ] at h'
      apply lt_of_mul_lt_mul_left _ (by positivity : 0 ≤ (2:ℝ)^r)
      linarith

end Cube

/-- The domination number increases strictly from each cube of dimension
at least three to the next. -/
theorem strict_cube (n : ℕ) (h : 3 ≤ n) :
    dominationNumber (boxPower (⊤ : SimpleGraph (Fin 2)) n) <
      dominationNumber (boxPower (⊤ : SimpleGraph (Fin 2)) (n+1)) := by
  have hs := Cube.sphere_bound (n+1)
  rw [Nat.cast_add, Nat.cast_one] at hs
  have hg : Cube.g n < 2 * Cube.g (n+1) := by
    apply lt_of_mul_lt_mul_left _ (by positivity : 0 ≤ (n:ℝ)+2)
    linarith [Cube.below_next n h]
  rw [Cube.g_formula, Cube.g_formula, pow_succ] at hg
  field_simp at hg
  exact_mod_cast hg

end ADCP.Mixed
