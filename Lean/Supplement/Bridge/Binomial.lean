import Mathlib

/-!
# Cost averaged over the numbers of clique positions

A binomial average lets us estimate the reciprocal of one plus the
number of clique positions directly.
-/

noncomputable section
namespace ACPD.Mixed.Bridge
open Finset

def avg (n : ℕ) (f : ℕ → ℝ) : ℝ :=
  (∑ i ∈ range (n+1), (n.choose i : ℝ) * f i) / 2^n

theorem avg_zero (f : ℕ → ℝ) : avg 0 f = f 0 := by simp [avg]

theorem avg_succ (n : ℕ) (f : ℕ → ℝ) :
    avg (n+1) f = (avg n f + avg n (fun i => f (i+1)))/2 := by
  have ht := Finset.sum_choose_succ_mul (fun i _ => f i) n
  unfold avg
  rw [ht, pow_succ, ← add_div, div_div]

theorem avg_linear (n : ℕ) (a b : ℝ) (f g : ℕ → ℝ) :
    avg n (fun i => a*f i + b*g i) = a * avg n f + b * avg n g := by
  unfold avg
  simp only [mul_add, mul_left_comm _ a, mul_left_comm _ b, sum_add_distrib,
    ← mul_sum, add_div, mul_div_assoc]

theorem avg_half (n : ℕ) : avg n (fun i => (1/2:ℝ)^i) = (3/4:ℝ)^n := by
  induction n with
  | zero => rw [avg_zero, pow_zero, pow_zero]
  | succ n ih =>
    have h : avg n (fun i => (1/2:ℝ)^(i+1)) = avg n (fun i => (1/2:ℝ)^i) * (1/2) := by
      unfold avg
      simp only [pow_succ, ← mul_assoc, ← sum_mul]
      ring
    rw [avg_succ, h, ih, pow_succ]
    ring

theorem avg_reciprocal (n : ℕ) :
    avg n (fun i => 1/((i:ℝ)+1)) ≤ 2/((n:ℝ)+1) := by
  have pair (i : ℕ) : ((n:ℝ)+1) * ((n.choose i : ℝ) * (1/((i:ℝ)+1))) =
      ((n+1).choose (i+1) : ℝ) := by
    have h : ((n:ℝ)+1) * n.choose i = ((n+1).choose (i+1) : ℝ) * (i+1:ℝ) := by
      exact_mod_cast Nat.add_one_mul_choose_eq n i
    rw [← mul_assoc, h]
    field_simp
  have ht : (∑ i ∈ range (n+1), ((n+1).choose (i+1) : ℝ)) + 1 = 2^(n+1) := by
    have h := Nat.sum_range_choose (n+1)
    rw [sum_range_succ', Nat.choose_zero_right] at h
    exact_mod_cast h
  unfold avg
  rw [div_le_div_iff₀ (by positivity) (by positivity), mul_comm _ ((n:ℝ)+1), mul_sum]
  simp_rw [pair]
  rw [pow_succ] at ht
  linarith

end ACPD.Mixed.Bridge
