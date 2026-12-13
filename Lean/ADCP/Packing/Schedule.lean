import ADCP.Packing.System

/-!
# Deterministic degree trajectory `D_j` (Section 4)

The trajectory `D_j` decays at most reciprocally as in Section 4, eq. (4.3) (`eq:time`).
The finite bound `target_bounds` uses the explicit denominator `N + 2 k j` (under `2 k ≤ N`),
guaranteeing a fixed contribution from each dyadic interval of offers so we can stop
after `s N` offers with `s` independent of `N` and `B`.
-/
noncomputable section
namespace ADCP.Packing
open Finset

variable {k N B : ℕ} {c : ℝ}

/-- The degree trajectory `D_j` stays positive and obeys the finite reciprocal lower bound
`c N B ≤ (N + 2 k j) D_j` (Section 4, eq. (4.3) (`eq:time`)). -/
theorem target_bounds (hk : 1 ≤ k) (hn : 2*k ≤ N) (hB : 0 < B)
    (hc : 0 < c) (hc' : c ≤ 1) (j : ℕ) :
    let D_j := target k (N*B) (c * B) j
    0 < D_j ∧ D_j ≤ B ∧
      c * N * B ≤ (N + 2*(k:ℝ)*j) * D_j := by
  have hn0 : 0 < N := by omega
  have hn' : 2 * (k:ℝ) ≤ N := by exact_mod_cast hn
  have hk' : 1 ≤ (k:ℝ) := by exact_mod_cast hk
  induction j with
  | zero =>
    simp only [target, Nat.cast_zero, mul_zero, add_zero]
    refine ⟨by positivity, mul_le_of_le_one_left (by positivity) hc', ?_⟩
    exact le_of_eq (by ring)
  | succ j ih =>
    let D_j := target k (N*B) (c * B) j
    obtain ⟨hd,hdl,hdt⟩ : 0 < D_j ∧ D_j ≤ B ∧
        c * N * B ≤ (N + 2*(k:ℝ)*j) * D_j := ih
    let r := ((k:ℝ)-1) * D_j / ((N:ℝ)*B)
    have hr : 0 ≤ r := div_nonneg (mul_nonneg (by linarith) hd.le) (by positivity)
    have hr' : r ≤ 1/2 := by
      apply (div_le_iff₀ (by positivity : 0 < (N:ℝ)*B)).mpr
      nlinarith [mul_le_mul hn' hdl hd.le (Nat.cast_nonneg N)]
    have hpos : 0 < 1-r := by linarith
    have hid : target k (N * B) (c * B) (j+1) = D_j * (1-r) := by
      rw [target, Nat.cast_mul]
      change D_j - ((k:ℝ)-1) * D_j^2 / ((N:ℝ)*B) = _
      unfold r
      ring
    rw [hid]
    refine ⟨mul_pos hd hpos, (mul_le_of_le_one_right hd.le (by linarith)).trans hdl, ?_⟩
    have hcost : r * (c * N * B) ≤ (k:ℝ) * D_j := by
      calc
        _ = ((k:ℝ) - 1) * D_j * c := by unfold r; field_simp
        _ ≤ ((k:ℝ) - 1) * D_j :=
          mul_le_of_le_one_right (mul_nonneg (by linarith) hd.le) hc'
        _ ≤ _ := by linarith
    have haux : (1+2*r) * (c * N * B) ≤ (N + 2*(k:ℝ)*(j+1)) * D_j := by
      linarith
    rw [Nat.cast_succ]
    have hlow := mul_le_mul_of_nonneg_right
      (show 1 ≤ (1+2*r)*(1-r) by nlinarith) (by positivity : 0 ≤ c*N*B)
    linarith only [hlow, mul_le_mul_of_nonneg_right haux hpos.le]

/-- Sum of `D_j / Π` through a dyadic horizon `2^a N`. -/
theorem target_sum (hk : 1 ≤ k) (hn : 2*k ≤ N) (hB : 0 < B)
    (hc : 0 < c) (hc' : c ≤ 1) (a : ℕ) :
    (a:ℝ) * (c / (1+4*k)) ≤
      ∑ j ∈ range (2^a * N), target k (N*B) (c * B) j / ((N:ℝ)*B) := by
  have hn0 : 0 < N := by omega
  have hd := target_bounds hk hn hB hc hc'
  induction a with
  | zero =>
    rw [Nat.cast_zero, zero_mul]
    exact sum_nonneg fun j _ => div_nonneg (hd j).1.le (by positivity)
  | succ a ih =>
    rw [pow_succ, show 2^a*2*N = 2^a*N+2^a*N by ring, sum_range_add, Nat.cast_succ,
        add_mul, one_mul]
    apply add_le_add ih
    let u := 2^a * N
    have hu : 0 < u := by unfold u; positivity
    have hnu : N ≤ u := Nat.le_mul_of_pos_left _ (by positivity)
    calc
      _ = ∑ _i ∈ range u, (c / (1+4*(k:ℝ))) / (u:ℝ) := by
        rw [sum_const, card_range, nsmul_eq_mul, mul_div_cancel₀ _ (by positivity)]
      _ ≤ _ := by
        refine sum_le_sum ?_
        intro i hi
        have hi' := mem_range.mp hi
        let j := u+i
        have hj : (j:ℝ) ≤ 2*(u:ℝ) := by exact_mod_cast (by unfold j; omega : j ≤ 2*u)
        have hd' : 0 < target k (N*B) (c*B) j := (hd j).1
        have hmul : (N:ℝ) + 2*k*j ≤ (1+4*(k:ℝ))*u := by
          have hnu' : (N:ℝ) ≤ u := by exact_mod_cast hnu
          nlinarith [mul_le_mul_of_nonneg_left hj (Nat.cast_nonneg (α := ℝ) k)]
        change _ ≤ target k (N*B) (c*B) j / ((N:ℝ)*B)
        have hfinal := (hd j).2.2.trans (mul_le_mul_of_nonneg_right hmul hd'.le)
        field_simp
        linarith only [hfinal]

/-- Exponential growth factor over `s N` offers: `(1 + a / N)^j ≤ exp(a s)`. -/
theorem finite_growth {a : ℝ} (ha : 0 ≤ a) (hn : 0 < N) {s j : ℕ} (hj : j ≤ s * N) :
    (1 + a / N)^j ≤ Real.exp (a*s) := by
  calc
    _ ≤ (Real.exp (a / N))^j := by
      gcongr
      simpa [add_comm] using Real.add_one_le_exp (a / N)
    _ = Real.exp ((j:ℝ) * (a / N)) := (Real.exp_nat_mul _ _).symm
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
      have hj' : (j:ℝ) ≤ s * (N:ℝ) := by exact_mod_cast hj
      nlinarith

end ADCP.Packing
