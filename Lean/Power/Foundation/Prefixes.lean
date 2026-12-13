import Power.Foundation.Basic

/-! # Selecting prefix lengths from dyadic progressions -/

noncomputable section
namespace ACPD.Power
open Filter Finset

variable {V : Type} [Fintype V]

/-- Select a valid prefix and keep the suffix length between controlled
fractions of the prefix length, uniformly for large dimensions. -/
theorem prefix_lengths {G : SimpleGraph V} (h : PrefixSupply G) {k : ℕ} (hk : 0 < k) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ b d : ℕ, n = b + d ∧ GoodPrefix G b ε ∧
      k ≤ b ∧ k * d ≤ 2 * b ∧ b ≤ (2 * k + 1) * d := by
  have hall : ∀ᶠ j : ℕ in atTop, ∀ B ∈ Icc k (2 * k + 1),
      GoodPrefix G (B * 2^j) ε :=
    (Finset.eventually_all _).mpr fun B hB => h _ hε B (hk.trans_le (mem_Icc.mp hB).1)
  obtain ⟨j₀, hj₀⟩ := eventually_atTop.mp hall
  filter_upwards [eventually_ge_atTop (2^j₀ * (k+1))] with n hn
  let j := Nat.log 2 (n / (k+1))
  let t := 2^j
  have h0 : 2^j₀ ≤ n / (k+1) := (Nat.le_div_iff_mul_le (by omega)).mpr hn
  have hj : j₀ ≤ j := Nat.le_log_of_pow_le (by decide) h0
  have ht : 0 < t := by unfold t; positivity
  have ht' : t ≤ n / (k+1) := Nat.pow_log_le_self 2 (by
    exact ne_of_gt (lt_of_lt_of_le (by positivity) h0))
  have hl : (k+1) * t ≤ n := by
    rw [mul_comm]
    exact (Nat.le_div_iff_mul_le (by omega)).mp ht'
  have hu : n < (2*(k+1))*t := by
    have hu' : n / (k+1) < t*2 := by
      simpa only [t, j, pow_succ] using Nat.lt_pow_succ_log_self (b := 2) (by decide) (n / (k+1))
    have hn' := (Nat.div_lt_iff_lt_mul (by omega)).mp hu'
    convert hn' using 1
    ring
  let B := n / t - 1
  have hB : k ≤ B ∧ B ≤ 2 * k + 1 := by
    have := (Nat.le_div_iff_mul_le ht).mpr hl
    have := (Nat.div_lt_iff_lt_mul ht).mpr hu
    unfold B
    omega
  have hb : (B+1)*t ≤ n := (Nat.le_div_iff_mul_le ht).mp (by
    have := (Nat.le_div_iff_mul_le ht).mpr hl
    unfold B
    omega)
  have hd : n < (B+2)*t := (Nat.div_lt_iff_lt_mul ht).mp (by unfold B; omega)
  rw [Nat.add_mul, one_mul] at hb
  rw [Nat.add_mul] at hd
  have hbt := Nat.mul_le_mul_right t hB.1
  refine ⟨B*t, n - B*t, by omega, hj₀ j hj B (mem_Icc.mpr hB), ?_, ?_, ?_⟩
  · exact hB.1.trans (Nat.le_mul_of_pos_right _ ht)
  · calc
      _ ≤ k * (2*t) := Nat.mul_le_mul_left _ (by omega)
      _ = 2 * (k*t) := by ring
      _ ≤ _ := Nat.mul_le_mul_left 2 hbt
  · exact Nat.mul_le_mul hB.2 (by omega)

end ACPD.Power
