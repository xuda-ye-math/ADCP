import ACPD.P3.Repair
import ACPD.P3.Lower

/-!
# From good prefixes to domination in all dimensions

We take a dyadic scale t with (k+1)t ≤ n < 2(k+1)t and use all but
one of the complete t-blocks in the prefix. The suffix has length in [t,2t).
-/

noncomputable section
open Filter Finset
open scoped Topology
namespace ACPD

theorem prefix_lengths (h : PrefixSupply) {k : ℕ} (hk : 0 < k) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ b d : ℕ, n = b + d ∧ GoodPrefix b ε ∧
      k ≤ b ∧ k * d ≤ 2 * b ∧ b ≤ (2*k+1) * d := by
  have hall : ∀ᶠ j : ℕ in atTop, ∀ B ∈ Icc k (2*k+1),
      GoodPrefix (B * 2^j) ε :=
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
  have hB : k ≤ B ∧ B ≤ 2*k+1 := by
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

/-- A dimension-free estimate after the prefix and the suffix are chosen. -/
private theorem control_density {b d Q k : ℕ} {p ε : ℝ}
    (hp : 0 < p) (hp' : p ≤ 1) (hε : 0 < ε) (hs : 100 * (2 * (k:ℝ) + 2) * ε ≤ p)
    (hk : 20 ≤ p * k) (hb : k ≤ b) (hl : k * d ≤ 2 * b) (hu : b ≤ (2*k+1) * d)
    (hQ : 0 < Q) (C : Word b → Fin Q)
    (hC : (4 / 3 - ε) * b ≤ (Q : ℝ)) (hm : (missing C : ℝ) ≤ ε * b * 3 ^ b) :
    density (b+d) ≤ 1 + p := by
  have hb' : (k : ℝ) ≤ b := by exact_mod_cast hb
  have hl' : (k : ℝ) * d ≤ 2 * b := by exact_mod_cast hl
  have hu' : (b : ℝ) ≤ (2*(k:ℝ)+1) * d := by exact_mod_cast hu
  have hpB : 20 ≤ p * b := hk.trans (by gcongr)
  have hpD : 20 * (d : ℝ) ≤ p * (2 * b) := by
    calc
      _ ≤ p * k * d := by gcongr
      _ = p * ((k:ℝ)*d) := by ring
      _ ≤ _ := by gcongr
  have hfac : 1 + (4:ℝ) * ((b:ℝ) + d) / 3 ≤ (4/3 + p/4) * b := by
    linarith
  have hek : 100 * ε ≤ p := by nlinarith [Nat.cast_nonneg (α := ℝ) k]
  have hsmall : 2 * ε * (2 * (k:ℝ) + 1) ≤ p / 50 := by linarith
  have hcost : 2 * (missing C : ℝ) / (3 ^ b * ((d:ℝ)+1)) ≤ p / 50 := by
    apply (div_le_iff₀ (by positivity)).mpr
    calc
      _ ≤ 2 * (ε * b * 3 ^ b) := by gcongr
      _ = (2 * ε) * (b : ℝ) * 3 ^ b := by ring
      _ ≤ (2 * ε) * ((2*(k:ℝ)+1)*(d:ℝ)) * 3 ^ b := by gcongr
      _ = (2 * ε * (2*(k:ℝ)+1)) * (d:ℝ) * 3 ^ b := by ring
      _ ≤ p / 50 * (d:ℝ) * 3 ^ b := by gcongr
      _ ≤ _ := by nlinarith [show 0 < p * 3 ^ b by positivity]
  have hscalar : (4 / 3 + p/4) * (1+p/50) ≤ (1+p) * (4/3-ε) := by
    nlinarith [mul_le_mul_of_nonneg_right hp' hp.le, mul_le_mul_of_nonneg_right hp' hε.le]
  unfold density
  rw [Nat.cast_add, mul_div_assoc]
  calc
    _ ≤ (4/3 + p/4) * b * ((1 + 2 * (missing C : ℝ) / (3 ^ b * ((d:ℝ)+1))) / Q) :=
      mul_le_mul hfac (repair hQ C) (by positivity) (by positivity)
    _ ≤ (4/3+p/4)*b * ((1+p/50) / Q) := by gcongr
    _ ≤ 1 + p := by
      rw [← mul_div_assoc]
      apply (div_le_iff₀ (by positivity)).mpr
      calc
        _ = ((4/3+p/4)*(1+p/50))*b := by ring
        _ ≤ ((1+p)*(4/3-ε))*b := by gcongr
        _ = (1+p)*((4/3-ε)*b) := by ring
        _ ≤ _ := by gcongr

theorem density_upper_of_prefix (h : PrefixSupply) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, density n ≤ 1 + δ := by
  let p := min δ 1
  have hp : 0 < p := lt_min hδ one_pos
  obtain ⟨k, hk⟩ := exists_nat_gt (20 / p)
  have hk₀ : 0 < k := by
    exact_mod_cast (show (0:ℝ) < k from (by positivity : (0:ℝ) < 20 / p).trans hk)
  have hk₁ : 20 ≤ p * k := by rw [mul_comm]; exact ((div_lt_iff₀ hp).mp hk).le
  let ε := p / (100 * (2*(k:ℝ)+2))
  have he : 0 < ε := by unfold ε; positivity
  have hs : 100 * (2 * (k:ℝ) + 2) * ε ≤ p := by
    unfold ε
    rw [mul_div_cancel₀ _ (by positivity)]
  filter_upwards [prefix_lengths h hk₀ he] with n hn
  obtain ⟨b, d, rfl, ⟨Q,hQ,C,hC,hm⟩, hb, hl, hu⟩ := hn
  exact (control_density hp (min_le_right _ _) he hs hk₁ hb hl hu hQ C hC hm).trans
    (add_le_add_right (min_le_left _ _) _)

theorem acpd_of_prefix (h : PrefixSupply) : Tendsto density atTop (𝓝 1) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    filter_upwards [density_lower ((1-a)/2) (by linarith)] with n hn
    linarith
  · intro a ha
    filter_upwards [density_upper_of_prefix h ((a-1)/2) (by linarith)] with n hn
    linarith

end ACPD
