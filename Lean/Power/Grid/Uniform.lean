import Power.Grid.Color
import Power.Grid.Lower

/-!
# Uniform convergence over all path orders

The recursion gives the sharp density for each fixed order. For long
paths one modular coloring works uniformly. A finite maximum of the
thresholds for smaller orders completes the proof.
-/

noncomputable section
namespace ACPD.Power
open Filter Finset SimpleGraph
open scoped Topology Asymptotics

private theorem split_lengths {k n : ℕ} (hk : 0 < k) (hn : k+1 ≤ n) :
    ∃ b d : ℕ, n = b+d ∧ k ≤ b ∧ k*d ≤ 2*b ∧ b ≤ (2*k+1)*d ∧ n ≤ 3*b := by
  let d := n / (k+1)
  have hd : 1 ≤ d := (Nat.le_div_iff_mul_le (by omega)).mpr (by simpa)
  have hl : (k+1)*d ≤ n := Nat.mul_div_le n (k+1)
  have hu : n < (d+1)*(k+1) := (Nat.div_lt_iff_lt_mul (by omega)).mp (by
    exact Nat.lt_succ_self _)
  have h₁ : k ≤ k*d := Nat.le_mul_of_pos_right _ hd
  have h₂ : d ≤ k*d := Nat.le_mul_of_pos_left _ hk
  refine ⟨n-d, d, ?_⟩
  rw [add_mul, one_mul] at hl
  rw [add_mul, one_mul, mul_add, mul_one, mul_comm d k] at hu
  rw [add_mul, one_mul, mul_assoc]
  omega

private theorem path_average_ge_one {m : ℕ} (hm : 2 ≤ m) :
    1 ≤ averageDegree (pathGraph m) := by
  rw [path_average_degree, Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one,
    le_div_iff₀ (by positivity)]
  linarith [show (2 : ℝ) ≤ m by exact_mod_cast hm]

private theorem large_paths
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ M : ℕ, ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, 2 ≤ m → M ≤ m →
      |normalizedDominationDensity (pathGraph m) n - 1| < δ := by
  let η := min (δ/2) 1
  have hη : 0 < η := lt_min (by positivity) one_pos
  have hηδ : η < δ := (min_le_left _ _).trans_lt (by linarith)
  obtain ⟨k, hk⟩ := exists_nat_gt (12 / η)
  have hk₀ : 0 < k := by
    exact_mod_cast (show (0 : ℝ) < k from (by positivity : (0 : ℝ) < 12 / η).trans hk)
  have hkη : 12 ≤ η * k := by rw [mul_comm]; exact ((div_lt_iff₀ hη).mp hk).le
  let ε := η / (8 * (2 * (k:ℝ) + 1))
  have hε : 0 < ε := by unfold ε; positivity
  have hs : 8 * (2 * (k : ℝ) + 1) * ε ≤ η := by
    unfold ε
    rw [mul_div_cancel₀ _ (by positivity)]
  have he : 8 * ε ≤ η := by nlinarith [Nat.cast_nonneg (α := ℝ) k]
  obtain ⟨M, hM⟩ := exists_nat_gt (4 / ε)
  obtain ⟨N, hN⟩ := exists_nat_gt (6 / ε)
  refine ⟨M, ?_⟩
  filter_upwards [eventually_ge_atTop (k+1), eventually_ge_atTop N] with n hn hn'
  intro m hm hm'
  have : Nontrivial (Fin m) := Fin.nontrivial_iff_two_le.mpr hm
  have hml : 4 ≤ ε*m := by
    rw [mul_comm]
    exact (div_le_iff₀ hε).mp (hM.le.trans (Nat.cast_le.mpr hm'))
  have hnl : 6 ≤ ε*n := by
    rw [mul_comm]
    exact (div_le_iff₀ hε).mp (hN.le.trans (Nat.cast_le.mpr hn'))
  apply abs_lt.mpr
  constructor
  · have hmi : 1 / (m:ℝ) ≤ ε := (div_le_iff₀ (by positivity)).mpr (by linarith only [hml])
    linarith only [grid_lower m hm n, hmi, he, hηδ, hε]
  · obtain ⟨b, d, rfl, hb, hl, hu, hnb⟩ := split_lengths hk₀ hn
    have hbb : 2 ≤ ε*b := by
      have h : ((b+d : ℕ) : ℝ) ≤ 3 * b := by exact_mod_cast hnb
      linarith only [hnl, mul_le_mul_of_nonneg_left h hε.le]
    obtain ⟨Q,hQ,C,hC,hmiss⟩ := grid_prefix hm hε hbb hml
    have hμ := path_average_ge_one hm
    have he' := he.trans (le_mul_of_one_le_left hη.le hμ)
    have hk' := hkη.trans (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_left hη.le hμ) (Nat.cast_nonneg _))
    have hc := control_density (path_flips m) (path_no_isolates hm)
      (zero_lt_one.trans_le hμ) hη (min_le_right _ _) hε hs he' hkη hk' hb hl hu hQ C hC hmiss
    rw [density_eq]
    linarith only [hc, hηδ]

/-- A single dimension threshold works simultaneously for all path orders. -/
theorem uniform_path_density
    (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, 2 ≤ m →
      |normalizedDominationDensity (pathGraph m) n - 1| < δ := by
  obtain ⟨M, hM⟩ := large_paths hδ
  have hs : ∀ᶠ n : ℕ in atTop, ∀ m ∈ Ico 2 M,
      |normalizedDominationDensity (pathGraph m) n - 1| < δ := by
    apply (Finset.eventually_all _).mpr
    intro m hm
    have h := Metric.tendsto_nhds.mp (acpd_path m (mem_Ico.mp hm).1) δ hδ
    simpa only [Real.dist_eq] using h
  filter_upwards [hs, hM] with n hn hn'
  intro m hm
  rcases lt_or_ge m M with h | h
  · exact hn m (mem_Ico.mpr ⟨hm,h⟩)
  · exact hn' m hm h

/-- The order of the underlying path may be any function of the dimension. -/
theorem varying_path_density
    (m : ℕ → ℕ) (hm : ∀ n, 2 ≤ m n) :
    Tendsto (fun n : ℕ => normalizedDominationDensity (pathGraph (m n)) n) atTop (𝓝 1) := by
  apply Metric.tendsto_nhds.mpr
  intro δ hδ
  filter_upwards [uniform_path_density δ hδ] with n hn
  rw [Real.dist_eq]
  exact hn (m n) (hm n)

/-- No restriction on growth or monotonicity of m is needed. -/
theorem varying_path_asymptotic (m : ℕ → ℕ) (hm : ∀ n, 2 ≤ m n) :
    (fun n : ℕ => (dominationNumber (boxPower (pathGraph (m n)) n) : ℝ)) ~[atTop]
      (fun n : ℕ => (m n : ℝ)^(n+1) / (2 * (n : ℝ) * ((m n : ℝ) - 1))) := by
  have ht : Tendsto (fun n : ℕ => 1 + n * averageDegree (pathGraph (m n))) atTop atTop := by
    apply tendsto_atTop.2
    intro a
    filter_upwards [tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop a)] with n hn
    change a ≤ (n : ℝ) at hn
    exact (hn.trans (le_mul_of_one_le_right (Nat.cast_nonneg n)
      (path_average_ge_one (hm n)))).trans (le_add_of_nonneg_left zero_le_one)
  have h' := (tendsto_const_nhds (x := (1:ℝ))).sub (tendsto_inv_atTop_zero.comp ht)
  have hp := h'.mul (varying_path_density m hm)
  rw [sub_zero, one_mul] at hp
  apply Asymptotics.isEquivalent_of_tendsto_one
  apply hp.congr
  intro n
  have hmn := hm n
  change (1 - (1 + n * averageDegree (pathGraph (m n)))⁻¹) *
    normalizedDominationDensity (pathGraph (m n)) n = _
  rw [Pi.div_apply, div_div_eq_mul_div, normalizedDominationDensity, Fintype.card_fin,
    path_average_degree, Nat.cast_sub (by omega : 1 ≤ m n), Nat.cast_one, pow_succ]
  have hpm : 0 < (m n : ℝ) := by positivity
  have hdiff : 0 < (m n : ℝ) - 1 := by
    linarith only [show (2 : ℝ) ≤ m n by exact_mod_cast hmn]
  field_simp
  ring

end ACPD.Power
