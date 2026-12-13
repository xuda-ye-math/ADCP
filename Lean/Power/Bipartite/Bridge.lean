import Power.Foundation.Prefixes
import Power.Bipartite.Repair

/-!
# From good prefixes to domination in all dimensions

We take a dyadic scale t with (k+1)t ≤ n < 2(k+1)t and use all but
one of the complete t-blocks in the prefix. The suffix has length in [t,2t).
-/

noncomputable section
open Filter Finset
namespace ADCP.Power

variable {V : Type} [Fintype V]

variable [Nonempty V] {G : SimpleGraph V} {p : V → ZMod 2}

/-- Control the normalization, the missing colors and the loss in the
prefix palette separately. The length scale depends on the average degree. -/
theorem control_density (hp : Flips G p) (hn : NoIsolates G)
    (hμ : 0 < averageDegree G) {b d Q k : ℕ} {η ε : ℝ}
    (hη : 0 < η) (hη' : η ≤ 1) (hε : 0 < ε)
    (hs : 8 * (2 * (k : ℝ) + 1) * ε ≤ η) (he : 8 * ε ≤ averageDegree G * η)
    (hk : 12 ≤ η * k) (hkμ : 12 ≤ averageDegree G * η * k)
    (hb : k ≤ b) (hl : k * d ≤ 2 * b) (hu : b ≤ (2 * k + 1) * d)
    (hQ : 0 < Q) (C : Vec V b → Fin Q)
    (hC : (averageDegree G - ε) * b ≤ (Q : ℝ))
    (hm : (missing G C : ℝ) ≤ ε * b * (Fintype.card V : ℝ) ^ b) :
    density G (b + d) ≤ 1 + η := by
  let μ := averageDegree G
  let N : ℝ := Fintype.card V
  have hN : 0 < N := by unfold N; positivity
  change 0 < μ at hμ
  have hb' : (k : ℝ) ≤ b := by exact_mod_cast hb
  have hl' : (k : ℝ) * d ≤ 2 * b := by exact_mod_cast hl
  have hu' : (b : ℝ) ≤ (2 * (k : ℝ) + 1) * d := by exact_mod_cast hu
  have hB : 12 ≤ μ * η * b := hkμ.trans (by gcongr)
  have hD : 12 * (d : ℝ) ≤ η * (2 * b) := by
    calc
      _ ≤ η * k * d := by gcongr
      _ = η * ((k : ℝ) * d) := by ring
      _ ≤ _ := by gcongr
  have hfac : 1 + ((b : ℝ) + d) * μ ≤ (μ + μ * η / 4) * b := by
    linarith only [hB, mul_le_mul_of_nonneg_left hD hμ.le]
  have hsmall : 2 * ε * (2 * (k : ℝ) + 1) ≤ η / 4 := by linarith only [hs]
  have hcost : 2 * (missing G C : ℝ) / (N ^ b * ((d : ℝ) + 1)) ≤ η / 4 := by
    apply (div_le_iff₀ (by positivity)).mpr
    calc
      _ ≤ 2 * (ε * b * N ^ b) := by gcongr
      _ = (2 * ε) * (b : ℝ) * N ^ b := by ring
      _ ≤ (2 * ε) * ((2 * (k : ℝ) + 1) * (d : ℝ)) * N ^ b := by gcongr
      _ = (2 * ε * (2 * (k : ℝ) + 1)) * (d : ℝ) * N ^ b := by ring
      _ ≤ η / 4 * (d : ℝ) * N ^ b := by gcongr
      _ ≤ _ := by
        rw [mul_right_comm, mul_assoc]
        gcongr
        linarith
  have hscalar : (μ + μ * η / 4) * (1 + η / 4) ≤ (1 + η) * (μ - ε) := by
    change 8 * ε ≤ μ * η at he
    linarith only [he, hε, mul_le_mul_of_nonneg_left hη' (mul_pos hμ hη).le,
      mul_le_mul_of_nonneg_right hη' hε.le]
  unfold density
  rw [Nat.cast_add, mul_div_assoc]
  calc
    _ ≤ (μ + μ * η / 4) * b * ((1 + 2 * (missing G C : ℝ) / (N ^ b * ((d : ℝ) + 1))) / Q) :=
      mul_le_mul hfac (repair hp hn hQ C) (by positivity) (by positivity)
    _ ≤ (μ + μ * η / 4) * b * ((1 + η / 4) / Q) := by gcongr
    _ ≤ 1 + η := by
      rw [← mul_div_assoc]
      apply (div_le_iff₀ (by positivity)).mpr
      calc
        _ = ((μ + μ * η / 4) * (1 + η / 4)) * b := by ring
        _ ≤ ((1 + η) * (μ - ε)) * b := by gcongr
        _ = (1 + η) * ((μ - ε) * b) := by ring
        _ ≤ _ := by gcongr

/-- Good prefixes along fixed multiples of powers of two suffice for the
upper bound in every sufficiently large dimension. -/
theorem density_upper_of_prefix (hp : Flips G p) (hn : NoIsolates G)
    (hμ : 0 < averageDegree G) (h : PrefixSupply G) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, density G n ≤ 1 + δ := by
  let η := min δ 1
  have hη : 0 < η := lt_min hδ one_pos
  obtain ⟨k, hk⟩ := exists_nat_gt (max (12 / η) (12 / (averageDegree G * η)))
  obtain ⟨hk₁, hk₂⟩ := max_lt_iff.mp hk
  have hk₀ : 0 < k := by
    exact_mod_cast (show (0 : ℝ) < k from (by positivity : (0 : ℝ) < 12 / η).trans hk₁)
  have h₁ : 12 ≤ η * k := by rw [mul_comm]; exact ((div_lt_iff₀ hη).mp hk₁).le
  have h₂ : 12 ≤ averageDegree G * η * k := by
    rw [mul_comm]
    exact ((div_lt_iff₀ (mul_pos hμ hη)).mp hk₂).le
  let ε := min (η / (8 * (2 * (k : ℝ) + 1))) (averageDegree G * η / 8)
  have hε : 0 < ε := by unfold ε; positivity
  have hs : 8 * (2 * (k : ℝ) + 1) * ε ≤ η := by
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity)).mp (min_le_left _ _)
  have he : 8 * ε ≤ averageDegree G * η := by
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  filter_upwards [prefix_lengths h hk₀ hε] with n hn'
  obtain ⟨b, d, rfl, ⟨Q, hQ, C, hC, hm⟩, hb, hl, hu⟩ := hn'
  exact (control_density hp hn hμ hη (min_le_right _ _) hε hs he h₁ h₂ hb hl hu hQ C hC hm).trans
    (add_le_add_right (min_le_left _ _) _)

end ADCP.Power
