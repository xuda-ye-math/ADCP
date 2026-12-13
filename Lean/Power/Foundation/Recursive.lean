import Power.Foundation.Product
import Power.Foundation.Count
import Power.Foundation.Repair
import Power.Foundation.Prefixes
import Power.Foundation.Asymptotics

/-!
# The prefix condition alone suffices

The basic counting inequality can be used a second time on the suffix.
This first gives a uniform bound on (n+1) times the dominating fraction,
then its sharp asymptotic value. No lower bound on the minimum degree
is needed, even if the graph consists mostly of isolated vertices.
-/

noncomputable section
namespace ACPD.Power
open Filter Finset
open scoped Topology Asymptotics Classical

variable {V : Type} [Fintype V] [Nonempty V] {G : SimpleGraph V}

/-- The density of a minimum dominating set with no normalization. -/
def fraction (G : SimpleGraph V) (n : ℕ) :=
  (gamma G n : ℝ) / (Fintype.card V : ℝ)^n

theorem fraction_nonneg (G : SimpleGraph V) (n : ℕ) : 0 ≤ fraction G n := by
  unfold fraction
  positivity

theorem fraction_le_one (G : SimpleGraph V) (n : ℕ) : fraction G n ≤ 1 := by
  have h : Dominates G (univ : Finset (Vec V n)) :=
    fun x => ⟨x, mem_univ _, Or.inl rfl⟩
  have hu := gamma_le h
  rw [card_univ, card_vec] at hu
  rw [fraction, div_le_iff₀ (by positivity), one_mul]
  exact_mod_cast hu

/-- The estimates on the number of colors and the mean number missing imply
a recurrence in the two lengths. -/
theorem prefix_recurrence {b : ℕ} {ε : ℝ} (h : GoodPrefix G b ε) (d : ℕ) :
    (averageDegree G - ε) * b * fraction G (b+d) ≤
      1 + ε * b * fraction G d := by
  obtain ⟨Q, _, C, hQ, hm⟩ := h
  have hc : (Q : ℝ) * gamma G (b + d) ≤
      (Fintype.card V : ℝ) ^ b * (Fintype.card V : ℝ) ^ d + (missing G C : ℝ) * gamma G d := by
    exact_mod_cast repair_count G (d := d) C
  have he := mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg (α := ℝ) (gamma G d))
  refine (mul_le_mul_of_nonneg_right hQ (fraction_nonneg G (b+d))).trans ?_
  unfold fraction
  rw [pow_add]
  field_simp
  linarith only [hc, he]

/-- A single coarse error tolerance gives the order bound by induction. -/
theorem fraction_bound_of_prefix (hμ : 0 < averageDegree G) (h : PrefixSupply G) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ((n : ℝ) + 1) * fraction G n ≤ C := by
  let μ := averageDegree G
  change 0 < μ at hμ
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (prefix_lengths h (k := 1) (by decide) (ε := μ / 48) (by positivity))
  let C := max (N : ℝ) (16 / μ)
  have hC₁ : (N : ℝ) ≤ C := le_max_left _ _
  have hC₂ : 16 / μ ≤ C := le_max_right _ _
  have hC : 0 < C := lt_of_lt_of_le (by positivity) hC₂
  refine ⟨C, hC, fun n => ?_⟩
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < N
    · have hn' : (n : ℝ) + 1 ≤ N := by exact_mod_cast hn
      exact (mul_le_of_le_one_right (by positivity) (fraction_le_one G n)).trans
        (hn'.trans hC₁)
    obtain ⟨b, d, rfl, hg, hb, hl, hu⟩ := hN n (Nat.le_of_not_lt hn)
    have hb' : ((b+d : ℕ) : ℝ) + 1 ≤ 4 * b := by
      exact_mod_cast (show b + d + 1 ≤ 4 * b by omega)
    have hu' : (b : ℝ) ≤ 3 * ((d : ℝ) + 1) := by
      exact_mod_cast (show b ≤ 3 * (d+1) by omega)
    have hd := ih d (by omega)
    have hds : (b : ℝ) * fraction G d ≤ 3 * C := by
      refine (mul_le_mul_of_nonneg_right hu' (fraction_nonneg G d)).trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hd (by norm_num)
    have hc := prefix_recurrence hg d
    change (μ - μ / 48) * b * fraction G (b + d) ≤ _ at hc
    have hp := fraction_nonneg G (b+d)
    have h₁ := mul_le_mul_of_nonneg_right hb' hp
    have h₂ := (div_le_iff₀ hμ).mp hC₂
    apply le_of_mul_le_mul_left _ hμ
    linarith only [mul_le_mul_of_nonneg_left h₁ hμ.le, h₂, hc,
      mul_le_mul_of_nonneg_left hds hμ.le, mul_nonneg (mul_nonneg hμ.le
      (Nat.cast_nonneg (α := ℝ) b)) hp]

/-- The suffix can itself be treated by the same prefix construction. -/
theorem acpd_of_prefix (hμ : 0 < averageDegree G) (h : PrefixSupply G) :
    Tendsto (normalizedDominationDensity G) atTop (𝓝 1) := by
  rw [funext (density_eq G)]
  apply tendsto_order.mpr
  constructor
  · intro a ha
    filter_upwards [density_lower hμ ((1-a)/2) (by linarith)] with n h
    linarith
  intro a ha
  obtain ⟨C, hC, hbound⟩ := fraction_bound_of_prefix hμ h
  let μ := averageDegree G
  change 0 < μ at hμ
  let η := min ((a-1)/2) 1
  have hη : 0 < η := lt_min (by linarith) one_pos
  have hη' : η ≤ 1 := min_le_right _ _
  have ha' : 1 + η < a := by
    linarith only [show η ≤ (a-1)/2 from min_le_left _ _, ha]
  obtain ⟨k, hk⟩ := exists_nat_gt (max (12 / η) (12 / (μ * η)))
  obtain ⟨hk₁, hk₂⟩ := max_lt_iff.mp hk
  have hk₀ : 0 < k := by
    exact_mod_cast (show (0 : ℝ) < k from (by positivity : (0 : ℝ) < 12 / η).trans hk₁)
  have h₁ : 12 ≤ η * k := by rw [mul_comm]; exact ((div_lt_iff₀ hη).mp hk₁).le
  have h₂ : 12 ≤ μ * η * k := by
    rw [mul_comm]
    exact ((div_lt_iff₀ (mul_pos hμ hη)).mp hk₂).le
  let ε := min (η / (4 * (2 * (k : ℝ) + 1) * C)) (μ * η / 8)
  have hε : 0 < ε := by unfold ε; positivity
  have hs : ε * (4 * (2 * (k : ℝ) + 1) * C) ≤ η :=
    (le_div_iff₀ (by positivity)).mp (min_le_left _ _)
  have he : 8 * ε ≤ μ * η := by
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  filter_upwards [prefix_lengths h hk₀ hε] with n hn
  obtain ⟨b, d, rfl, hg, hb, hl, hu⟩ := hn
  have hb' : (k : ℝ) ≤ b := by exact_mod_cast hb
  have hl' : (k : ℝ) * d ≤ 2 * b := by exact_mod_cast hl
  have hu' : (b : ℝ) ≤ (2 * (k : ℝ) + 1) * d := by exact_mod_cast hu
  have hB : 12 ≤ μ * η * b := h₂.trans (by gcongr)
  have hD : 12 * (d : ℝ) ≤ η * (2 * b) := by
    calc
      _ ≤ η * k * d := by gcongr
      _ = η * ((k : ℝ) * d) := by ring
      _ ≤ _ := by gcongr
  have hfac : 1 + ((b : ℝ) + d) * μ ≤ (μ + μ * η / 4) * b := by
    linarith only [hB, mul_le_mul_of_nonneg_left hD hμ.le]
  have hc := fraction_nonneg G d
  have hcost : ε * b * fraction G d ≤ η / 4 := by
    calc
      _ ≤ ε * ((2 * (k : ℝ) + 1) * d) * fraction G d := by gcongr
      _ = ε * (2 * (k : ℝ) + 1) * ((d : ℝ) * fraction G d) := by ring
      _ ≤ ε * (2 * (k : ℝ) + 1) * C := by
        gcongr
        linarith only [hbound d, hc]
      _ ≤ _ := by linarith only [hs]
  have hscalar : (μ + μ * η / 4) * (1 + η / 4) ≤ (1 + η) * (μ - ε) := by
    linarith only [he, hε, mul_le_mul_of_nonneg_left hη' (mul_pos hμ hη).le,
      mul_le_mul_of_nonneg_right hη' hε.le]
  have hm : 0 < μ - ε := by linarith [mul_le_mul_of_nonneg_left hη' hμ.le]
  refine lt_of_le_of_lt ?_ ha'
  rw [density, Nat.cast_add, mul_div_assoc]
  change (1 + ((b : ℝ) + d) * μ) * fraction G (b+d) ≤ 1 + η
  refine (mul_le_mul_of_nonneg_right hfac (fraction_nonneg G _)).trans ?_
  apply le_of_mul_le_mul_left _ hm
  have hr : (μ - ε) * b * fraction G (b+d) ≤ 1 + η / 4 :=
    (prefix_recurrence hg d).trans (add_le_add_right hcost 1)
  linarith only [mul_le_mul_of_nonneg_left hr
    (show 0 ≤ μ + μ * η / 4 by positivity), hscalar]

/-- The zero-mean case has no edges and requires every vertex. -/
theorem density_zero_average (hμ : averageDegree G = 0) (n : ℕ) :
    normalizedDominationDensity G n = 1 := by
  have hedge (x y : V) : ¬ G.Adj x y := by
    intro hxy
    have hedges : 0 < G.edgeSet.ncard :=
      (Set.ncard_pos (s := G.edgeSet)).mpr ⟨Sym2.mk x y, G.mem_edgeSet.mpr hxy⟩
    have hpos : 0 < averageDegree G := by unfold averageDegree; positivity
    exact (ne_of_gt hpos) hμ
  obtain ⟨S, hS, hs⟩ := gamma_spec G n
  have hall : S = univ := by
    refine eq_univ_of_forall fun x => ?_
    obtain ⟨y, hy, hxy⟩ := hS x
    rcases hxy with rfl | ⟨i, hi, _⟩
    · exact hy
    · exact (hedge _ _ hi).elim
  rw [density_eq, density, ← hs, hall, card_univ, card_vec, hμ, Nat.cast_pow]
  field_simp
  ring

end ACPD.Power
