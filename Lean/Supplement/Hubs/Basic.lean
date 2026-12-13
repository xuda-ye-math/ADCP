import Mixed.Product.Powers
import Mixed.Surplus.Criterion

/-!
# Powers and exceptional letters

We use the list representation of a Cartesian power for the estimates and
the original iterated box product for the limits. A small common set of
neighbors contributes at most its mass to the single-letter surplus.
-/

noncomputable section
namespace ADCP.Mixed.Hubs
open Finset Factor Filter Real
open scoped Classical BigOperators Topology

abbrev row (A : Factor) (n : ℕ) := List.replicate n A

def width (A : Factor) (n : ℕ) : ℝ := 1 + (n : ℝ) * A.mean

theorem width_pos (A : Factor) (n : ℕ) : 0 < width A n :=
  add_pos_of_pos_of_nonneg one_pos (mul_nonneg (Nat.cast_nonneg _) A.mean_nonneg)

theorem width_eq (A : Factor) (n : ℕ) :
    1 + (chain (row A n)).mean = width A n := by
  rw [mean_replicate]; rfl

theorem density_eq (A : Factor) (n : ℕ) :
    normalizedDominationDensity A.G n = width A n * (chain (row A n)).frac := by
  rw [← density_replicate, Factor.density, width_eq]

theorem energy_row (A : Factor) (n : ℕ) :
    energy (row A n) = n * A.second := by
  rw [energy, List.map_replicate, List.sum_replicate, nsmul_eq_mul]

theorem surplus_row (A : Factor) (n : ℕ) (r : ℝ) :
    totalSurplus (row A n) r = n * A.surplus r := by
  rw [totalSurplus, List.map_replicate, List.sum_replicate, nsmul_eq_mul]

theorem excess_row (A : Factor) (n : ℕ) (δ : ℝ) :
    surplusAt (row A n) δ = n * A.surplus ((1 + δ) * width A n) := by
  rw [surplusAt, width_eq, surplus_row]

/-- Outside a shared part of the alphabet, a bound on each neighborhood
is enough to control the union of all the neighborhoods. -/
theorem surplus_shared (A : Factor) (U : Finset A.V) {r : ℝ}
    (hd : ∀ x, (((A.neighbors x) \ U).card : ℝ) ≤ r) :
    A.surplus r ≤ A.mass U := by
  refine surplus_le fun S => div_le_div_of_nonneg_right ?_ (by positivity)
  have hs : A.openSet S ⊆ U ∪ S.biUnion (fun x => A.neighbors x \ U) := by
    intro x hx
    obtain ⟨y,hy,hxy⟩ := mem_openSet.mp hx
    by_cases h : x ∈ U
    · exact mem_union_left _ h
    exact mem_union_right _ (mem_biUnion.mpr
      ⟨y, hy, mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,hxy.symm⟩,h⟩⟩)
  have hb := (card_le_card hs).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left card_biUnion_le _))
  have hc := (Nat.cast_le (α := ℝ)).mpr hb
  rw [Nat.cast_add, Nat.cast_sum] at hc
  have hsum : (∑ x ∈ S, (((A.neighbors x) \ U).card : ℝ)) ≤ S.card * r := by
    simpa only [sum_const, nsmul_eq_mul] using sum_le_sum (s := S) fun x _ => hd x
  linarith only [hc, hsum]

theorem surplus_zero (A : Factor) {r : ℝ} (hd : ∀ x, A.deg x ≤ r) :
    A.surplus r = 0 := by
  refine le_antisymm ?_ (A.surplus_nonneg r)
  simpa only [mass_empty] using surplus_shared A ∅ (r := r) (by simpa [deg] using hd)

/-- A single very large vertex witnesses a positive surplus. -/
theorem surplus_single (A : Factor) (x : A.V) (r : ℝ) :
    (A.deg x - r) / Fintype.card A.V ≤ A.surplus r := by
  simpa [deg, openSet] using A.le_surplus r {x}

theorem nat_top : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop

theorem sqrt_top : Tendsto (fun n : ℕ => √(n : ℝ)) atTop atTop :=
  tendsto_sqrt_atTop.comp nat_top

theorem inv_nat : Tendsto (fun n : ℕ => 1 / (n : ℝ)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop nat_top

theorem inv_sqrt : Tendsto (fun n : ℕ => 1 / √(n : ℝ)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop sqrt_top

theorem width_limit {A : ℕ → Factor} (hm : Tendsto (fun n => (A n).mean) atTop (𝓝 2)) :
    Tendsto (fun n => width (A n) n / n) atTop (𝓝 2) := by
  have h := inv_nat.add hm
  rw [zero_add] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp only [width, add_div, mul_div_cancel_left₀ _ (by positivity : (n:ℝ) ≠ 0)]

theorem miss_limit {p : ℕ → ℝ} {c : ℝ}
    (hp : Tendsto (fun n => n * p n) atTop (𝓝 c)) :
    Tendsto (fun n => (1 - p n)^n) atTop (𝓝 (exp (-c))) := by
  have h : Tendsto (fun n : ℕ => (n:ℝ) * (-p n)) atTop (𝓝 (-c)) := by
    simpa only [mul_neg, Pi.neg_apply] using hp.neg
  simpa only [sub_eq_add_neg] using tendsto_one_add_pow_exp_of_tendsto h

end ADCP.Mixed.Hubs
