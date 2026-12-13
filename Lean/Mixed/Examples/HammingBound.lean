import Mixed.Product.Powers
import Mixed.Product.Lower
import Mixed.Reserve.Bound

/-!
# Holding out a largest complete factor

Let `D` be the largest degree of a factor and `P` one plus the sum of
the other degrees. One center dominates the reserved complete factor,
giving relative cost `1/(1+D)`. In the normalized bound, the quadratic
remainder thus contributes at most `C * (1+D/P) * D/P`.
-/

noncomputable section
namespace ADCP.Mixed.Hamming
open Finset Factor
open scoped Classical BigOperators

private theorem normalize {η C P D : ℝ} (hη : 0 < η) (hC : 0 < C) (hP : 0 < P)
    (hD : 0 ≤ D) (hs : (1 + η + 2 * C) / η * D < P) :
    (P + D) * ((1 + η) / P + C * (D / P) ^ 2 * (1 / (1 + D))) < 1 + (η + η) := by
  let r := D / P
  have hr : 0 ≤ r := div_nonneg hD hP.le
  have hrη : (1 + η + 2 * C) * r < η := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ hη] at hs
    rw [show r = D / P from rfl, ← mul_div_assoc, div_lt_iff₀ hP, mul_comm η]
    exact hs
  have hr1 : r ≤ 1 := by
    apply le_of_mul_le_mul_left _ hη
    rw [mul_one]
    exact (mul_le_mul_of_nonneg_right (by linarith : η ≤ 1 + η + 2 * C) hr).trans hrη.le
  have hd : D / (1 + D) ≤ 1 := by
    rw [div_le_iff₀ (by positivity), one_mul]
    exact le_add_of_nonneg_left zero_le_one
  calc
    _ = (1 + r) * (1 + η + C * r * (D / (1 + D))) := by
      unfold r
      field_simp
    _ ≤ (1 + r) * (1 + η + C * r) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact add_le_add le_rfl (mul_le_of_le_one_right (by positivity) hd)
    _ ≤ 1 + η + (1 + η + 2 * C) * r := by
      linarith only [mul_le_of_le_one_right (mul_nonneg hC.le hr) hr1]
    _ < _ := by linarith only [hrη]

private theorem positive_mean {B : Factor} (hB : B.G = ⊤) (h : B.mean ≠ 0) : 1 ≤ B.mean := by
  obtain ⟨x⟩ := B.nonempty
  rw [← regular_complete hB x, deg] at h ⊢
  exact_mod_cast Nat.one_le_iff_ne_zero.mpr (by exact_mod_cast h : (B.neighbors x).card ≠ 0)

/-- A uniform estimate for mixed complete products. No single degree
may carry more than a `1/K` share of the total degree. Zero-degree
factors and the empty product are allowed. -/
theorem uniform_complete (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ L : List Factor, (∀ A ∈ L, A.G = ⊤) →
      (∀ A ∈ L, K * A.mean ≤ (chain L).mean) → |(chain L).density - 1| < ε := by
  let η := ε / 2
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨C,hC,hbound⟩ := reserve_cap η hη 2
  refine ⟨1 + (1 + η + 2 * C) / η, le_add_of_nonneg_right (by positivity), ?_⟩
  intro L hL hs
  have hlo := lower_chain_regular L fun A hA => regular_complete (hL A hA)
  rw [abs_of_nonneg (sub_nonneg.mpr hlo), sub_lt_iff_lt_add]
  by_cases hz : ∀ A ∈ L, A.mean = 0
  · have hzero : (chain L).mean = 0 := by
      rw [mean_chain]
      refine List.sum_eq_zero ?_
      intro a ha
      obtain ⟨A,hA,rfl⟩ := List.mem_map.mp ha
      exact hz A hA
    rw [Factor.density, hzero, add_zero, one_mul]
    exact (chain L).frac_le_one.trans_lt (lt_add_of_pos_left _ hε)
  push Not at hz
  obtain ⟨A,hA,ha⟩ := hz
  obtain ⟨B,hB,hmax⟩ := L.toFinset.exists_max_image mean ⟨A,List.mem_toFinset.mpr hA⟩
  have hD := (positive_mean (hL A hA) ha).trans (hmax A (List.mem_toFinset.mpr hA))
  rw [List.mem_toFinset] at hB
  let M := L.erase B
  have hdeg (F : Factor) (hF : F ∈ M) (x : F.V) : F.deg x ≤ B.mean := by
    have hF' : F ∈ L := List.erase_subset hF
    rw [regular_complete (hL F hF')]
    exact hmax F (List.mem_toFinset.mpr hF')
  have hi : (chain L).Similar ((chain M).box B) :=
    (chain_perm (List.perm_cons_erase hB)).trans (box_comm B (chain M))
  have hsmall := hs B hB
  rw [hi.mean, mean_box, add_mul, one_mul] at hsmall
  have hp := (chain M).mean_nonneg
  have hb := hbound B.mean hD M hdeg B
  rw [frac_complete (hL B hB)] at hb
  rw [hi.density, Factor.density, mean_box, ← add_assoc]
  refine (mul_le_mul_of_nonneg_left hb (by positivity)).trans_lt ?_
  rw [show ε + 1 = 1 + (η + η) by unfold η; ring]
  exact normalize hη hC (by positivity) B.mean_nonneg (by linarith only [hsmall])

end ADCP.Mixed.Hamming
