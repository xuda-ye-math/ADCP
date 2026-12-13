import Mixed.Surplus.Definitions

/-!
# Mass and degree loss on a set of letters

Mass is measured on the original factor. Cauchy–Schwarz bounds the total
degree incident to a small set without a maximum degree assumption.
-/

noncomputable section
namespace ADCP.Mixed.Factor
open Finset
open scoped Classical BigOperators

def mass (A : Factor) (T : Finset A.V) : ℝ := (T.card : ℝ) / Fintype.card A.V

theorem mass_nonneg (A : Factor) (T : Finset A.V) : 0 ≤ A.mass T := by
  unfold mass
  positivity

theorem mass_le_one (A : Factor) (T : Finset A.V) : A.mass T ≤ 1 :=
  (div_le_one (by positivity : 0 < (Fintype.card A.V : ℝ))).mpr
    (Nat.cast_le.mpr (card_le_univ _))

@[simp] theorem mass_empty (A : Factor) : A.mass ∅ = 0 := by simp [mass]

@[simp] theorem mass_univ (A : Factor) : A.mass univ = 1 := by
  rw [mass, card_univ, div_self (by positivity)]

theorem mass_compl (A : Factor) (T : Finset A.V) : A.mass Tᶜ = 1 - A.mass T := by
  rw [mass, mass, card_compl, Nat.cast_sub (card_le_univ _), sub_div, div_self (by positivity)]

theorem mass_eq_one_iff (A : Factor) (T : Finset A.V) : A.mass T = 1 ↔ T = univ := by
  rw [mass, div_eq_iff (by positivity), one_mul, Nat.cast_inj, card_eq_iff_eq_univ]

theorem surplus_mass_spec (A : Factor) (r : ℝ) :
    ∃ S : Finset A.V, A.mass (A.openSet S) - r * A.mass S = A.surplus r := by
  obtain ⟨S, hs⟩ := A.surplus_spec r
  exact ⟨S, by rw [mass, mass, ← mul_div_assoc, ← sub_div, hs]⟩

/-- Total degree at letters in T, normalized by the entire alphabet. -/
theorem sum_deg_le_mass (A : Factor) (T : Finset A.V) :
    (∑ x ∈ T, A.deg x) / Fintype.card A.V ≤ Real.sqrt (A.mass T * A.second) := by
  have hc := sum_mul_sq_le_sq_mul_sq T (fun _ => (1 : ℝ)) A.deg
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at hc
  have hu : (∑ x ∈ T, A.deg x ^ 2) ≤ ∑ x, A.deg x ^ 2 :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _
  apply Real.le_sqrt_of_sq_le
  rw [mass, second, Fintype.expect_eq_sum_div_card, div_pow, div_mul_div_comm,
    sq (Fintype.card A.V : ℝ)]
  exact div_le_div_of_nonneg_right
    (hc.trans (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg _))) (by positivity)

end ADCP.Mixed.Factor
