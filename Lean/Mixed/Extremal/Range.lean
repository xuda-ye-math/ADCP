import Mixed.Results.Limit

/-!
# Extremal classes `C(μ, D)` and `M(μ, R)` and envelope curves (Section 7, Theorem 5)

`momentRange μ R` is the set of attainable densities `D(H)` over `M(μ, R)`
(`E₂(H) ≤ R μ`, eq. (7.1) (`eq:budget`)), and `capRange μ D` is the set over `C(μ, D)`
(pointwise factor degree cap `D`). The envelope curves `upperModel μ R = φ(μ, R)`
and `lowerModel s = f(s)` match eq. (7.2) (`eq:curves`).
-/

noncomputable section
namespace ADCP.Mixed
open Finset
open scoped Classical BigOperators
open Factor
open scoped Topology

/-- The attainable densities under an aggregate second-moment budget. -/
def momentRange (μ R : ℝ) : Set ℝ :=
  {d | ∃ L : List Factor, (chain L).mean = μ ∧ energy L ≤ R*μ ∧
    (chain L).density = d}

/-- The attainable densities with a pointwise cap on factor degrees. -/
def capRange (μ D : ℝ) : Set ℝ :=
  {d | ∃ L : List Factor, (chain L).mean = μ ∧ (∀ A ∈ L, ∀ x, A.deg x ≤ D) ∧
    (chain L).density = d}

/-- Uniform asymptotic upper envelope. -/
def upperModel (μ R : ℝ) : ℝ := 1+(1+μ)*Real.exp (-(μ/R))

/-- Uniform asymptotic lower envelope in terms of the excess factor
second moment divided by the total mean. -/
def lowerModel (s : ℝ) : ℝ := if s ≤ 2 then 1-s/4 else 1/s

theorem upperModel_pos {μ : ℝ} (h : 0 ≤ μ) (R : ℝ) : 0 < upperModel μ R := by
  unfold upperModel
  positivity

theorem lowerModel_pos (s : ℝ) : 0 < lowerModel s := by
  unfold lowerModel
  split
  · linarith
  · apply one_div_pos.mpr
    linarith

theorem capRange_subset {μ D R : ℝ} (h : D ≤ R) : capRange μ D ⊆ momentRange μ R := by
  rintro d ⟨L,rfl,hc,rfl⟩
  exact ⟨L,rfl,(energy_le_of_deg_le hc).trans
    (mul_le_mul_of_nonneg_right h (mean_nonneg _)),rfl⟩

theorem momentRange_bounds {μ R d : ℝ} (h : d ∈ momentRange μ R) :
    0 ≤ d ∧ d ≤ 1+μ := by
  obtain ⟨L,rfl,_,rfl⟩ := h
  have ht : 0 ≤ 1+(chain L).mean := by linarith [(chain L).mean_nonneg]
  exact ⟨mul_nonneg ht (frac_nonneg _),mul_le_of_le_one_right ht (frac_le_one _)⟩

theorem momentRange_bddAbove (μ R : ℝ) : BddAbove (momentRange μ R) :=
  ⟨1+μ, fun _ h => (momentRange_bounds h).2⟩

theorem momentRange_bddBelow (μ R : ℝ) : BddBelow (momentRange μ R) :=
  ⟨0, fun _ h => (momentRange_bounds h).1⟩

theorem capRange_bddAbove (μ D : ℝ) : BddAbove (capRange μ D) :=
  (momentRange_bddAbove μ D).mono (capRange_subset le_rfl)

end ADCP.Mixed
