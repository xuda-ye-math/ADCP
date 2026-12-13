import Covering.UnitBalls
import Mixed.Examples.Hamming

/-!
# Radius-one covering codes over arbitrary alphabets `q ≥ 2` (Section 5.2, Corollary 3(a))

A code is an arbitrary subset of `[q]^n` in the Hamming metric, with no
linearity or algebraic structure assumed. A single length threshold `n₀`
works uniformly over all integers `q ≥ 2`, including non-prime powers.
-/

noncomputable section
namespace ACPD.Codes
open Filter
open scoped Topology Asymptotics

/-- The quantifier on q comes after the threshold on n. -/
theorem radius_one_uniform (ε : ℝ) (he : 0 < ε) :
    ∃ N : ℕ, ∀ n, N ≤ n → ∀ q : ℕ, 2 ≤ q →
      |(1+(n:ℝ)*((q:ℝ)-1)) * K q n 1 / (q:ℝ)^n - 1| < ε := by
  simp only [K_one_eq_dominationNumber]
  exact eventually_atTop.mp (Mixed.uniform_hamming_density ε he)

/-- Optimal covering density at a fixed alphabet size. -/
theorem radius_one_limit (q : ℕ) (hq : 2 ≤ q) :
    Tendsto (fun n : ℕ => (1+(n:ℝ)*((q:ℝ)-1)) * K q n 1 / (q:ℝ)^n)
      atTop (𝓝 1) := by
  simp only [K_one_eq_dominationNumber]
  exact Mixed.varying_hamming_density (fun _ => q) (fun _ => hq)

/-- The graph model can also be eliminated from the varying-alphabet result. -/
theorem radius_one_varying (q : ℕ → ℕ) (hq : ∀ n, 2 ≤ q n) :
    Tendsto (fun n : ℕ => (1+(n:ℝ)*((q n:ℝ)-1)) * K (q n) n 1 / (q n:ℝ)^n)
      atTop (𝓝 1) := by
  simp only [K_one_eq_dominationNumber]
  exact Mixed.varying_hamming_density q hq

theorem radius_one_asymptotic (q : ℕ → ℕ) (hq : ∀ n, 2 ≤ q n) :
    (fun n : ℕ => (K (q n) n 1:ℝ)) ~[atTop]
      (fun n => (q n:ℝ)^n / (1+(n:ℝ)*((q n:ℝ)-1))) := by
  apply Asymptotics.isEquivalent_of_tendsto_one
  refine (radius_one_varying q hq).congr fun n => ?_
  rw [Pi.div_apply, div_div_eq_mul_div, mul_comm (K _ _ _:ℝ)]

theorem arbitrary_alphabets (A : ℕ → Type*) [∀ n, Fintype (A n)]
    [∀ n, DecidableEq (A n)] (hq : ∀ n, 2 ≤ Fintype.card (A n)) :
    Tendsto (fun n : ℕ => (1+(n:ℝ)*((Fintype.card (A n):ℝ)-1)) *
      minimum (A n) n 1 / (Fintype.card (A n):ℝ)^n) atTop (𝓝 1) := by
  simp only [minimum_eq_K]
  exact radius_one_varying _ hq

/-- Existence of actual covers, uniformly in the alphabet size. -/
theorem radius_one_codes (ε : ℝ) (he : 0 < ε) :
    ∃ N : ℕ, ∀ n, N ≤ n → ∀ q : ℕ, 2 ≤ q →
      ∃ C : Finset (Fin n → Fin q), (∀ x, ∃ y ∈ C, hammingDist x y ≤ 1) ∧
        (1+(n:ℝ)*((q:ℝ)-1)) * C.card < (1+ε) * (q:ℝ)^n := by
  obtain ⟨N,h⟩ := radius_one_uniform ε he
  refine ⟨N,fun n hn q hq => ?_⟩
  obtain ⟨C,hC,hc⟩ := (K_spec q n 1).1
  refine ⟨C,hC,?_⟩
  have hp : 0 < q := by omega
  rw [hc, ← div_lt_iff₀ (by positivity)]
  linarith only [(abs_lt.mp (h n hn q hq)).2]

end ACPD.Codes
