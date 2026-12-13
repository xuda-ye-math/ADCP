import Covering.Limit

/-!
# Three non-prime-power alphabets

For each of 6, 10 and 12 the statement includes both its arithmetic
property and the limit of the optimal covering density.
-/

noncomputable section
namespace ADCP.Codes
open Filter
open scoped Topology

private theorem two_primes {q p : ℕ} (he : 2 ∣ q) (hp : Nat.Prime p)
    (hd : p ∣ q) (hn : p ≠ 2) : ¬ IsPrimePow q := by
  intro h
  have hu := isPrimePow_iff_unique_prime_dvd.mp h
  exact hn (hu.unique ⟨hp,hd⟩ ⟨Nat.prime_two,he⟩)

theorem non_prime_power_examples {q : ℕ} (hq : q = 6 ∨ q = 10 ∨ q = 12) :
    ¬ IsPrimePow q ∧
    Tendsto (fun n : ℕ => (1+(n:ℝ)*((q:ℝ)-1)) * K q n 1 / (q:ℝ)^n)
      atTop (𝓝 1) := by
  refine ⟨?_, radius_one_limit q (by omega)⟩
  rcases hq with rfl | rfl | rfl
  · exact two_primes (p := 3) (by decide) (by decide) (by decide) (by decide)
  · exact two_primes (p := 5) (by decide) (by decide) (by decide) (by decide)
  · exact two_primes (p := 3) (by decide) (by decide) (by decide) (by decide)

theorem six_letters :
    Tendsto (fun n : ℕ => (1+5*(n:ℝ)) * K 6 n 1 / (6:ℝ)^n) atTop (𝓝 1) := by
  refine (radius_one_limit 6 (by decide)).congr fun n => ?_
  rw [show ((6:ℕ):ℝ) = 6 by norm_num]
  ring

end ADCP.Codes
