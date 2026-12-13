import ADCP.Packing.Process

/-!
# Near-complete matching in linear hypergraphs (Section 3, Lemma 1)

Finite matching estimate used by the formalization: with a fixed ambient
`System` of potential degree cap `B` (corresponding to `b_* M` in Section 3),
padded list length `Π = N B`, and random initial live sets `V₀` of size at most
`k N`, if the expected initial quadratic potential `𝔼[Z₀]` is at most `C₀ N B`
(corresponding to `C₀ N M` in eq. (3.1) (`eq:initial-error`)), then `s N`
sequential offers leave at most `ξ N` live vertices in expectation
(`𝔼[|V_{s N}|] ≤ ξ N`). The horizon `s = 2^a` depends only on `k`, `c`, and `ξ`,
while the lower bound on `B` may also depend on `C₀`. In the web application
(`General/Matching/WebPacking.lean`), `B = m M` and `N = m |X|`, and the caller
rescales `c ↦ min(c / m, 1)` and `ξ ↦ ξ / m`.
-/

noncomputable section
open Finset
open scoped BigOperators
namespace ADCP.Packing

def errorFactor (k s : ℕ) (C₀ : ℝ) :=
  Real.exp (2*(k:ℝ)*s) * (C₀ + 4*(k:ℝ)^3*s)

def margin (k s : ℕ) : ℝ := ((k:ℝ)+1)*s

namespace System
variable {V E A : Type} {k N B s : ℕ} {C₀ c : ℝ}
variable [DecidableEq V] [DecidableEq E] [Fintype E] [Nonempty E] [Fintype A] [Nonempty A]
variable (G : System V E k B) (V₀ : A → Finset V)

/-- Expected quadratic potential `𝔼[Z_j]` about the trajectory `D_j`
(Section 3, eq. (3.5) (`eq:deviation`)). -/
def energy (N : ℕ) (c : ℝ) (j : ℕ) : ℝ :=
  G.avg V₀ j fun u => G.err u (target k (N*B) (c*B) j)

variable (hs : ∀ a, (V₀ a).card ≤ k*N)
  (hk : 1 ≤ k) (hn : 2*k ≤ N) (hB : 0 < B)
  (hP : Fintype.card E = N*B) (hBN : B ≤ N)
  (hc : 0 < c) (hc' : c ≤ 1)
  (h₀ : (𝔼 a, G.err (V₀ a) (c*B)) ≤ C₀ * N * B)

include hs hk hn hB hP hBN hc hc' h₀
theorem energy_estimate (hC : 0 ≤ C₀) {j : ℕ} (hj : j ≤ s*N) :
    G.energy V₀ N c j ≤ errorFactor k s C₀ * N * B := by
  have hn₀ : 0 < N := hB.trans_le hBN
  let r := 1 + 2*(k:ℝ)/N
  let w := 4*(k:ℝ)^3*B
  have hr : 1 ≤ r := le_add_of_nonneg_right (by positivity)
  have hw : 0 ≤ w := by unfold w; positivity
  have hall (i : ℕ) : G.energy V₀ N c i ≤ r^i * (C₀*N*B + i*w) := by
    induction i with
    | zero =>
      simpa only [energy, target, avg_zero, pow_zero, one_mul, Nat.cast_zero, zero_mul,
        add_zero] using h₀
    | succ i ih =>
      have hd := target_bounds hk hn hB hc hc' i
      have h := G.error_step V₀ hs hk hB hP hBN _ hd.1.le hd.2.1 i
      calc
        _ ≤ r * G.energy V₀ N c i + w := by
          simp only [energy, target, Nat.cast_mul]
          exact h
        _ ≤ r * (r^i * (C₀*N*B + i*w)) + r^(i+1) * w := by
          have hr' : 0 ≤ r := le_trans zero_le_one hr
          exact add_le_add (mul_le_mul_of_nonneg_left ih hr') (le_mul_of_one_le_left hw
            (one_le_pow₀ hr))
        _ = _ := by rw [Nat.cast_succ, pow_succ]; ring
  calc
    _ ≤ r^j * (C₀*N*B + j*w) := hall j
    _ ≤ Real.exp (2*(k:ℝ)*s) * (C₀*N*B + (s*(N:ℝ))*w) := by
      have hrf : r^j ≤ Real.exp (2*(k:ℝ)*s) :=
        finite_growth (by positivity) hn₀ hj
      have hj' : (j:ℝ) ≤ s*(N:ℝ) := by exact_mod_cast hj
      gcongr
    _ = _ := by unfold w errorFactor; ring

theorem pop_decrement (hC : 0 ≤ C₀) (hs₀ : 0 < s)
    (hLarge : (margin k s)^2 * errorFactor k s C₀ ≤ B) {j : ℕ} (hj : j ≤ s*N) :
    G.pop V₀ (j+1) + target k (N*B) (c*B) j / (N*(B:ℝ)) * G.pop V₀ j ≤
      G.pop V₀ j + 1 / (s:ℝ) := by
  have hn₀ : 0 < N := hB.trans_le hBN
  let a := margin k s
  let D_j := target k (N*B) (c*B) j
  have ha : 0 < a := by unfold a margin; positivity
  have h₁ : (B/a:ℝ) * G.pop V₀ j ≤ (B/a:ℝ) * ((k:ℝ)*N) := by
    have hp := G.pop_bound V₀ hs j
    gcongr
  have h₂ : (a/B:ℝ) * G.energy V₀ N c j ≤ (B/a:ℝ) * N := by
    calc
      _ ≤ (a/B:ℝ) * (errorFactor k s C₀ * N * B) :=
        mul_le_mul_of_nonneg_left (G.energy_estimate V₀ hs hk hn hB hP hBN hc hc' h₀ hC hj)
          (by positivity)
      _ ≤ _ := by
        have hl' : a^2 * errorFactor k s C₀ ≤ B := hLarge
        have hz := mul_le_mul_of_nonneg_right hl' (Nat.cast_nonneg (α := ℝ) N)
        field_simp
        first | linarith only [hz] | exact hl'
  have he : (B/a:ℝ) * ((k:ℝ)*N) + (B/a:ℝ)*N = (N*(B:ℝ)) / s := by
    unfold a margin
    field_simp
  have step := G.pop_step V₀ j D_j a ha hB
  rw [hP, Nat.cast_mul] at step
  change G.pop V₀ (j+1) + D_j / (N*(B:ℝ)) * G.pop V₀ j ≤ _
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (N:ℝ)*B)
  rw [mul_add, ← mul_assoc _ (D_j / _), mul_div_cancel₀ _ (by positivity), mul_add,
    ← mul_div_assoc, mul_one]
  unfold energy at h₂
  unfold D_j at *
  linarith only [step,h₁,h₂,he]

theorem cumulative (hC : 0 ≤ C₀) (hs₀ : 0 < s)
    (hLarge : (margin k s)^2 * errorFactor k s C₀ ≤ B) :
    (∑ j ∈ range (s*N), target k (N*B) (c * B) j / (N*(B:ℝ))) * G.pop V₀ (s*N)
      ≤ ((k:ℝ)+1)*N := by
  have hh (j : ℕ) (hj : j ∈ range (s*N)) :
      target k (N*B) (c * B) j / (N*(B:ℝ)) * G.pop V₀ (s*N) ≤
        1/(s:ℝ) - (G.pop V₀ (j+1) - G.pop V₀ j) := by
    have hjj := (mem_range.mp hj).le
    have hrec := G.pop_decrement V₀ hs hk hn hB hP hBN hc hc' h₀ hC hs₀ hLarge hjj
    have hd := (target_bounds hk hn hB hc hc' j).1
    apply le_trans (mul_le_mul_of_nonneg_left (G.pop_antitone V₀ hjj)
        (div_nonneg hd.le (by positivity)))
    linarith only [hrec]
  have hsum := sum_le_sum hh
  rw [← sum_mul, sum_sub_distrib, sum_range_sub, sum_const, card_range, nsmul_eq_mul,
    Nat.cast_mul, show (s:ℝ) * N * (1 / s) = N by field_simp] at hsum
  have hnon : 0 ≤ G.pop V₀ (s*N) := G.avg_nonneg _ _ (by intro u; positivity)
  linarith only [hsum, hnon, G.pop_bound V₀ hs 0]

/-- Finite random greedy matching bound with all parameters explicit (`|V₀| ≤ k N`,
potential degree cap `B`, padded length `Π = N B`; Section 3, Lemma 1). -/
theorem small_population {a : ℕ} {ξ : ℝ} (hξ : 0 < ξ) (hC : 0 ≤ C₀)
    (ha : (k:ℝ)+1 ≤ ξ * (a * (c / (1+4*k))))
    (hLarge : (margin k (2^a))^2 * errorFactor k (2^a) C₀ ≤ B) :
    G.pop V₀ (2^a * N) ≤ ξ * N := by
  have hcum := G.cumulative V₀ hs hk hn hB hP hBN hc hc' h₀ hC (by positivity) hLarge
  have hsum := target_sum hk hn hB hc hc' a
  have hpos : 0 < (a:ℝ) * (c / (1+4*k)) :=
    pos_of_mul_pos_right ((by positivity : 0 < (k:ℝ)+1).trans_le ha) hξ.le
  have hpop : 0 ≤ G.pop V₀ (2^a*N) := G.avg_nonneg _ _ (by intro u; positivity)
  apply le_of_mul_le_mul_left _ hpos
  calc
    _ ≤ ((k:ℝ)+1)*N := (mul_le_mul_of_nonneg_right hsum hpop).trans hcum
    _ ≤ ξ * (a * (c / (1+4*k))) * N :=
      mul_le_mul_of_nonneg_right ha (by positivity)
    _ = _ := by ring

end System

/-- Choose a dyadic horizon `s = 2^a` depending only on `k`, `c`, and `ξ` (Section 3, Lemma 1). -/
theorem choose_horizon (k : ℕ) {c ξ : ℝ} (hc : 0 < c) (hξ : 0 < ξ) :
    ∃ a : ℕ, (k:ℝ)+1 ≤ ξ * (a * (c / (1+4*k))) := by
  obtain ⟨a, ha⟩ := exists_nat_gt (((k:ℝ)+1) / (ξ * (c / (1+4*k))))
  exact ⟨a, by linarith only [(div_lt_iff₀ (by positivity)).mp ha]⟩

end ADCP.Packing
