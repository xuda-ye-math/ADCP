import Mixed.Examples.Hamming
import Mixed.Surplus.Criterion

/-!
# Direct statements of the paper's finite bounds, Hamming corollary, and gap criterion

Matches Proposition 3 (`prescribed_suffixes`), Proposition 4 (`finite_cap`),
Corollary 3(b) (`hamming_small_max`), and Theorem 7 (`gap_criterion`).
-/

noncomputable section
namespace ADCP.Mixed
open Finset Factor Filter
open scoped Classical BigOperators Topology

theorem prescribed_suffixes (ε : ℝ) (he : 0 < ε) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ D : ℝ, 1 ≤ D → ∀ L : List Factor, Limited L D →
      ∀ (B : Factor) (S : Finset B.V),
        ((chain L).box B).coverFraction (univ ×ˢ S) ≤
          (1+ε)/(1+(chain L).mean) * (S.card / (Fintype.card B.V:ℝ)) +
          C*(D/(1+(chain L).mean))^k * B.coverFraction S := by
  obtain ⟨C, hC, h⟩ := demand_bound ε he k
  exact ⟨C, hC, fun D hD L hL B S => h D hD L hL (reserve B S)⟩

theorem finite_cap (ε : ℝ) (he : 0 < ε) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ D : ℝ, 1 ≤ D → ∀ L : List Factor,
      (∀ A ∈ L, ∀ x, A.deg x ≤ D) →
      (1+(chain L).mean)/(1+(chain L).mean+D) ≤ (chain L).density ∧
      (chain L).density ≤ 1+ε + C*(1+(chain L).mean)*(D/(1+(chain L).mean))^k := by
  obtain ⟨C, hC, h⟩ := density_limited ε he k
  refine ⟨C,hC,fun D hD L hc => ⟨?_,?_⟩⟩
  · have h₀ : 0 < 1+(chain L).mean := by linarith [(chain L).mean_nonneg]
    have hd := zero_le_one.trans hD
    have hl := (div_le_iff₀' (by positivity : 0 < 1+(chain L).mean+D)).mpr (lower_chain L hd hc)
    simpa only [density, ← mul_div_assoc, mul_one] using mul_le_mul_of_nonneg_left hl h₀.le
  · rw [mul_assoc C]
    exact h D hD L (limited_of_cap hc)

theorem gap_forces_growth (L : List Factor) :
    (chain L).mean^2/energy L - Real.log (1+(chain L).mean) ≤ (chain L).mean := by
  have hm := (chain L).mean_nonneg
  have he : (chain L).mean ≤ energy L := by
    rw [← sub_nonneg, ← expect_wordExcess]
    exact expect_nonneg fun x _ => wordExcess_nonneg _ x
  refine (sub_le_self _ (Real.log_nonneg (le_add_of_nonneg_right hm))).trans ?_
  rcases (hm.trans he).eq_or_lt with h | h
  · rw [← h,div_zero]
    exact hm
  rw [div_le_iff₀ h,sq]
  exact mul_le_mul_of_nonneg_left he hm

/-- Theorem 7 (Section 8, eq. (8.2) (`eq:gap`)): under the second-moment gap
`d̄(H)^2 / E₂(H) - log(1 + d̄(H)) → +∞`, `D(H) → 1` holds iff `S_δ(H) → 0` for every `δ > 0`. -/
theorem gap_criterion {ι : Type*} {l : Filter ι} {L : ι → List Factor}
    (h : Tendsto (fun n => (chain (L n)).mean^2/energy (L n) -
        Real.log (1+(chain (L n)).mean)) l atTop) :
    Tendsto (fun n => (chain (L n)).density) l (𝓝 1) ↔
    ∀ δ : ℝ, 0 < δ → Tendsto (fun n => surplusAt (L n) δ) l (𝓝 0) :=
  surplus_criterion_energy (tendsto_atTop_mono (fun n => gap_forces_growth (L n)) h) h

/-- Corollary 3(b) (Section 6.2, eq. (6.15) (`eq:hamming`)): mixed Hamming graphs `K_{q₁} □ ⋯ □ K_{q_n}`
satisfy `D(H) → 1` whenever `max_i (q_i - 1) / (1 + d̄(H)) → 0`. -/
theorem hamming_small_max {ι : Type*} {l : Filter ι} {I : ι → Type} [∀ n, Fintype (I n)]
    (q : ∀ n, I n → ℕ) (hq : ∀ n i, 0 < q n i)
    (hsmall : Tendsto (fun n =>
      (↑(univ.sup fun i => q n i - 1) : ℝ) / (1+∑ i, ((q n i : ℝ) - 1))) l (𝓝 0)) :
    Tendsto (fun n =>
      (1 + ∑ i, ((q n i : ℝ) - 1)) * dominationNumber (hammingGraph (q n)) /
        (∏ i, (q n i : ℝ))) l (𝓝 1) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨K,hK,hbound⟩ := uniform_mixed_hamming_density ε hε
  have hk : 0 < K := zero_lt_one.trans_le hK
  filter_upwards [hsmall.eventually_le_const (show (0:ℝ) < 1 / (2*K) by positivity)] with n hn
  rw [Real.dist_eq]
  refine hbound (I n) (q n) (hq n) fun i => ?_
  have hd (j : I n) (_ : j ∈ univ) : 0 ≤ (q n j : ℝ) - 1 :=
    sub_nonneg.mpr (by exact_mod_cast hq n j)
  have hnn := sum_nonneg hd
  by_cases he : q n i = 1
  · simpa [he] using hnn
  have hi : (1:ℝ) ≤ (q n i:ℝ) - 1 := by
    rw [le_sub_iff_add_le]
    have : 2 ≤ q n i := by have := hq n i; omega
    norm_num
    exact_mod_cast this
  have hs := hi.trans (single_le_sum hd (mem_univ i))
  have hu : (q n i:ℝ) - 1 ≤ (↑(univ.sup fun j => q n j - 1) : ℝ) := by
    rw [← Nat.cast_one (R := ℝ), ← Nat.cast_sub (hq n i)]
    exact Nat.cast_le.mpr (le_sup (f := fun j => q n j - 1) (mem_univ i))
  rw [div_le_div_iff₀ (by linarith) (by positivity)] at hn
  linarith only [hs,hn,mul_le_mul_of_nonneg_left hu hk.le]

end ADCP.Mixed
