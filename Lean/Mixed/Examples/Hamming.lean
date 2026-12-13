import Mixed.Examples.HammingBound

/-!
# Uniform covering density of Hamming graphs

The order of the alphabet can depend arbitrarily on the dimension.
With a different alphabet in each coordinate, the same limit holds
when the largest individual degree is negligible compared with the
sum of the degrees.
-/

noncomputable section
namespace ACPD.Mixed
open Filter Finset Factor
open scoped Classical BigOperators Topology Asymptotics

/-- One dimension threshold works for all alphabet sizes simultaneously. -/
theorem uniform_hamming_density (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ q : ℕ, 2 ≤ q →
      |(1 + (n : ℝ) * ((q : ℝ) - 1)) * dominationNumber (boxPower (⊤ : SimpleGraph (Fin q)) n) /
        (q : ℝ)^n - 1| < ε := by
  obtain ⟨K,_,hK⟩ := Hamming.uniform_complete ε hε
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop K)] with n hn
  intro q hq
  let : Nonempty (Fin q) := Fin.pos_iff_nonempty.mp (by omega)
  let A := ofGraph (⊤ : SimpleGraph (Fin q))
  have hA : A.G = ⊤ := rfl
  have hL : ∀ B ∈ List.replicate n A, B.G = ⊤ := by
    intro B hB
    rw [(List.mem_replicate.mp hB).2]
    exact hA
  have hs : ∀ B ∈ List.replicate n A, K * B.mean ≤ (chain (List.replicate n A)).mean := by
    intro B hB
    rw [(List.mem_replicate.mp hB).2, mean_replicate]
    exact mul_le_mul_of_nonneg_right hn A.mean_nonneg
  have h := hK _ hL hs
  rw [density_replicate, normalizedDominationDensity, ← mean_eq_average A, mean_complete hA] at h
  simpa only [A, ofGraph, Fintype.card_fin] using h

/-- There is no growth or monotonicity restriction on the alphabet size. -/
theorem varying_hamming_density (q : ℕ → ℕ) (hq : ∀ n, 2 ≤ q n) :
    Tendsto (fun n : ℕ =>
      (1 + (n : ℝ) * ((q n : ℝ) - 1)) * dominationNumber (boxPower (⊤ : SimpleGraph (Fin (q n))) n) /
        (q n : ℝ)^n) atTop (𝓝 1) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [uniform_hamming_density ε hε] with n hn
  rw [Real.dist_eq]
  exact hn (q n) (hq n)

/-- A word graph with possibly different alphabet sizes at each position.
An edge changes exactly one letter. -/
def hammingGraph {I : Type} (q : I → ℕ) : SimpleGraph (∀ i, Fin (q i)) where
  Adj x y := ∃ i, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  symm.symm x y := by
    rintro ⟨i,hi,h⟩
    exact ⟨i,hi.symm,fun j hj => (h j hj).symm⟩
  loopless.irrefl x := by
    rintro ⟨i,hi,_⟩
    exact hi rfl

/-- The threshold depends only on the requested precision. For each
coordinate its degree times the threshold must fit in the total degree. -/
theorem uniform_mixed_hamming_density (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (I : Type) [Fintype I] (q : I → ℕ), (∀ i, 0 < q i) →
      (∀ i, K * ((q i : ℝ) - 1) ≤ ∑ j, ((q j : ℝ) - 1)) →
      |(1 + ∑ i, ((q i : ℝ) - 1)) * dominationNumber (hammingGraph q) /
        (∏ i, (q i : ℝ)) - 1| < ε := by
  obtain ⟨K,hK,h⟩ := Hamming.uniform_complete ε hε
  refine ⟨K,hK,?_⟩
  intro I fI q hq hs
  let : ∀ i, Nonempty (Fin (q i)) := fun i => Fin.pos_iff_nonempty.mp (hq i)
  let A := fun i => ofGraph (⊤ : SimpleGraph (Fin (q i)))
  have hA (i) : (A i).G = ⊤ := rfl
  have hc (i) : Fintype.card (A i).V = q i := Fintype.card_fin (q i)
  have hm (i) : (A i).mean = (q i : ℝ) - 1 := by rw [mean_complete (hA i), hc]
  have ht : (bundle A).mean = ∑ i, ((q i : ℝ) - 1) := by simp_rw [mean_bundle, hm]
  have hL : ∀ B ∈ familyList A, B.G = ⊤ := by
    intro B hB
    obtain ⟨i,rfl⟩ := mem_familyList.mp hB
    exact hA i
  have hu : ∀ B ∈ familyList A, K * B.mean ≤ (chain (familyList A)).mean := by
    intro B hB
    obtain ⟨i,rfl⟩ := mem_familyList.mp hB
    rw [← (bundle_familyList A).mean, ht, hm]
    exact hs i
  have hd := h _ hL hu
  rw [← (bundle_familyList A).density, Factor.density, ht, frac, card_bundle,
    Nat.cast_prod, ← mul_div_assoc] at hd
  simp_rw [hc] at hd
  exact hd

/-- The index set and every alphabet may vary. The largest degree divided
by the total degree must tend to zero. If all alphabets in one product
are singletons, both degrees are zero and its density is exactly one. -/
theorem varying_mixed_hamming_density {I : ℕ → Type} [∀ n, Fintype (I n)]
    (q : ∀ n, I n → ℕ) (hq : ∀ n i, 0 < q n i)
    (hsmall : Tendsto (fun n =>
      (↑(univ.sup fun i => q n i - 1) : ℝ) / (∑ i, ((q n i : ℝ) - 1))) atTop (𝓝 0)) :
    Tendsto (fun n =>
      (1 + ∑ i, ((q n i : ℝ) - 1)) * dominationNumber (hammingGraph (q n)) /
        (∏ i, (q n i : ℝ))) atTop (𝓝 1) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨K,hK,hbound⟩ := uniform_mixed_hamming_density ε hε
  have hk : 0 < K := zero_lt_one.trans_le hK
  filter_upwards [hsmall.eventually_lt_const (one_div_pos.mpr hk)] with n hn
  rw [Real.dist_eq]
  refine hbound (I n) (q n) (hq n) fun i => ?_
  let t := ∑ j, ((q n j : ℝ) - 1)
  have hd (j : I n) (_ : j ∈ univ) : 0 ≤ (q n j : ℝ) - 1 :=
    sub_nonneg.mpr (by exact_mod_cast hq n j)
  rcases (sum_nonneg hd : 0 ≤ t).eq_or_lt with ht | ht
  · have hz : (q n i : ℝ) - 1 ≤ 0 := (single_le_sum hd (mem_univ i)).trans_eq ht.symm
    exact (mul_nonpos_of_nonneg_of_nonpos hk.le hz).trans_eq ht
  · have hsup : (q n i : ℝ) - 1 ≤ (↑(univ.sup fun j => q n j - 1) : ℝ) := by
      rw [← Nat.cast_one (R := ℝ), ← Nat.cast_sub (hq n i)]
      exact Nat.cast_le.mpr (le_sup (f := fun j => q n j - 1) (mem_univ i))
    have hl := hsup.trans_lt ((div_lt_iff₀ ht).mp hn)
    rw [one_div, ← div_eq_inv_mul] at hl
    exact ((lt_div_iff₀' hk).mp hl).le

end ACPD.Mixed
