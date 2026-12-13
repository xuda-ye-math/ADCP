import Mixed.Reserve.Bound
import Mixed.Product.Lower

/-! # Uniform density estimates for bounded-degree Cartesian products (Section 5.2, Theorem 1) -/

noncomputable section
namespace ACPD.Mixed
open Finset
open scoped Classical BigOperators
open Factor Filter
open scoped Topology

theorem density_limited (ε : ℝ) (he : 0 < ε) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ D : ℝ, 1 ≤ D → ∀ L : List Factor, Limited L D →
      (chain L).density ≤ 1 + ε +
        C * ((1+(chain L).mean)*(D/(1+(chain L).mean))^k) := by
  obtain ⟨C,hC,hh⟩ := reserve_limited ε he k
  refine ⟨C,hC,fun D hD L hL => ?_⟩
  have h := hh D hD L hL unit
  rw [(box_unit _).frac] at h
  have ht : 0 < 1+(chain L).mean := by linarith [(chain L).mean_nonneg]
  refine (mul_le_mul_of_nonneg_left h ht.le).trans ?_
  rw [mul_add, mul_div_cancel₀ _ ht.ne', ← mul_assoc (1+_)]
  refine add_le_add le_rfl ?_
  exact (mul_le_mul_of_nonneg_left unit.frac_le_one (by positivity)).trans_eq (by ring)

theorem density_lower_cap {D : ℝ} (hD : 0 ≤ D) (L : List Factor)
    (h : ∀ A ∈ L, ∀ x, A.deg x ≤ D) :
    1-D/(1+(chain L).mean) ≤ (chain L).density := by
  have ht : 0 < 1+(chain L).mean := by linarith [(chain L).mean_nonneg]
  have h₀ : 0 < 1+(chain L).mean+D := by positivity
  have hl := (div_le_iff₀' h₀).mpr (lower_chain L hD h)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hl ht.le)
  field_simp
  nlinarith only [sq_nonneg D]

theorem uniform_chain_scale (ε : ℝ) (he : 0 < ε) (k : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ D : ℝ, 1 ≤ D → ∀ L : List Factor,
      (∀ A ∈ L, ∀ x, A.deg x ≤ D) →
      (1+(chain L).mean)*(D/(1+(chain L).mean))^k < δ →
      |(chain L).density-1| < ε := by
  obtain ⟨C,hC,hh⟩ := density_limited (ε/2) (by positivity) k
  refine ⟨min (ε^k) ((ε/2)/C), by positivity, fun D hD L hl hsmall => ?_⟩
  obtain ⟨ha,hb⟩ := lt_min_iff.mp hsmall
  have ht : 1 ≤ 1+(chain L).mean := le_add_of_nonneg_right (mean_nonneg _)
  have hr : D/(1+(chain L).mean) < ε := by
    by_contra! h
    exact ha.not_ge ((pow_le_pow_left₀ he.le h k).trans
      (le_mul_of_one_le_left (by positivity) ht))
  have h₁ := density_lower_cap (zero_le_one.trans hD) L hl
  have h₂ := hh D hD L (limited_of_cap hl)
  rw [lt_div_iff₀' hC] at hb
  rw [abs_lt]
  constructor <;> linarith only [hr,h₁,h₂,hb]

/-- Uniform convergence `|D(H) - 1| < ε` for factor lists of maximum degree at most `Δ ≥ 1`
whenever `Λ = d̄(H) ≥ Λ₀` (Section 5.2, Theorem 1). -/
theorem uniform_chain_density (Δ ε : ℝ) (hΔ : 1 ≤ Δ) (he : 0 < ε) :
    ∃ Λ₀ : ℝ, 0 < Λ₀ ∧ ∀ L : List Factor, (∀ A ∈ L, ∀ x, A.deg x ≤ Δ) →
      Λ₀ ≤ (chain L).mean → |(chain L).density-1| < ε := by
  obtain ⟨δ,hδ,h⟩ := uniform_chain_scale ε he 2
  refine ⟨Δ^2/δ, by positivity, fun L hl hm => h Δ hΔ L hl ?_⟩
  have ht : 0 < 1+(chain L).mean := by linarith [(chain L).mean_nonneg]
  rw [show (1+(chain L).mean)*(Δ/(1+(chain L).mean))^2 = Δ^2/(1+(chain L).mean)
    by field_simp]
  rw [div_lt_iff₀' ht, ← div_lt_iff₀ hδ]
  linarith

theorem varying_chain_scale {ι : Type*} {l : Filter ι} (H : ι → List Factor)
    (D : ι → ℝ) (k : ℕ) (hD : ∀ᶠ n in l, 1 ≤ D n)
    (hc : ∀ᶠ n in l, ∀ A ∈ H n, ∀ x, A.deg x ≤ D n)
    (hs : Tendsto (fun n => (1+(chain (H n)).mean)*
      (D n/(1+(chain (H n)).mean))^k) l (𝓝 0)) :
    Tendsto (fun n => (chain (H n)).density) l (𝓝 1) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  obtain ⟨δ,hδ,h⟩ := uniform_chain_scale ε he k
  filter_upwards [hD,hc,hs.eventually_lt_const hδ] with n hd hcap hsmall
  rw [Real.dist_eq]
  exact h (D n) hd (H n) hcap hsmall

theorem varying_chain_density {ι : Type*} {l : Filter ι} (H : ι → List Factor)
    (Δ : ℝ) (hΔ : 1 ≤ Δ) (hc : ∀ᶠ n in l, ∀ A ∈ H n, ∀ x, A.deg x ≤ Δ)
    (hm : Tendsto (fun n => (chain (H n)).mean) l atTop) :
    Tendsto (fun n => (chain (H n)).density) l (𝓝 1) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  obtain ⟨Λ₀,_,h⟩ := uniform_chain_density Δ ε hΔ he
  filter_upwards [hc,hm.eventually (eventually_ge_atTop Λ₀)] with n hcap hlarge
  rw [Real.dist_eq]
  exact h _ hcap hlarge

/-- Theorem 1 (Section 5.2, eq. (5.10) (`eq:thm-products`)): for every fixed degree cap `Δ ≥ 1` and `ε > 0`,
there exists a threshold `Λ₀ > 0` such that every finite Cartesian product of graphs
with factor maximum degrees at most `Δ` and total mean degree `Λ = ∑_i d̄(G_i) ≥ Λ₀`
satisfies `|D(H) - 1| < ε`. -/
theorem uniform_mixed_density (Δ ε : ℝ) (hΔ : 1 ≤ Δ) (he : 0 < ε) :
    ∃ Λ₀ : ℝ, 0 < Λ₀ ∧ ∀ (I : Type) [Fintype I] [DecidableEq I] (A : I → Factor),
      (∀ i x, (A i).deg x ≤ Δ) → Λ₀ ≤ ∑ i, (A i).mean →
      |(1+∑ i, (A i).mean) * dominationNumber (bundle A).G /
        (∏ i, (Fintype.card (A i).V : ℝ)) - 1| < ε := by
  obtain ⟨Λ₀,hΛ₀,hh⟩ := uniform_chain_density Δ ε hΔ he
  refine ⟨Λ₀,hΛ₀,?_⟩
  intro I fI dI A hc hm
  have hl : ∀ B ∈ familyList A, ∀ x, B.deg x ≤ Δ := by
    intro B hB
    obtain ⟨i,rfl⟩ := mem_familyList.mp hB
    exact hc i
  rw [← mean_bundle, (bundle_familyList A).mean] at hm
  have h := hh _ hl hm
  rw [← (bundle_familyList A).density, Factor.density, mean_bundle, Factor.frac, card_bundle,
    Nat.cast_prod, ← mul_div_assoc] at h
  exact h

theorem varying_mixed_density {ι : Type*} {l : Filter ι} {I : ι → Type}
    [∀ n, Fintype (I n)] [∀ n, DecidableEq (I n)] (A : ∀ n, I n → Factor)
    (Δ : ℝ) (hΔ : 1 ≤ Δ) (hc : ∀ᶠ n in l, ∀ i x, (A n i).deg x ≤ Δ)
    (hm : Tendsto (fun n => ∑ i, (A n i).mean) l atTop) :
    Tendsto (fun n => (1+∑ i, (A n i).mean) * dominationNumber (bundle (A n)).G /
      (∏ i, (Fintype.card (A n i).V : ℝ))) l (𝓝 1) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  obtain ⟨Λ₀,_,h⟩ := uniform_mixed_density Δ ε hΔ he
  filter_upwards [hc,hm.eventually (eventually_ge_atTop Λ₀)] with n hcap hlarge
  rw [Real.dist_eq]
  exact h _ (A n) hcap hlarge

end ACPD.Mixed
