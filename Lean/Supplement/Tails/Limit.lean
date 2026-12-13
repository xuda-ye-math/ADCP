import Supplement.Tails.Upper
import Supplement.Tails.Lower

/-!
# One-sided estimates for varying lists of factors

Control of the first-moment tails gives an upper bound. Control of
neighboring degrees in probability gives the complementary lower bound.
The two hypotheses can be imposed separately.
-/

noncomputable section
namespace ADCP.Mixed
open Factor Filter
open scoped Topology

variable {ι : Type*} {l : Filter ι} {L : ι → List Factor}

/-- Every positive relative tail allowance is met eventually for some
fixed threshold, independent of the index of the product. -/
def SmallDegreeTails (L : ι → List Factor) (l : Filter ι) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ D : ℝ, 1 ≤ D ∧
    ∀ᶠ i in l, degreeTail (L i) D ≤ δ * (chain (L i)).mean

/-- The largest neighboring degree is small compared with the total mean
in probability under the uniform law on the product. -/
def SmallNeighborJumps (L : ι → List Factor) (l : Filter ι) : Prop :=
  ∀ δ : ℝ, 0 < δ → Tendsto (fun i =>
    jumpTail (L i) (δ * (chain (L i)).mean)) l (𝓝 0)

/-- Only the first-moment tail enters the asymptotic upper bound. -/
theorem degree_tail_upper (hm : Tendsto (fun i => (chain (L i)).mean) l atTop)
    (ht : SmallDegreeTails L l) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ i in l, (chain (L i)).density < 1 + ε := by
  obtain ⟨δ,hδ,h⟩ := uniform_degree_tail_upper ε he
  obtain ⟨D,hD,hcut⟩ := ht δ hδ
  obtain ⟨M,_,hc⟩ := h D hD
  filter_upwards [hcut,hm.eventually (eventually_ge_atTop M)] with i h₁ h₂
  exact hc (L i) h₂ h₁

/-- This direction does not require the degree tail condition. -/
theorem neighbor_jump_lower (hj : SmallNeighborJumps L l) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ i in l, 1 - ε < (chain (L i)).density := by
  obtain ⟨δ,hδ,h⟩ := uniform_jump_tail_lower ε he
  filter_upwards [(hj δ hδ).eventually_le_const hδ] with i hi
  exact h (L i) hi

theorem density_of_tails (hm : Tendsto (fun i => (chain (L i)).mean) l atTop)
    (ht : SmallDegreeTails L l) (hj : SmallNeighborJumps L l) :
    Tendsto (fun i => (chain (L i)).density) l (𝓝 1) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  filter_upwards [degree_tail_upper hm ht he,neighbor_jump_lower hj he] with i hu hl
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith only [hu,hl]

end ADCP.Mixed
