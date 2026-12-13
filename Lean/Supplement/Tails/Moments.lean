import Supplement.Tails.PowerBound
import Supplement.Tails.Statements

/-!
# Uniform domination estimates under a moment bound above order two

The same threshold on the total mean works for every list with the given
moment parameters. In particular the factor orders and the number of
factors can both vary along an arbitrary filter.
-/

noncomputable section
namespace ADCP.Mixed
open Factor Filter
open scoped Topology

/-- A single threshold for the total mean, depending only on p, C and
the requested error, suffices under a moment bound of order 2 + p. -/
theorem uniform_moment_density {p : ℝ} (hp : 0 < p) (C ε : ℝ) (he : 0 < ε) :
    ∃ M : ℝ, 0 < M ∧ ∀ L : List Factor, M ≤ (chain L).mean →
      degreeMoment L (2+p) ≤ C * (chain L).mean → |(chain L).density - 1| < ε := by
  obtain ⟨η,hη,hu⟩ := uniform_degree_tail_upper ε he
  obtain ⟨D,hD,ht⟩ := moment_degree_cutoff hp C hη
  obtain ⟨M,hM,h₁⟩ := hu D hD
  obtain ⟨δ,hδ,hl⟩ := uniform_jump_tail_lower ε he
  obtain ⟨N,_,h₂⟩ := moment_jump_cutoff hp C hδ hδ
  refine ⟨max M N, hM.trans_le (le_max_left _ _),?_⟩
  intro L hL hm
  obtain ⟨hm₁,hm₂⟩ := max_le_iff.mp hL
  rw [abs_lt]
  constructor
  · linarith only [hl L (h₂ L hm₂ hm)]
  linarith only [h₁ L hm₁ (ht L hm)]

variable {ι : Type*} {l : Filter ι} {L : ι → List Factor} {p C : ℝ}

/-- The moment hypothesis implies both of the separate tail conditions. -/
theorem tails_of_moment (hp : 0 < p) (hm : Tendsto (fun i => (chain (L i)).mean) l atTop)
    (h : ∀ᶠ i in l, degreeMoment (L i) (2+p) ≤ C * (chain (L i)).mean) :
    SmallDegreeTails L l ∧ SmallNeighborJumps L l := by
  constructor
  · intro η hη
    obtain ⟨D,hD,ht⟩ := moment_degree_cutoff hp C hη
    exact ⟨D,hD,h.mono fun i hi => ht (L i) hi⟩
  intro δ hδ
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  obtain ⟨M,_,hj⟩ := moment_jump_cutoff hp C hδ (by positivity : 0 < ε/2)
  filter_upwards [hm.eventually (eventually_ge_atTop M),h] with i hM hi
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (jumpTail_nonneg _ _)]
  exact (hj (L i) hM hi).trans_lt (by linarith only [he])

/-- The normalized domination number converges to one if a fixed real
moment above two is eventually at most a constant times the total mean. -/
theorem varying_moment_density (hp : 0 < p) (hm : Tendsto (fun i => (chain (L i)).mean) l atTop)
    (h : ∀ᶠ i in l, degreeMoment (L i) (2+p) ≤ C * (chain (L i)).mean) :
    Tendsto (fun i => (chain (L i)).density) l (𝓝 1) := by
  obtain ⟨ht,hj⟩ := tails_of_moment hp hm h
  exact density_of_tails hm ht hj

end ADCP.Mixed
