import Supplement.Paired.Data
import Supplement.Paired.Limits

/-!
# Connected graphs with identical local degree data and different limits (Section 8.3, Proposition 11)

Both sequences `G_n` and `G'_n` share identical degree sequences, identical
edge counts for every pair of endpoint degrees, and identical joint distributions
of vertex degree and maximum neighbor degree, yet converge to `1` vs
`e^{-c} + (1 - e^{-c})/a < 1`.
-/

noncomputable section
namespace ACPD.Mixed
open Filter Real
open scoped Classical Topology

namespace Paired.Sizes

abbrev vertices (a c : ℝ) (n : ℕ) := V (d n) (l a n) (p a c n)

def graphs (a c : ℝ) (mode : Bool) (n : ℕ) : SimpleGraph (vertices a c n) :=
  graph (d n) (l a n) (p a c n) mode

theorem same_data (a c : ℝ) (n : ℕ) :
    SameDegreeData (graphs a c false n) (graphs a c true n) :=
  data (positive n) _ _

theorem connected_graphs (a c : ℝ) (mode : Bool) (n : ℕ) :
    (graphs a c mode n).Connected :=
  connected (positive n) _ _ _

theorem distinct_limits {a c : ℝ} (ha : 1 < a) (hc : 0 < c) :
    exp (-c) + (1-exp (-c))/a < 1 := by
  have h := exp_lt_one_iff.mpr (neg_neg_of_pos hc)
  have hp := sub_pos.mpr h
  rw [← lt_sub_iff_add_lt', div_lt_iff₀ (zero_lt_one.trans ha)]
  exact lt_mul_of_one_lt_right hp ha

end Paired.Sizes

open Paired.Sizes

/-- Explicit witnesses for the two graph sequences. The same vertex
has the same degree and the same largest neighbor degree in both graphs,
and each unordered endpoint-degree pair occurs equally often. -/
theorem equal_degree_data {a c : ℝ} (ha : 1 < a) (ha' : a < 2) (hc : 0 < c) :
    (∀ n, (graphs a c false n).Connected ∧ (graphs a c true n).Connected ∧
      SameDegreeData (graphs a c false n) (graphs a c true n)) ∧
    Tendsto (fun n => normalizedDominationDensity (graphs a c false n) n)
      atTop (𝓝 1) ∧
    Tendsto (fun n => normalizedDominationDensity (graphs a c true n) n)
      atTop (𝓝 (exp (-c) + (1-exp (-c))/a)) ∧
    exp (-c) + (1-exp (-c))/a < 1 :=
  ⟨fun n => ⟨connected_graphs a c false n, connected_graphs a c true n, same_data a c n⟩,
    first_limit (zero_lt_one.trans ha) ha' hc, second_limit ha hc, distinct_limits ha hc⟩

end ACPD.Mixed
