import Supplement.Reduction.Initial
import Supplement.Reduction.Uniform
import Supplement.Statements
import Supplement.Supremum.Nonattainment
import Supplement.Infimum.Nonattainment
import Supplement.HubExamples
import Supplement.Bridge.Examples
import Supplement.Spectrum.Values
import Supplement.Tails.Moments

/-!
# Finite estimates, examples and consequences

This library depends on the mixed-product construction. The other five
libraries (`ACPD`, `Power`, `General`, `Mixed`, and `Covering`) are independent
of `Supplement`.

* `Reduction` matches the initial collision constant and the order of
  quantifiers in the reduction lemma. `Statements` gives direct forms
  of the partial cover bound, the degree cap and the surplus criterion.
* `Sum`, `Cubes`, `Supremum` and `Infimum` treat attainment of extremal values.
* `Hubs`, `Trees` and `Paired` give varying trees, examples with the same
  degree data, and the obstruction to setting the slack to zero.
* `Bridge` isolates the contribution of the all-path words from the
  other words in powers of a clique joined to a path.
* `Spectrum` realizes arbitrary nonnegative target sequences up to a
  vanishing additive error using connected factors.
* `Tails` gives separate upper and lower tests and a moment condition.

All public results are in the namespace `ACPD.Mixed`.
-/
