import Mixed.Connected.Power
import Mixed.Results.Fixed
import Mixed.Examples.Grid
import Mixed.Examples.Hamming
import Mixed.Extremal.Infimum
import Mixed.Surplus.Criterion

/-!
# Domination in Cartesian products

The main results are stated in the namespace `ADCP.Mixed`.

* `fixed_power` proves ADCP for every nonempty finite simple graph.
* `uniform_mixed_density` allows different factors of bounded maximum degree.
* `uniform_grid_density` and `uniform_hamming_density` allow variable alphabets.
* `fixed_connected_power` and `uniform_connected_mixed_density` use connected sets.
* `cap_supremum` and `cap_threshold` quantify the worst case under degree caps.
* `moment_supremum`, `moment_infimum` and `moment_threshold` concern the full
  class of products with a prescribed mean and a second-moment budget.
* `surplus_criterion_energy` tests an individual product sequence by its factors.
-/
