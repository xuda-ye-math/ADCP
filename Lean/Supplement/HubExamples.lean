import Supplement.Trees.Slack
import Supplement.Paired.Result

/-!
# Cartesian powers of changing trees and connected graphs

All three examples use the original `ADCP.normalizedDominationDensity`.

* `ADCP.Mixed.varying_trees` gives the limit for arbitrary admissible sizes.
  `ADCP.Mixed.exists_varying_trees` supplies rounded integer parameters.
* `ADCP.Mixed.positive_slack_necessary` exhibits a sequence with density
  and uninflated surplus both converging to one.
  `ADCP.Mixed.zero_slack_criterion_fails` gives the logical obstruction.
* `ADCP.Mixed.equal_degree_data` gives explicit connected graphs on common
  vertex sets with the same local data and different limiting densities.
  `ADCP.Mixed.SameDegreeData.joint` converts the pointwise equalities
  into counts for the joint distribution.

The shared estimate `ADCP.Mixed.Hubs.power_limit` combines two weights
on typical words with a geometric series for the residual cover.
-/
