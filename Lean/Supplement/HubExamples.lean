import Supplement.Trees.Slack
import Supplement.Paired.Result

/-!
# Cartesian powers of changing trees and connected graphs

All three examples use the original `ACPD.normalizedDominationDensity`.

* `ACPD.Mixed.varying_trees` gives the limit for arbitrary admissible sizes.
  `ACPD.Mixed.exists_varying_trees` supplies rounded integer parameters.
* `ACPD.Mixed.positive_slack_necessary` exhibits a sequence with density
  and uninflated surplus both converging to one.
  `ACPD.Mixed.zero_slack_criterion_fails` gives the logical obstruction.
* `ACPD.Mixed.equal_degree_data` gives explicit connected graphs on common
  vertex sets with the same local data and different limiting densities.
  `ACPD.Mixed.SameDegreeData.joint` converts the pointwise equalities
  into counts for the joint distribution.

The shared estimate `ACPD.Mixed.Hubs.power_limit` combines two weights
on typical words with a geometric series for the residual cover.
-/
