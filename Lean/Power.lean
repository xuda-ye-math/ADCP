import Power.Bipartite.Recursive
import Power.Grid.Uniform

/-!
# Asymptotic domination in Cartesian powers of paths and bipartite graphs

* `ADCP.Power.adcp_path` and `path_asymptotic` apply to every fixed m ≥ 2.
* `ADCP.Power.uniform_path_density` uses a single threshold for all m ≥ 2.
* `ADCP.Power.varying_path_asymptotic` allows any choice of m at each dimension.
* `ADCP.Power.adcp_all_bipartite` also covers isolated vertices.
* `ADCP.Power.adcp_connected_bipartite` applies to every nontrivial finite
  connected bipartite simple graph.
-/
