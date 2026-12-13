import Lean
import Lean.Replay

/-!
# Kernel replay of the complete dependencies of the final results

Run with `lake env lean --run verification/Replay.lean` after `lake build`.
This diagnostic is outside the library. It reads proof terms from the built
modules, including private data. It collects their transitive dependencies
and sends them to a fresh kernel environment with trust level zero.
-/

open Lean

namespace Verification

def roots : Array Name := #[
  `ADCP.adcp_pathGraph_three, `ADCP.dominationNumber_pathPower_asymptotic,
  `ADCP.pathGraph_three_asymptotic, `ADCP.averageDegree_eq_mean,
  `ADCP.dominationNumber_pathPower, `ADCP.dominationNumber_spec,
  `ADCP.adcp_p3, `ADCP.adcp_p3_ratio, `ADCP.gamma_p3_asymptotic,
  `ADCP.gamma_lower, `ADCP.frozen_supply, `ADCP.Packing.System.small_population,
  `ADCP.Power.adcp_bipartite,
  `ADCP.Power.adcp_connected_bipartite,
  `ADCP.Power.bipartite_asymptotic,
  `ADCP.Power.adcp_tree,
  `ADCP.Power.dominationNumber_lower,
  `ADCP.Power.adcp_path,
  `ADCP.Power.path_density_limit,
  `ADCP.Power.path_asymptotic,
  `ADCP.Power.uniform_path_density,
  `ADCP.Power.varying_path_density,
  `ADCP.Power.varying_path_asymptotic,
  `ADCP.Power.grid_lower_degree,
  `ADCP.adcp,
  `ADCP.adcp_explicit,
  `ADCP.dominationNumber_boxPower_asymptotic,
  `ADCP.General.supply,
  `ADCP.General.Frame.choose_both,
  `ADCP.General.Frame.freeze,
  `ADCP.General.Frame.record_bound,
  `ADCP.General.Web.choose_packing_mean,
  `ADCP.General.Labels.targets,
  `ADCP.General.prefix_of_supply,
  `ADCP.Power.adcp_of_prefix,
  `ADCP.Power.adcp_all_bipartite,
  `ADCP.General.batch_supply,
  `ADCP.Mixed.uniform_prefix,
  `ADCP.Mixed.demand_bound,
  `ADCP.Mixed.reserve_limited,
  `ADCP.Mixed.uniform_chain_scale,
  `ADCP.Mixed.varying_chain_scale,
  `ADCP.Mixed.uniform_mixed_density,
  `ADCP.Mixed.varying_mixed_density,
  `ADCP.Mixed.fixed_power,
  `ADCP.Mixed.fixed_asymptotic,
  `ADCP.Mixed.uniform_grid_density,
  `ADCP.Mixed.varying_grid_density,
  `ADCP.Mixed.uniform_hamming_density,
  `ADCP.Mixed.varying_hamming_density,
  `ADCP.Mixed.uniform_mixed_hamming_density,
  `ADCP.Mixed.varying_mixed_hamming_density,
  `ADCP.Mixed.uniform_upper,
  `ADCP.Mixed.uniform_lower,
  `ADCP.Mixed.uniform_suprema,
  `ADCP.Mixed.uniform_infimum,
  `ADCP.Mixed.moment_supremum,
  `ADCP.Mixed.moment_infimum,
  `ADCP.Mixed.cap_supremum,
  `ADCP.Mixed.cap_threshold,
  `ADCP.Mixed.moment_threshold,
  `ADCP.Mixed.clique_extremal_strong,
  `ADCP.Mixed.star_extremal,
  `ADCP.Mixed.Factor.laplace_chain_le,
  `ADCP.Mixed.Factor.density_expo,
  `ADCP.Mixed.Factor.lower_density_bulk,
  `ADCP.Mixed.Factor.lower_density_moment,
  `ADCP.Mixed.Factor.frac_mark_box,
  `ADCP.Mixed.Factor.lower_density_surplus_delta,
  `ADCP.Mixed.Factor.surplus_spec,
  `ADCP.Mixed.Factor.split_surplus,
  `ADCP.Mixed.Factor.residual,
  `ADCP.Mixed.residual_product,
  `ADCP.Mixed.Savings.bound,
  `ADCP.Mixed.Budget.savings,
  `ADCP.Mixed.surplus_criterion,
  `ADCP.Mixed.surplus_criterion_energy,
  `ADCP.Mixed.connectedDominationNumber_spec,
  `ADCP.Mixed.dominationNumber_le_connected,
  `ADCP.Mixed.connectedDominationNumber_box_le,
  `ADCP.Mixed.Factor.connectedFrac_sublist,
  `ADCP.Mixed.uniform_connected_chain_density,
  `ADCP.Mixed.varying_connected_chain_density,
  `ADCP.Mixed.connected_bundle,
  `ADCP.Mixed.uniform_connected_mixed_density,
  `ADCP.Mixed.varying_connected_mixed_density,
  `ADCP.Mixed.connected_boxPower,
  `ADCP.Mixed.fixed_connected_power,
  `ADCP.Mixed.connected_equivalent_domination,
  `ADCP.Mixed.fixed_connected_asymptotic,
  `ADCP.Mixed.image_repetitions,
  `ADCP.Mixed.Label.start_five,
  `ADCP.Mixed.uniform_reduction,
  `ADCP.Mixed.prescribed_suffixes,
  `ADCP.Mixed.finite_cap,
  `ADCP.Mixed.hamming_small_max,
  `ADCP.Mixed.gap_criterion,
  `ADCP.Mixed.Factor.clark_suen,
  `ADCP.Mixed.Factor.improve_chain,
  `ADCP.Mixed.sSup_capRange_notMem,
  `ADCP.Mixed.sSup_momentRange_notMem,
  `ADCP.Mixed.Cube.six,
  `ADCP.Mixed.Cube.doubled,
  `ADCP.Mixed.strict_cube,
  `ADCP.Mixed.moment_minimizer_saturates,
  `ADCP.Mixed.moment_inf_not_mem_irrational,
  `ADCP.Mixed.degree_tail_limsup,
  `ADCP.Mixed.neighbor_jump_liminf,
  `ADCP.Mixed.uniform_moment_density,
  `ADCP.Mixed.varying_moment_density,
  `ADCP.Mixed.Hubs.power_limit,
  `ADCP.Mixed.varying_trees,
  `ADCP.Mixed.exists_varying_trees,
  `ADCP.Mixed.positive_slack_necessary,
  `ADCP.Mixed.zero_slack_criterion_fails,
  `ADCP.Mixed.SameDegreeData.joint,
  `ADCP.Mixed.equal_degree_data,
  `ADCP.Mixed.Bridge.connected,
  `ADCP.Mixed.Bridge.average_eq,
  `ADCP.Mixed.Bridge.path_upper,
  `ADCP.Mixed.Bridge.lower_simple,
  `ADCP.Mixed.Bridge.upper_simple,
  `ADCP.Mixed.Bridge.bridge_density,
  `ADCP.Mixed.Bridge.finite_iff,
  `ADCP.Mixed.Bridge.divergent_iff,
  `ADCP.Mixed.Bridge.zero_surplus,
  `ADCP.Mixed.Bridge.energy_ratio,
  `ADCP.Mixed.Bridge.gap_negative,
  `ADCP.Mixed.Bridge.limit_example,
  `ADCP.Mixed.Bridge.divergent_example,
  `ADCP.Mixed.tree_limit,
  `ADCP.Mixed.uniform_tree_approximation,
  `ADCP.Mixed.Bridge.uniform_bridge_approximation,
  `ADCP.Mixed.uniform_connected_values,
  `ADCP.Mixed.prescribed_connected_values,
  `ADCP.Codes.K_spec,
  `ADCP.Codes.minimum_eq_K,
  `ADCP.Codes.one_difference,
  `ADCP.Codes.within_one,
  `ADCP.Codes.covers_iff,
  `ADCP.Codes.K_one_eq_dominationNumber,
  `ADCP.Codes.card_unitBall,
  `ADCP.Codes.sphere_covering_bound,
  `ADCP.Codes.radius_one_uniform,
  `ADCP.Codes.radius_one_limit,
  `ADCP.Codes.radius_one_varying,
  `ADCP.Codes.radius_one_asymptotic,
  `ADCP.Codes.arbitrary_alphabets,
  `ADCP.Codes.radius_one_codes,
  `ADCP.Codes.non_prime_power_examples,
  `ADCP.Codes.six_letters]

def permitted : List Name := [`propext, `Classical.choice, `Quot.sound]

def closure (env : Environment) : IO (Std.HashMap Name ConstantInfo) := do
  let mut seen : Std.HashMap Name ConstantInfo := {}
  let mut todo := roots
  for _ in [:env.constants.map₁.size + 1] do
    if todo.isEmpty then break
    let layer := todo
    todo := #[]
    for n in layer do
      if seen.contains n then continue
      let some c := env.find? n | throw <| IO.userError s!"Missing declaration {n}"
      if c.isUnsafe || c.isPartial then
        throw <| IO.userError s!"Non-total declaration {n}"
      if let .axiomInfo _ := c then
        unless permitted.contains n do
          throw <| IO.userError s!"Unexpected axiom {n}"
      seen := seen.insert n c
      for m in c.getUsedConstantsAsSet do
        unless seen.contains m do todo := todo.push m
      if let .inductInfo i := c then
        for m in i.all do
          unless seen.contains m do todo := todo.push m
  unless todo.isEmpty do throw <| IO.userError "Unfinished dependency traversal"
  return seen

end Verification

open Verification

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let imports ← importModules #[{ module := `ADCP }, { module := `Power }, { module := `General }, { module := `Mixed },
    { module := `Supplement }, { module := `Covering }] {} (trustLevel := 0)
  let decls ← closure imports
  IO.println s!"{roots.size} roots, {decls.size} declarations including dependencies."
  for n in permitted do
    if let some (.axiomInfo _) := decls[n]? then IO.println s!"Axiom {n}"
  let fresh ← mkEmptyEnvironment 0
  let checked ← fresh.toKernelEnv.replay decls
  for (n, _) in decls do
    unless (checked.find? n).isSome do
      throw <| IO.userError s!"Declaration missing after replay {n}"
  for n in roots do
    let some (.thmInfo th) := checked.find? n
      | throw <| IO.userError s!"Expected a theorem at {n}"
    unless th.type == decls[n]!.type do throw <| IO.userError s!"Type changed at {n}"
    IO.println s!"Verified {n}"
  IO.println "Fresh kernel replay passed."
