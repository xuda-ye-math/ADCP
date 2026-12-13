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
  `ACPD.acpd_pathGraph_three, `ACPD.dominationNumber_pathPower_asymptotic,
  `ACPD.pathGraph_three_asymptotic, `ACPD.averageDegree_eq_mean,
  `ACPD.dominationNumber_pathPower, `ACPD.dominationNumber_spec,
  `ACPD.acpd_p3, `ACPD.acpd_p3_ratio, `ACPD.gamma_p3_asymptotic,
  `ACPD.gamma_lower, `ACPD.frozen_supply, `ACPD.Packing.System.small_population,
  `ACPD.Power.acpd_bipartite,
  `ACPD.Power.acpd_connected_bipartite,
  `ACPD.Power.bipartite_asymptotic,
  `ACPD.Power.acpd_tree,
  `ACPD.Power.dominationNumber_lower,
  `ACPD.Power.acpd_path,
  `ACPD.Power.path_density_limit,
  `ACPD.Power.path_asymptotic,
  `ACPD.Power.uniform_path_density,
  `ACPD.Power.varying_path_density,
  `ACPD.Power.varying_path_asymptotic,
  `ACPD.Power.grid_lower_degree,
  `ACPD.acpd,
  `ACPD.acpd_explicit,
  `ACPD.dominationNumber_boxPower_asymptotic,
  `ACPD.General.supply,
  `ACPD.General.Frame.choose_both,
  `ACPD.General.Frame.freeze,
  `ACPD.General.Frame.record_bound,
  `ACPD.General.Web.choose_packing_mean,
  `ACPD.General.Labels.targets,
  `ACPD.General.prefix_of_supply,
  `ACPD.Power.acpd_of_prefix,
  `ACPD.Power.acpd_all_bipartite,
  `ACPD.General.batch_supply,
  `ACPD.Mixed.uniform_prefix,
  `ACPD.Mixed.demand_bound,
  `ACPD.Mixed.reserve_limited,
  `ACPD.Mixed.uniform_chain_scale,
  `ACPD.Mixed.varying_chain_scale,
  `ACPD.Mixed.uniform_mixed_density,
  `ACPD.Mixed.varying_mixed_density,
  `ACPD.Mixed.fixed_power,
  `ACPD.Mixed.fixed_asymptotic,
  `ACPD.Mixed.uniform_grid_density,
  `ACPD.Mixed.varying_grid_density,
  `ACPD.Mixed.uniform_hamming_density,
  `ACPD.Mixed.varying_hamming_density,
  `ACPD.Mixed.uniform_mixed_hamming_density,
  `ACPD.Mixed.varying_mixed_hamming_density,
  `ACPD.Mixed.uniform_upper,
  `ACPD.Mixed.uniform_lower,
  `ACPD.Mixed.uniform_suprema,
  `ACPD.Mixed.uniform_infimum,
  `ACPD.Mixed.moment_supremum,
  `ACPD.Mixed.moment_infimum,
  `ACPD.Mixed.cap_supremum,
  `ACPD.Mixed.cap_threshold,
  `ACPD.Mixed.moment_threshold,
  `ACPD.Mixed.clique_extremal_strong,
  `ACPD.Mixed.star_extremal,
  `ACPD.Mixed.Factor.laplace_chain_le,
  `ACPD.Mixed.Factor.density_expo,
  `ACPD.Mixed.Factor.lower_density_bulk,
  `ACPD.Mixed.Factor.lower_density_moment,
  `ACPD.Mixed.Factor.frac_mark_box,
  `ACPD.Mixed.Factor.lower_density_surplus_delta,
  `ACPD.Mixed.Factor.surplus_spec,
  `ACPD.Mixed.Factor.split_surplus,
  `ACPD.Mixed.Factor.residual,
  `ACPD.Mixed.residual_product,
  `ACPD.Mixed.Savings.bound,
  `ACPD.Mixed.Budget.savings,
  `ACPD.Mixed.surplus_criterion,
  `ACPD.Mixed.surplus_criterion_energy,
  `ACPD.Mixed.connectedDominationNumber_spec,
  `ACPD.Mixed.dominationNumber_le_connected,
  `ACPD.Mixed.connectedDominationNumber_box_le,
  `ACPD.Mixed.Factor.connectedFrac_sublist,
  `ACPD.Mixed.uniform_connected_chain_density,
  `ACPD.Mixed.varying_connected_chain_density,
  `ACPD.Mixed.connected_bundle,
  `ACPD.Mixed.uniform_connected_mixed_density,
  `ACPD.Mixed.varying_connected_mixed_density,
  `ACPD.Mixed.connected_boxPower,
  `ACPD.Mixed.fixed_connected_power,
  `ACPD.Mixed.connected_equivalent_domination,
  `ACPD.Mixed.fixed_connected_asymptotic,
  `ACPD.Mixed.image_repetitions,
  `ACPD.Mixed.Label.start_five,
  `ACPD.Mixed.uniform_reduction,
  `ACPD.Mixed.prescribed_suffixes,
  `ACPD.Mixed.finite_cap,
  `ACPD.Mixed.hamming_small_max,
  `ACPD.Mixed.gap_criterion,
  `ACPD.Mixed.Factor.clark_suen,
  `ACPD.Mixed.Factor.improve_chain,
  `ACPD.Mixed.sSup_capRange_notMem,
  `ACPD.Mixed.sSup_momentRange_notMem,
  `ACPD.Mixed.Cube.six,
  `ACPD.Mixed.Cube.doubled,
  `ACPD.Mixed.strict_cube,
  `ACPD.Mixed.moment_minimizer_saturates,
  `ACPD.Mixed.moment_inf_not_mem_irrational,
  `ACPD.Mixed.degree_tail_limsup,
  `ACPD.Mixed.neighbor_jump_liminf,
  `ACPD.Mixed.uniform_moment_density,
  `ACPD.Mixed.varying_moment_density,
  `ACPD.Mixed.Hubs.power_limit,
  `ACPD.Mixed.varying_trees,
  `ACPD.Mixed.exists_varying_trees,
  `ACPD.Mixed.positive_slack_necessary,
  `ACPD.Mixed.zero_slack_criterion_fails,
  `ACPD.Mixed.SameDegreeData.joint,
  `ACPD.Mixed.equal_degree_data,
  `ACPD.Mixed.Bridge.connected,
  `ACPD.Mixed.Bridge.average_eq,
  `ACPD.Mixed.Bridge.path_upper,
  `ACPD.Mixed.Bridge.lower_simple,
  `ACPD.Mixed.Bridge.upper_simple,
  `ACPD.Mixed.Bridge.bridge_density,
  `ACPD.Mixed.Bridge.finite_iff,
  `ACPD.Mixed.Bridge.divergent_iff,
  `ACPD.Mixed.Bridge.zero_surplus,
  `ACPD.Mixed.Bridge.energy_ratio,
  `ACPD.Mixed.Bridge.gap_negative,
  `ACPD.Mixed.Bridge.limit_example,
  `ACPD.Mixed.Bridge.divergent_example,
  `ACPD.Mixed.tree_limit,
  `ACPD.Mixed.uniform_tree_approximation,
  `ACPD.Mixed.Bridge.uniform_bridge_approximation,
  `ACPD.Mixed.uniform_connected_values,
  `ACPD.Mixed.prescribed_connected_values,
  `ACPD.Codes.K_spec,
  `ACPD.Codes.minimum_eq_K,
  `ACPD.Codes.one_difference,
  `ACPD.Codes.within_one,
  `ACPD.Codes.covers_iff,
  `ACPD.Codes.K_one_eq_dominationNumber,
  `ACPD.Codes.card_unitBall,
  `ACPD.Codes.sphere_covering_bound,
  `ACPD.Codes.radius_one_uniform,
  `ACPD.Codes.radius_one_limit,
  `ACPD.Codes.radius_one_varying,
  `ACPD.Codes.radius_one_asymptotic,
  `ACPD.Codes.arbitrary_alphabets,
  `ACPD.Codes.radius_one_codes,
  `ACPD.Codes.non_prime_power_examples,
  `ACPD.Codes.six_letters]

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
  let imports ← importModules #[{ module := `ACPD }, { module := `Power }, { module := `General }, { module := `Mixed },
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
