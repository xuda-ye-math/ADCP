import Power.Path
import ADCP.GraphTheorem

open Filter SimpleGraph ADCP
open scoped Topology Asymptotics BigOperators Classical

namespace IndependentPowerAudit

-- Check the actual product and the optimum over closed neighborhoods.
section Graph
variable {V : Type} [Fintype V] (G : SimpleGraph V)

example (n : ℕ) (x y : Fin n → V) :
    (boxPower G n).Adj (Power.vecEquiv n x) (Power.vecEquiv n y) ↔
      ∃ i : Fin n, G.Adj (x i) (y i) ∧ ∀ j, j ≠ i → x j = y j :=
  Power.power_adj_iff G n x y

example (n : ℕ) :
    ∃ S : Finset (BoxVertex V n),
      (∀ x, ∃ y ∈ S, x = y ∨ (boxPower G n).Adj x y) ∧
      S.card = dominationNumber (boxPower G n) ∧
      ∀ T : Finset (BoxVertex V n), (∀ x, ∃ y ∈ T, x = y ∨ (boxPower G n).Adj x y) →
        S.card ≤ T.card := by
  obtain ⟨S, hS, he⟩ := dominationNumber_spec (boxPower G n)
  refine ⟨S, isDominatingSet_iff.mp hS, he, ?_⟩
  intro T hT
  exact he.trans_le (dominationNumber_le (G := boxPower G n) (isDominatingSet_iff.mpr hT))

example [Nonempty V] (h : G.Colorable 2) (hn : ∀ x, ∃ y, G.Adj x y) :
    Tendsto (fun n : ℕ => (1 + n * (𝔼 v : V, (G.degree v : ℝ))) *
      dominationNumber (boxPower G n) / (Fintype.card V : ℝ)^n) atTop (𝓝 1) := by
  simp_rw [← averageDegree_eq_mean]
  exact Power.adcp_bipartite h hn

example [Nonempty V] (h : G.Colorable 2) (hn : ∀ x, ∃ y, G.Adj x y) :
    (fun n : ℕ => (dominationNumber (boxPower G n) : ℝ)) ~[atTop]
      (fun n : ℕ => (Fintype.card V : ℝ)^(n+1) / (2 * (n : ℝ) * G.edgeSet.ncard)) :=
  Power.bipartite_asymptotic h hn

example [Nonempty V] (h : G.Colorable 2) (hn : ∀ x, ∃ y, G.Adj x y) :
    Power.PrefixSupply G := by
  obtain ⟨p, hp⟩ := Power.flips_of_isBipartite h
  exact Power.prefix_of_lift (Power.averageDegree_pos hn) (Power.lift_of_flips hp)

example [Nontrivial V] (h : G.Colorable 2) (hc : G.Connected) :
    Tendsto (normalizedDominationDensity G) atTop (𝓝 1) :=
  Power.adcp_connected_bipartite h hc

example [Nontrivial V] (h : G.IsTree) :
    Tendsto (normalizedDominationDensity G) atTop (𝓝 1) :=
  Power.adcp_tree h

-- A corollary derived in this test, including the edge count for a tree.
theorem treeLeading [Nontrivial V] (h : G.IsTree) :
    (fun n : ℕ => (dominationNumber (boxPower G n) : ℝ)) ~[atTop]
      (fun n : ℕ => (Fintype.card V : ℝ)^(n+1) /
        (2 * (n : ℝ) * ((Fintype.card V : ℝ) - 1))) := by
  have he := (SimpleGraph.isTree_iff_connected_and_card.mp h).2
  rw [Nat.card_coe_set_eq, Nat.card_eq_fintype_card] at he
  have he' : (G.edgeSet.ncard : ℝ) = (Fintype.card V : ℝ) - 1 := by
    rw [eq_sub_iff_add_eq]
    exact_mod_cast he
  have hn : Power.NoIsolates G := h.connected.preconnected.exists_adj_of_nontrivial
  simpa only [he'] using Power.bipartite_asymptotic h.isBipartite hn
end Graph

example : ∀ (m : ℕ), 2 ≤ m → (pathGraph m).edgeSet.ncard + 1 = m := by
  intro m hm
  rw [Power.path_edges]
  omega

example (m : ℕ) (hm : 2 ≤ m) :
    (𝔼 v : Fin m, ((pathGraph m).degree v : ℝ)) = 2 * ((m : ℝ) - 1) / m := by
  rw [← averageDegree_eq_mean, Power.path_average_degree,
    Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]

example : ∀ m : ℕ, 2 ≤ m → ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    |(1 + (n : ℝ) * (2 * ((m : ℝ) - 1) / m)) *
      dominationNumber (boxPower (pathGraph m) n) / (m : ℝ)^n - 1| < ε := by
  intro m hm
  simpa only [Real.dist_eq] using Metric.tendsto_atTop.mp (Power.path_density_limit m hm)

example : ∀ m : ℕ, 2 ≤ m →
    (fun n : ℕ => (dominationNumber (boxPower (pathGraph m) n) : ℝ)) ~[atTop]
      (fun n : ℕ => (m : ℝ)^(n+1) / (2 * (n : ℝ) * ((m : ℝ) - 1))) :=
  Power.path_asymptotic

-- An independent route via mathlib's path coloring and connectivity.
example (m : ℕ) (hm : 2 ≤ m) :
    Tendsto (normalizedDominationDensity (pathGraph m)) atTop (𝓝 1) := by
  have : Nontrivial (Fin m) := Fin.nontrivial_iff_two_le.mpr hm
  have hconn : (pathGraph m).Connected := ⟨pathGraph_preconnected m⟩
  exact Power.adcp_connected_bipartite (SimpleGraph.IsBipartite.pathGraph m) hconn

-- Recover a quantified relative error with positive denominator on the entire tail.
theorem pathRatio : ∀ m : ℕ, 2 ≤ m → ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, 0 < N ∧
    ∀ n : ℕ, N ≤ n →
      |2 * ((m : ℝ) - 1) * n * dominationNumber (boxPower (pathGraph m) n) /
        (m : ℝ)^(n+1) - 1| < ε := by
  intro m hm ε hε
  have hm' : 1 < (m : ℝ) := by exact_mod_cast (show 1 < m by omega)
  have hp : 0 < (m : ℝ) - 1 := sub_pos.mpr hm'
  have hm0 : 0 < (m : ℝ) := by linarith
  have hz : ∀ᶠ n : ℕ in atTop, (m : ℝ)^(n+1) / (2 * (n : ℝ) * ((m : ℝ) - 1)) ≠ 0 := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    positivity
  have ht := (Asymptotics.isEquivalent_iff_tendsto_one hz).mp (Power.path_asymptotic m hm)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp ht ε hε
  refine ⟨N+1, by omega, fun n hn => ?_⟩
  have hh := hN n (by omega)
  rw [Real.dist_eq, Pi.div_apply, div_div_eq_mul_div] at hh
  convert hh using 1
  congr 2
  ring

example : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, 0 < N ∧ ∀ n : ℕ, N ≤ n →
    |2 * (n : ℝ) * dominationNumber (boxPower (pathGraph 2) n) / (2 : ℝ)^(n+1) - 1| < ε := by
  have h := pathRatio 2 (by decide)
  norm_num at h
  exact h

example : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, 0 < N ∧ ∀ n : ℕ, N ≤ n →
    |4 * (n : ℝ) * dominationNumber (boxPower (pathGraph 3) n) / (3 : ℝ)^(n+1) - 1| < ε := by
  have h := pathRatio 3 (by decide)
  norm_num at h
  exact h

example : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, 0 < N ∧ ∀ n : ℕ, N ≤ n →
    |6 * (n : ℝ) * dominationNumber (boxPower (pathGraph 4) n) / (4 : ℝ)^(n+1) - 1| < ε := by
  have h := pathRatio 4 (by decide)
  norm_num at h
  exact h

-- Restate every universal input to the fixed-table theorem explicitly.
example : ∀ (q : ℕ), 0 < q → ∀ (A : Type) [Fintype A] [Nonempty A] (P : A → Finset (Fin q)),
    ∀ τ : ℝ, 0 < τ → τ < 1 → (∀ c : Fin q, (𝔼 a : A, if c ∈ P a then (1 : ℝ) else 0) = τ) →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop, FrozenResult P τ ε k :=
  frozen_supply

#check @Power.adcp_path
#check @Power.path_asymptotic
#check @Power.adcp_bipartite
#check @Power.bipartite_asymptotic
#check @Power.adcp_connected_bipartite
#check @Power.adcp_tree
#print axioms ADCP.frozen_supply
#print axioms Power.lift_step
#print axioms Power.prefix_of_lift
#print axioms Power.density_upper_of_prefix
#print axioms Power.dominationNumber_lower
#print axioms Power.adcp_of_flips
#print axioms Power.adcp_bipartite
#print axioms Power.bipartite_asymptotic
#print axioms Power.adcp_connected_bipartite
#print axioms Power.adcp_tree
#print axioms Power.path_edges
#print axioms Power.path_average_degree
#print axioms Power.adcp_path
#print axioms Power.path_density_limit
#print axioms Power.path_asymptotic
#print axioms treeLeading
#print axioms pathRatio
end IndependentPowerAudit

namespace IndependentPowerAudit
open Lean

-- Traverse imported declarations by originating module, including private helpers.
private def projectModule (env : Environment) (n : Name) : Option Name := do
  let i ← env.getModuleIdxFor? n
  let modName := env.header.modules[i.toNat]!.module
  guard (Name.isPrefixOf `ADCP modName || Name.isPrefixOf `Power modName)
  return modName

private def projectClosure (env : Environment) (root : Name) : Except String NameSet := do
  let mut visited : NameSet := {}
  let mut todo : Array Name := #[root]
  for _ in [:env.constants.map₁.size + 1] do
    if todo.isEmpty then break
    let layer := todo
    todo := #[]
    for n in layer do
      if visited.contains n || (projectModule env n).isNone then continue
      let some ci := env.find? n | throw s!"unavailable declaration: {n}"
      if ci.isTheorem && (ci.value? (allowOpaque := true)).isNone then
        throw s!"hidden theorem body: {n}"
      visited := visited.insert n
      for dep in ci.getUsedConstantsAsSet do
        unless visited.contains dep do todo := todo.push dep
  unless todo.isEmpty do throw "unfinished dependency traversal"
  return visited

set_option maxHeartbeats 8000000 in
run_cmd do
  let env := (← getEnv).setExporting false
  let roots := [``Power.adcp_path, ``Power.path_density_limit, ``Power.path_asymptotic,
    ``Power.adcp_bipartite, ``Power.bipartite_asymptotic, ``Power.adcp_connected_bipartite,
    ``Power.adcp_tree]
  let required := [``ADCP.frozen_supply, ``ADCP.large_groups, ``ADCP.frozen_of_large_groups,
    ``Power.lift_step, ``Power.prefix_of_lift, ``Power.prefix_lengths, ``Power.repair,
    ``Power.density_lower, ``Power.density_upper_of_prefix, ``Power.dominationNumber_boxPower]
  let excluded := [``ADCP.adcp_p3, ``ADCP.adcp_p3_ratio, ``ADCP.gamma_p3_asymptotic,
    ``ADCP.adcp_pathGraph_three, ``ADCP.dominationNumber_pathPower_asymptotic,
    ``ADCP.pathGraph_three_asymptotic, ``ADCP.adcp_of_frozen,
    ``ADCP.density_pathGraph_three, ``ADCP.averageDegree_pathGraph_three,
    ``ADCP.dominationNumber_pathPower, ``ADCP.pathPower, ``ADCP.gamma, ``ADCP.density]
  let .ok control := projectClosure env ``ADCP.adcp_pathGraph_three
    | throwError "positive control failed to traverse"
  unless control.contains ``ADCP.adcp_p3 && control.contains ``ADCP.frozen_supply do
    throwError "positive control did not find the old P3 proof and the shared theorem"
  logInfo "positive control found ADCP.adcp_p3 and ADCP.frozen_supply under ADCP.adcp_pathGraph_three"
  for root in roots do
    let .ok deps := projectClosure env root | throwError "cannot traverse {root}"
    for n in required do
      unless deps.contains n do throwError "{root} missing positive control {n}"
    for n in excluded do
      if deps.contains n then throwError "{root} reaches old P3 declaration {n}"
    for n in deps do
      if let some modName := projectModule env n then
        if Name.isPrefixOf `ADCP.P3 modName || [`ADCP.Theorem, `ADCP.GraphTheorem].contains modName then
          throwError "{root} reaches {n} in {modName}"
    if root == ``Power.path_asymptotic then
      let mut mods : NameSet := {}
      let mut graphDecls : NameSet := {}
      for n in deps do
        if let some modName := projectModule env n then
          mods := mods.insert modName
          if modName == `ADCP.GraphTheorem then graphDecls := graphDecls.insert n
      logInfo m!"project modules for path_asymptotic: {mods.toArray.qsort Name.lt}"
      logInfo m!"declarations from ADCP.GraphTheorem: {graphDecls.toArray.qsort Name.lt}"
    let axioms ← collectAxioms root
    for n in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains n do
        throwError "{root} unexpected axiom {n}"
    logInfo m!"{root}: {deps.toArray.size} project declarations; required chain present, P3 absent"
end IndependentPowerAudit
