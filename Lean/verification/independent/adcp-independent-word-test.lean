import ADCP.Theorem

/- Independent check. Only this import is used.
   In particular this file does not use any graph-model bridge from ADCP. -/
#print ADCP.Word
#print ADCP.Adj
#print ADCP.Touch
#print ADCP.Dominates
set_option pp.proofs true in
#print ADCP.gamma
#print ADCP.density
#print ADCP.adcp_p3
#print ADCP.adcp_p3_ratio
#check ADCP.gamma_p3_asymptotic
#print Asymptotics.IsEquivalent
#print axioms ADCP.gamma
#print axioms ADCP.adcp_p3
#print axioms ADCP.adcp_p3_ratio
#print axioms ADCP.gamma_p3_asymptotic
#print axioms ADCP.frozen_supply
set_option pp.all true in
#check ADCP.adcp_p3
set_option pp.all true in
#check ADCP.gamma_p3_asymptotic

namespace IndependentWordCheck
noncomputable section

abbrev V (n : ℕ) := Fin n → Fin 3

theorem vertices (n : ℕ) : Fintype.card (V n) = 3 ^ n := by simp [V]

/-- The usual coordinate definition of the Cartesian product uses the mathlib
    three-vertex path, with no other coordinate allowed to change. -/
theorem cartesian {n : ℕ} (x y : V n) :
    ADCP.Adj x y ↔
      ∃ i : Fin n, (SimpleGraph.pathGraph 3).Adj (x i) (y i) ∧
        ∀ j : Fin n, j ≠ i → x j = y j := by
  unfold ADCP.Adj
  apply exists_congr
  intro i
  rw [SimpleGraph.pathGraph_adj]
  exact and_congr_left' (by omega)

/-- Use an alternative expression for the grid's closed radius-one ball. -/
def ball {n : ℕ} (y : V n) : Set (V n) :=
  {x | (∑ i : Fin n, Nat.dist (x i).val (y i).val) ≤ 1}

theorem touch {n : ℕ} (x y : V n) : ADCP.Touch x y ↔ x ∈ ball y := by
  change (x = y ∨ ADCP.Adj x y) ↔ (∑ i : Fin n, Nat.dist (x i).val (y i).val) ≤ 1
  rw [cartesian]
  constructor
  · rintro (rfl | ⟨i, hi, h⟩)
    · simp [Nat.dist]
    · rw [Fintype.sum_eq_single i fun j hj => Nat.dist_eq_zero (congrArg Fin.val (h j hj))]
      rw [SimpleGraph.pathGraph_adj] at hi
      unfold Nat.dist
      omega
  · intro h
    by_cases e : x = y
    · exact Or.inl e
    obtain ⟨i, hne⟩ := Function.ne_iff.mp e
    have hf := Finset.sum_le_one_iff.mp h
    have hni : Nat.dist (x i).val (y i).val ≠ 0 :=
      fun hz => hne (Fin.ext (Nat.eq_of_dist_eq_zero hz))
    have hdi := (hf i i (Finset.mem_univ i) (Finset.mem_univ i) hni hni).2
    refine Or.inr ⟨i, ?_, ?_⟩
    · rw [SimpleGraph.pathGraph_adj]
      unfold Nat.dist at hdi
      omega
    · intro j hj
      by_contra ne
      exact hj (hf j i (Finset.mem_univ j) (Finset.mem_univ i)
        (fun hz => ne (Fin.ext (Nat.eq_of_dist_eq_zero hz))) hni).1

/-- Arbitrary sets of centers, using the union of closed balls and Set.ncard. -/
def feasible (n : ℕ) : Set ℕ :=
  {k | ∃ S : Set (V n), (⋃ y ∈ S, ball y) = Set.univ ∧ S.ncard = k}

def minimum (n : ℕ) : ℕ := sInf (feasible n)

theorem feasible_iff (n k : ℕ) : k ∈ feasible n ↔
    ∃ S : Finset (V n), ADCP.Dominates S ∧ S.card = k := by
  classical
  have bridge (S : Finset (V n)) :
      (⋃ y ∈ (↑S : Set (V n)), ball y) = Set.univ ↔ ADCP.Dominates S := by
    simp only [Set.iUnion₂_eq_univ_iff, Finset.mem_coe, ← touch, ADCP.Dominates, exists_prop]
  constructor
  · rintro ⟨S, hS, hk⟩
    refine ⟨S.toFinset, (bridge S.toFinset).mp ?_, ?_⟩
    · simpa using hS
    · rw [← Set.ncard_coe_finset]
      simpa using hk
  · rintro ⟨S, hS, hk⟩
    exact ⟨↑S, (bridge S).mpr hS, (Set.ncard_coe_finset S).trans hk⟩

/-- Prove both attainment and minimality directly using Nat.find. -/
theorem least (n : ℕ) : IsLeast (feasible n) (ADCP.gamma n) := by
  classical
  exact ⟨(feasible_iff n _).mpr (Nat.find_spec (ADCP.domExists n)),
         fun k hk => Nat.find_min' (ADCP.domExists n) ((feasible_iff n k).mp hk)⟩

theorem compare (n : ℕ) : minimum n = ADCP.gamma n :=
  le_antisymm (Nat.sInf_le (least n).1) ((least n).2 (Nat.sInf_mem ⟨_, (least n).1⟩))

theorem positive (n : ℕ) : 0 < minimum n := by
  rw [compare]
  obtain ⟨S, hS, hk⟩ := (least n).1
  rw [← hk, Set.ncard_pos]
  have h : (fun _ : Fin n => (0 : Fin 3)) ∈ ⋃ y ∈ S, ball y := by rw [hS]; trivial
  obtain ⟨y, hy, _⟩ := Set.mem_iUnion₂.mp h
  exact ⟨y, hy⟩

theorem zero_dimension : minimum 0 = 1 := by
  apply le_antisymm _ (positive 0)
  apply Nat.sInf_le
  refine ⟨Set.univ, ?_, ?_⟩
  · apply Set.eq_univ_of_forall
    intro x
    exact Set.mem_iUnion₂.mpr ⟨x, Set.mem_univ x, (touch x x).mp (Or.inl rfl)⟩
  · simp

/-- No auxiliary condition on n or on a subsequence. -/
theorem all_dimensions :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      |(1 + 4 * (n : ℝ) / 3) * (minimum n : ℝ) / (3 : ℝ)^n - 1| < ε := by
  simpa only [compare, Real.dist_eq] using Metric.tendsto_atTop.mp ADCP.adcp_p3

theorem asymptotic :
    Asymptotics.IsEquivalent Filter.atTop (fun n : ℕ => (minimum n : ℝ))
      (fun n : ℕ => (3 : ℝ)^(n+1) / (4 * (n : ℝ))) := by
  simpa only [compare] using ADCP.gamma_p3_asymptotic

theorem ratio_all_dimensions :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      |(minimum n : ℝ) / ((3 : ℝ)^(n+1) / (4 * (n : ℝ))) - 1| < ε := by
  have h : ∀ᶠ n : ℕ in Filter.atTop, (3 : ℝ)^(n+1) / (4 * (n : ℝ)) ≠ 0 := by
    filter_upwards [Filter.eventually_gt_atTop 0] with n hn
    positivity
  have hr := (Asymptotics.isEquivalent_iff_tendsto_one
    (v := fun n : ℕ => (3 : ℝ)^(n+1) / (4 * (n : ℝ))) h).mp asymptotic
  simpa only [Real.dist_eq, Pi.div_apply] using Metric.tendsto_atTop.mp hr

#print axioms cartesian
#print axioms touch
#print axioms least
#print axioms compare
#print axioms positive
#print axioms zero_dimension
#print axioms all_dimensions
#print axioms asymptotic
#print axioms ratio_all_dimensions

end
end IndependentWordCheck

/- Read-only environment inspection, after the proofs and their axiom reports. -/
open Lean in
run_cmd do
  let env ← getEnv
  let head := env.header
  let mut projects := #[]
  let mut count := 0
  let mut flagged := #[]
  let mut unexpectedRoots := #[]
  for imp in head.modules, data in head.moduleData do
    if (`ADCP).isPrefixOf imp.module then
      projects := projects.push imp.module
      for c in data.constants do
        count := count + 1
        if c.isAxiom || c.isUnsafe || c.isPartial || c.type.hasSorry ||
            (c.value? true).any (·.hasSorry) || (c matches .opaqueInfo _) then
          flagged := flagged.push c.name
        if !([`ADCP, `Cone, `Packing, `_private, `_auxLemma, `_auxDecl].any (·.isPrefixOf c.name)) then
          unexpectedRoots := unexpectedRoots.push c.name
  logInfo m!"Imported ADCP modules ({projects.size}) {projects}"
  logInfo m!"Module ConstantInfo count {count}, axiom/unsafe/partial/sorry/opaque flags {flagged}"
  logInfo m!"Additional name prefixes ({unexpectedRoots.size}), first 20 {unexpectedRoots.take 20}"
  for c in [`ADCP.gamma, `ADCP.adcp_p3, `ADCP.adcp_p3_ratio, `ADCP.gamma_p3_asymptotic,
      `ADCP.frozen_supply, `Nat.find, `Nat.instPreorder, `Filter.Tendsto, `Filter.atTop,
      `nhds, `Real.pseudoMetricSpace, `Asymptotics.IsEquivalent, `SimpleGraph.pathGraph,
      `Nat.dist, `Set.ncard, `Metric.tendsto_atTop] do
    let some i := env.getModuleIdxFor? c | throwError "Missing declaration {c}"
    logInfo m!"{c} in {head.moduleNames[i]!}"
  for f in flagged do
    let some c := env.checked.get.find? f | throwError "Missing flag {f}"
    logInfo m!"{f} axiom={c.isAxiom} unsafe={c.isUnsafe} partial={c.isPartial} implementationOfSafeDefinition={env.isSafeDefinition f.getPrefix}"
    unless (c.isPartial || c.isUnsafe) && f == Compiler.mkUnsafeRecName f.getPrefix &&
            env.isSafeDefinition f.getPrefix && !c.type.hasSorry && !(c.value? true).any (·.hasSorry) do
      throwError "Unexpected project declaration {f}"

/- Traverse the actual constant types and bodies directly. No use of the
   precomputed axiom extension for imports, and no modification of the environment. -/
open Lean in
set_option maxHeartbeats 20000000 in
run_cmd do
  let env := (← getEnv).checked.get
  let mut pending := #[`ADCP.adcp_p3, `ADCP.adcp_p3_ratio, `ADCP.gamma_p3_asymptotic]
  let mut visited : Std.HashSet Name := {}
  let mut axioms := #[]
  let mut flagged := #[]
  for _ in [:10000000] do
    if pending.isEmpty then break
    let name := pending.back!
    pending := pending.pop
    if visited.contains name then continue
    visited := visited.insert name
    let some c := env.find? name | throwError "Unresolved dependency {name}"
    if c.isAxiom then axioms := axioms.push c.name
    if c.isUnsafe || c.isPartial then flagged := flagged.push c.name
    for dep in c.getUsedConstantsAsSet do
      unless visited.contains dep do pending := pending.push dep
  unless pending.isEmpty do throwError "Incomplete dependency walk"
  logInfo m!"Direct traversal: {visited.size} constants, axioms {axioms}, unsafe or partial {flagged}"
  unless axioms.size == 3 && [`propext, `Classical.choice, `Quot.sound].all (axioms.contains ·)
      && flagged.isEmpty do throwError "Unexpected logical dependency"
