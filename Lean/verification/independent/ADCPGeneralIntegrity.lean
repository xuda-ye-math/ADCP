import General

open Filter
open scoped Topology

#print axioms ADCP.adcp
#print axioms ADCP.adcp_explicit
#print axioms ADCP.dominationNumber_boxPower_asymptotic
#print axioms ADCP.General.supply
#print axioms ADCP.General.Labels.step_of_supply
#print axioms ADCP.General.Tests.independent
#print axioms ADCP.General.Web.choose_packing_mean
#print axioms ADCP.General.Frame.freeze
#print axioms ADCP.General.Frame.paint_congr
#print axioms ADCP.General.Frame.expect_queryCost_le
#print axioms ADCP.General.Labels.expect_state_table
#print axioms ADCP.General.Labels.outcomes_le
#print ADCP.adcp_explicit
#print ADCP.adcp
#print ADCP.IsDominatingSet
#print ADCP.dominationNumber
#print ADCP.averageDegree
#print ADCP.normalizedDominationDensity
#print ADCP.General.Supply
#print ADCP.General.FiniteResult
#print ADCP.General.Policy
#print SimpleGraph.boxProd
#print ADCP.boxPower
#check ADCP.Power.power_adj_iff
#check ADCP.Power.dominationNumber_boxPower

namespace IndependentReview
variable {V : Type} [Fintype V]

/-- Direct formulation on ordinary words, counting centers as dominated. -/
def Cover {V : Type*} (G : SimpleGraph V) (n : ℕ) (S : Finset (Fin n → V)) : Prop :=
  ∀ x, ∃ y ∈ S, x = y ∨
    ∃ i : Fin n, G.Adj (x i) (y i) ∧ ∀ j : Fin n, j ≠ i → x j = y j

/-- Independently characterize the minimum by feasibility and optimality. -/
theorem isLeast_card (G : SimpleGraph V) (n : ℕ) :
    IsLeast {k : ℕ | ∃ S : Finset (Fin n → V), Cover G n S ∧ S.card = k}
      (ADCP.dominationNumber (ADCP.boxPower G n)) := by
  rw [ADCP.Power.dominationNumber_boxPower]
  refine ⟨ADCP.Power.gamma_spec G n, ?_⟩
  rintro k ⟨S, hS, rfl⟩
  exact ADCP.Power.gamma_le (G := G) hS

theorem fixed_graph_unfolded [Nontrivial V] (G : SimpleGraph V) (_hG : G.Connected)
    (gamma : ℕ → ℕ)
    (hmin : ∀ n, IsLeast {k : ℕ | ∃ S : Finset (Fin n → V), Cover G n S ∧ S.card = k}
      (gamma n)) :
    Tendsto (fun n : ℕ =>
      (1 + (n : ℝ) * (2 * (G.edgeSet.ncard : ℝ) / (Fintype.card V : ℝ))) *
      (gamma n : ℝ) / (Fintype.card V : ℝ)^n) atTop (𝓝 1) := by
  have e : gamma = fun n => ADCP.dominationNumber (ADCP.boxPower G n) :=
    funext fun n => (hmin n).unique (isLeast_card G n)
  rw [e]
  exact ADCP.adcp_explicit G

#print axioms fixed_graph_unfolded
section Universal
variable {W Z : Type*} {G : SimpleGraph W} {H : SimpleGraph Z}

theorem cover_transfer {n : ℕ} {S : Finset (Fin n → W)} (h : Cover G n S) (e : G ≃g H) :
    Cover H n (S.map ((Equiv.refl (Fin n)).arrowCongr e.toEquiv).toEmbedding) := by
  let ef := (Equiv.refl (Fin n)).arrowCongr e.toEquiv
  intro z
  obtain ⟨x,rfl⟩ := ef.surjective z
  obtain ⟨y, hy, hxy⟩ := h x
  refine ⟨ef y, Finset.mem_map.mpr ⟨y,hy,rfl⟩, ?_⟩
  rcases hxy with rfl | ⟨i, hi, hij⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨i, e.map_adj_iff.mpr hi, fun j hj => congrArg e (hij j hj)⟩

noncomputable def minimum (G : SimpleGraph W) (n : ℕ) : ℕ :=
  sInf {k : ℕ | ∃ S : Finset (Fin n → W), Cover G n S ∧ S.card = k}

theorem min_spec [Fintype W] (n : ℕ) :
    IsLeast {k : ℕ | ∃ S : Finset (Fin n → W), Cover G n S ∧ S.card = k} (minimum G n) := by
  refine ⟨Nat.sInf_mem ?_, fun _ h => Nat.sInf_le h⟩
  exact ⟨_, Finset.univ, fun x => ⟨x,Finset.mem_univ _,Or.inl rfl⟩,rfl⟩

theorem min_le_of_iso [Fintype W] [Fintype Z] (e : G ≃g H) (n : ℕ) :
    minimum H n ≤ minimum G n := by
  obtain ⟨S,h,hc⟩ := (min_spec (G:=G) n).1
  exact (min_spec (G:=H) n).2 ⟨_,cover_transfer h e,(Finset.card_map _).trans hc⟩

theorem fully_explicit [Fintype W] [Nonempty W] (G : SimpleGraph W) (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ, n ≥ N →
      |(1 + (n : ℝ) * (2 * (G.edgeSet.ncard : ℝ) / (Fintype.card W : ℝ))) *
        (minimum G n : ℝ) / (Fintype.card W : ℝ)^n - 1| < ε := by
  let H := G.comap (Fintype.equivFin W).symm
  let e : H ≃g G := SimpleGraph.Iso.comap (Fintype.equivFin W).symm G
  let _ : Nonempty (Fin (Fintype.card W)) := ⟨⟨0,Fintype.card_pos⟩⟩
  have hE : H.edgeSet.ncard = G.edgeSet.ncard := Nat.card_congr e.mapEdgeSet
  have hD (n : ℕ) : ADCP.dominationNumber (ADCP.boxPower H n) = minimum G n :=
    ((isLeast_card H n).unique (min_spec (G:=H) n)).trans
      (le_antisymm (min_le_of_iso e.symm n) (min_le_of_iso e n))
  have hd := Metric.tendsto_atTop.mp (ADCP.adcp_explicit H) ε hε
  simpa only [Real.dist_eq, hD, hE, Fintype.card_fin] using hd
#print fully_explicit
#print axioms fully_explicit
end Universal
end IndependentReview

open Lean in
/-- Traverse kernel declaration dependencies directly, independently of the
    precomputed axiom extension. -/
def auditDependencies (env : Environment) (root : Name) : IO Unit := do
  let mut path : Array Name := #[root]
  let mut seen : NameSet := ({} : NameSet).insert root
  let mut own : NameSet := {}
  let mut modules : NameSet := {}
  let mut axioms : NameSet := {}
  let mut missing : NameSet := {}
  let mut bad : NameSet := {}
  let mut bodies : NameSet := {}
  for _ in [:2000000] do
    if path.isEmpty then break
    let nm := path.back!
    path := path.pop
    let some c := env.checked.get.find? nm | missing := missing.insert nm; continue
    if c.isUnsafe then bad := bad.insert nm
    if let .axiomInfo _ := c then axioms := axioms.insert nm
    if let some idx := env.getModuleIdxFor? nm then
      let md := env.header.moduleNames[idx.toNat]!
      if [`ADCP, `General, `Power].any (fun p => p.isPrefixOf md) then
        own := own.insert nm
        modules := modules.insert md
        if let .thmInfo _ := c then bodies := bodies.insert nm
    for dep in c.getUsedConstantsAsSet do
      if !seen.contains dep then
        path := path.push dep
        seen := seen.insert dep
  IO.println s!"root={root} visited={seen.toArray.size} remaining={path.size} own={own.toArray.size} ownThms={bodies.toArray.size} modules={modules.toArray.size}"
  IO.println s!"axioms={axioms.toArray} unsafe={bad.toArray} missing={missing.toArray}"
  IO.println s!"modules={modules.toArray.qsort Name.lt}"
  IO.println s!"ownTheorems={bodies.toArray.qsort Name.lt}"
  for nm in own.toArray.qsort Name.lt do
    if let some i := env.getModuleIdxFor? nm then
      IO.println s!"dep {env.header.moduleNames[i.toNat]!} {nm}"
  if !path.isEmpty || !bad.isEmpty || !missing.isEmpty ||
      axioms.toArray.any (fun nm => nm ∉ [`propext, `Classical.choice, `Quot.sound]) then
    throw (IO.userError "dependency failure")

run_cmd auditDependencies (← Lean.getEnv) ``ADCP.adcp_explicit
