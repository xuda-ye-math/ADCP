import General

/-!
External semantic check. No project lemma is used to identify the product,
the feasible sets, or their minimum. The only imported ACPD theorems used for
the limit and the leading term are the public results in General.lean.
-/

noncomputable section
open Filter
open scoped Classical Topology Asymptotics
namespace GeneralProbe

variable {V : Type*} {n : ℕ}

/-- Exactly one coordinate changes, and every changed coordinate uses a base edge. -/
def Step (G : SimpleGraph V) (x y : Fin n → V) : Prop :=
  (∃! i, x i ≠ y i) ∧ ∀ i, x i ≠ y i → G.Adj (x i) (y i)

/-- Only points outside the selected set need a neighbor in it. -/
def Covers (G : SimpleGraph V) (C : Set (Fin n → V)) : Prop :=
  ∀ x, x ∉ C → ∃ y ∈ C, Step G y x

def Feasible (G : SimpleGraph V) (n k : ℕ) : Prop :=
  ∃ C : Set (Fin n → V), C.Finite ∧ C.ncard = k ∧ Covers G C

theorem feasible_exists [Finite V] (G : SimpleGraph V) (n : ℕ) :
    ∃ k, Feasible G n k :=
  ⟨_, Set.univ, Set.toFinite _, rfl, fun x hx => (hx (Set.mem_univ x)).elim⟩

/-- Least size, using natural-number search over sets of tuples. -/
def minCover [Finite V] (G : SimpleGraph V) (n : ℕ) : ℕ :=
  Nat.find (feasible_exists G n)

theorem minimal [Finite V] (G : SimpleGraph V) (n : ℕ) :
    Feasible G n (minCover G n) ∧ ∀ k, Feasible G n k → minCover G n ≤ k :=
  ⟨Nat.find_spec (feasible_exists G n), fun _ => Nat.find_min' (feasible_exists G n)⟩

section Transport

variable {W : Type} {G : SimpleGraph V} {H : SimpleGraph W}

/-- Relabel the alphabet, then store each tuple in the nested product. -/
def pack (e : V ≃ W) : (n : ℕ) → (Fin n → V) ≃ ACPD.BoxVertex W n
  | 0 => Equiv.ofUnique (Fin 0 → V) Unit
  | n + 1 => (Fin.consEquiv (fun _ : Fin (n + 1) => V)).symm.trans
      (Equiv.prodCongr e (pack e n))

theorem pack_adj (e : G ≃g H) (n : ℕ) (x y : Fin n → V) :
    (ACPD.boxPower H n).Adj (pack e.toEquiv n x) (pack e.toEquiv n y) ↔ Step G x y := by
  induction n with
  | zero =>
    change False ↔ Step G x y
    simp [Step, ExistsUnique]
  | succ n ih =>
    change (H □ ACPD.boxPower H n).Adj
      (e (x 0), pack e.toEquiv n (Fin.tail x))
      (e (y 0), pack e.toEquiv n (Fin.tail y)) ↔ Step G x y
    simp only [SimpleGraph.boxProd_adj, e.map_adj_iff, Equiv.apply_eq_iff_eq,
      e.injective.eq_iff, ih]
    constructor
    · rintro (⟨h0, ht⟩ | ⟨⟨⟨i, hi, hi'⟩, ha⟩, h0⟩)
      · refine ⟨⟨0, h0.ne, ?_⟩, ?_⟩
        · intro j hj
          cases j using Fin.cases with
          | zero => rfl
          | succ j => exact (hj (congrFun ht j)).elim
        · intro j hj
          cases j using Fin.cases with
          | zero => exact h0
          | succ j => exact (hj (congrFun ht j)).elim
      · refine ⟨⟨i.succ, hi, ?_⟩, ?_⟩
        · intro j hj
          cases j using Fin.cases with
          | zero => exact (hj h0).elim
          | succ j => exact congrArg Fin.succ (hi' j hj)
        · intro j hj
          cases j using Fin.cases with
          | zero => exact (hj h0).elim
          | succ j => exact ha j hj
    · rintro ⟨⟨i, hi, hi'⟩, ha⟩
      cases i using Fin.cases with
      | zero =>
        refine Or.inl ⟨ha 0 hi, funext fun j => ?_⟩
        exact by_contra fun h => j.succ_ne_zero (hi' j.succ h)
      | succ i =>
        refine Or.inr ⟨⟨⟨i, hi, fun j hj => Fin.succ_inj.mp (hi' j.succ hj)⟩,
          fun j hj => ha j.succ hj⟩, ?_⟩
        exact by_contra fun h => i.succ_ne_zero (hi' 0 h).symm

theorem feasible_iff (e : G ≃g H) [Finite W] (n k : ℕ) :
    Feasible G n k ↔ ∃ S : Finset (ACPD.BoxVertex W n),
      ACPD.IsDominatingSet (ACPD.boxPower H n) S ∧ S.card = k := by
  let p := pack e.toEquiv n
  constructor
  · rintro ⟨C, hfin, rfl, hc⟩
    let h := hfin.image p
    refine ⟨h.toFinset, ?_, ?_⟩
    · apply Set.eq_univ_of_forall
      intro z
      obtain ⟨x, rfl⟩ := p.surjective z
      by_cases hx : x ∈ C
      · exact Set.mem_iUnion₂.mpr ⟨p x, h.mem_toFinset.mpr ⟨x, hx, rfl⟩, Or.inl rfl⟩
      obtain ⟨y, hy, hyx⟩ := hc x hx
      exact Set.mem_iUnion₂.mpr ⟨p y, h.mem_toFinset.mpr ⟨y, hy, rfl⟩,
        Or.inr ((pack_adj e n y x).mpr hyx)⟩
    · rw [← Set.ncard_eq_toFinset_card _ h, Set.ncard_image_of_injective _ p.injective]
  · rintro ⟨S, hs, rfl⟩
    refine ⟨p.symm '' (S : Set _), S.finite_toSet.image _, ?_, ?_⟩
    · rw [Set.ncard_image_of_injective _ p.symm.injective, Set.ncard_coe_finset]
    · intro x hx
      unfold ACPD.IsDominatingSet at hs
      obtain ⟨z, hz, hz'⟩ := Set.mem_iUnion₂.mp (hs.symm ▸ Set.mem_univ (p x) :
        p x ∈ ⋃ y ∈ S, insert y ((ACPD.boxPower H n).neighborSet y))
      obtain ⟨y, rfl⟩ := p.surjective z
      have hy : y ∈ p.symm '' (S : Set _) := ⟨p y, hz, p.symm_apply_apply y⟩
      rcases Set.mem_insert_iff.mp hz' with hxy | hxy
      · exact (hx (p.injective hxy ▸ hy)).elim
      · exact ⟨y, hy, (pack_adj e n y x).mp hxy⟩

theorem min_eq [Finite V] [Finite W] (e : G ≃g H) (n : ℕ) :
    minCover G n = ACPD.dominationNumber (ACPD.boxPower H n) := by
  let A : Set ℕ := {k | ∃ S : Finset (ACPD.BoxVertex W n),
    ACPD.IsDominatingSet (ACPD.boxPower H n) S ∧ S.card = k}
  have hm : minCover G n ∈ A := (feasible_iff e n _).mp (minimal G n).1
  exact le_antisymm ((minimal G n).2 (sInf A) ((feasible_iff e n _).mpr
    (Nat.sInf_mem (s := A) ⟨_, hm⟩))) (Nat.sInf_le hm)

end Transport

/-- Direct count of ordered adjacent pairs, without using the edge quotient. -/
def orderedCount (G : SimpleGraph V) : ℕ :=
  {p : V × V | G.Adj p.1 p.2}.ncard

theorem ordered_eq [Finite V] (G : SimpleGraph V) :
    orderedCount G = 2 * G.edgeSet.ncard := by
  let _ := Fintype.ofFinite V
  let e : ↥{p : V × V | G.Adj p.1 p.2} ≃ G.Dart :=
    ⟨fun a => ⟨a.val, a.property⟩, fun d => ⟨d.toProd, d.adj⟩, fun _ => rfl, fun _ => rfl⟩
  unfold orderedCount
  rw [← Nat.card_coe_set_eq, Nat.card_congr e, Nat.card_eq_fintype_card,
    G.dart_card_eq_twice_card_edges, SimpleGraph.edgeFinset_card,
    ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]

/-- The coefficient counts directed incidences and the denominator counts tuples. -/
def normalized [Finite V] (G : SimpleGraph V) (n : ℕ) : ℝ :=
  (1 + (n : ℝ) * ((orderedCount G : ℝ) / Nat.card V)) *
    (minCover G n : ℝ) / Nat.card (Fin n → V)

theorem normalized_formula [Finite V] (G : SimpleGraph V) (n : ℕ) :
    normalized G n =
      (1 + (n : ℝ) * (2 * (G.edgeSet.ncard : ℝ) / Nat.card V)) *
      (minCover G n : ℝ) / (Nat.card V : ℝ)^n := by
  rw [normalized, ordered_eq, Nat.card_fun, Nat.card_fin, Nat.cast_pow, Nat.cast_mul,
    Nat.cast_ofNat]

section Relabel

variable {W : Type} {G : SimpleGraph V} {H : SimpleGraph W}

theorem edges_eq (e : G ≃g H) : G.edgeSet.ncard = H.edgeSet.ncard := by
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq, Nat.card_congr e.mapEdgeSet]

theorem normalized_eq [Finite V] [Fintype W] (e : G ≃g H) :
    normalized G = ACPD.normalizedDominationDensity H := by
  funext n
  rw [normalized_formula, edges_eq e, min_eq e, Nat.card_congr e.toEquiv,
    Nat.card_eq_fintype_card]
  rfl

/-- Both public formulations state the same proposition after unfolding. -/
theorem explicit_iff [Fintype W] (H : SimpleGraph W) :
    Tendsto (ACPD.normalizedDominationDensity H) atTop (𝓝 1) ↔
    Tendsto (fun n : ℕ =>
      (1 + (n : ℝ) * (2 * (H.edgeSet.ncard : ℝ) / (Fintype.card W : ℝ))) *
      (ACPD.dominationNumber (ACPD.boxPower H n) : ℝ) / (Fintype.card W : ℝ)^n)
      atTop (𝓝 1) := Iff.rfl

theorem from_explicit [Finite V] [Fintype W] [Nonempty W] (e : G ≃g H) :
    Tendsto (normalized G) atTop (𝓝 1) := by
  rw [normalized_eq e, explicit_iff]
  exact ACPD.acpd_explicit H

theorem from_acpd [Finite V] [Fintype W] [Nonempty W] (e : G ≃g H) :
    Tendsto (normalized G) atTop (𝓝 1) := by
  rw [normalized_eq e]
  exact ACPD.acpd H

theorem from_asymptotic [Finite V] [Fintype W] [Nonempty W] (e : G ≃g H)
    (he : 0 < G.edgeSet.ncard) :
    (fun n : ℕ => (minCover G n : ℝ)) ~[atTop]
    (fun n : ℕ => (Nat.card V : ℝ)^(n+1) / (2 * (n : ℝ) * G.edgeSet.ncard)) := by
  rw [edges_eq e] at he
  simp_rw [min_eq e, Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card, edges_eq e]
  exact ACPD.dominationNumber_boxPower_asymptotic H he

end Relabel

/-- No universe restriction, explicit enumeration or decidable adjacency is required. -/
theorem all_finite [Finite V] [Nonempty V] (G : SimpleGraph V) :
    Tendsto (fun n : ℕ =>
      (1 + (n : ℝ) * (2 * (G.edgeSet.ncard : ℝ) / Nat.card V)) *
      (minCover G n : ℝ) / (Nat.card V : ℝ)^n) atTop (𝓝 1) := by
  let e := Finite.equivFin V
  let _ : Nonempty (Fin (Nat.card V)) := Nonempty.map e inferInstance
  simpa only [funext (normalized_formula G)] using from_explicit (SimpleGraph.Iso.map e G)

/-- The leading term gives a ratio converging to one on the entire tail. -/
theorem ratio [Finite V] [Nonempty V] (G : SimpleGraph V) (he : 0 < G.edgeSet.ncard) :
    Tendsto (fun n : ℕ => (minCover G n : ℝ) /
      ((Nat.card V : ℝ)^(n+1) / (2 * (n : ℝ) * G.edgeSet.ncard))) atTop (𝓝 1) := by
  let e := Finite.equivFin V
  let _ : Nonempty (Fin (Nat.card V)) := Nonempty.map e inferInstance
  have ht := from_asymptotic (SimpleGraph.Iso.map e G) he
  have hz : ∀ᶠ n : ℕ in atTop,
      (Nat.card V : ℝ)^(n+1) / (2 * (n : ℝ) * G.edgeSet.ncard) ≠ 0 := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hv : 0 < Nat.card V := Nat.card_pos
    positivity
  exact (Asymptotics.isEquivalent_iff_tendsto_one hz).mp ht

/-- The connected nontrivial formulation, with no separate edge hypothesis. -/
theorem original [Finite V] [Nontrivial V] (G : SimpleGraph V) (hc : G.Connected) :
    (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N,
      |(1 + (n : ℝ) * (2 * (G.edgeSet.ncard : ℝ) / Nat.card V)) *
        (minCover G n : ℝ) / (Nat.card V : ℝ)^n - 1| < ε) ∧
    Tendsto (fun n : ℕ => (minCover G n : ℝ) /
      ((Nat.card V : ℝ)^(n+1) / (2 * (n : ℝ) * G.edgeSet.ncard))) atTop (𝓝 1) := by
  constructor
  · simpa only [Real.dist_eq] using Metric.tendsto_atTop.mp (all_finite G)
  · obtain ⟨x⟩ := hc.nonempty
    obtain ⟨y, hxy⟩ := hc.preconnected.exists_adj_of_nontrivial x
    exact ratio G ((Set.ncard_pos (s := G.edgeSet)).mpr ⟨s(x, y), G.mem_edgeSet.mpr hxy⟩)

/-- With no edges, a missing tuple could never be covered. -/
theorem no_edges [Finite V] (G : SimpleGraph V) (he : G.edgeSet.ncard = 0) (n : ℕ) :
    minCover G n = Nat.card V ^ n := by
  obtain ⟨C, _, hs, hc⟩ := (minimal G n).1
  have hu : C = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    by_contra hx
    obtain ⟨y, _, ⟨i, hi, _⟩, ha⟩ := hc x hx
    have hpos : 0 < G.edgeSet.ncard :=
      (Set.ncard_pos (s := G.edgeSet)).mpr ⟨s(y i, x i), G.mem_edgeSet.mpr (ha i hi)⟩
    exact hpos.ne' he
  rw [← hs, hu, Set.ncard_univ, Nat.card_fun, Nat.card_fin]

theorem no_edges_normalized [Finite V] [Nonempty V] (G : SimpleGraph V)
    (he : G.edgeSet.ncard = 0) (n : ℕ) : normalized G n = 1 := by
  have hv : 0 < Nat.card V := Nat.card_pos
  rw [normalized_formula, no_edges G he n, he, Nat.cast_pow]
  simp [hv.ne']

/-- The positive-edge condition in the equivalent cannot be removed. -/
theorem leading_iff [Finite V] [Nonempty V] (G : SimpleGraph V) :
    ((fun n : ℕ => (minCover G n : ℝ)) ~[atTop]
      (fun n : ℕ => (Nat.card V : ℝ)^(n+1) / (2 * (n : ℝ) * G.edgeSet.ncard))) ↔
    0 < G.edgeSet.ncard := by
  constructor
  · intro h
    by_contra! he
    have h0 := Nat.eq_zero_of_le_zero he
    have hz : (fun n : ℕ => (minCover G n : ℝ)) ~[atTop] (0 : ℕ → ℝ) := by
      simpa only [h0, Nat.cast_zero, mul_zero, div_zero, Pi.zero_def] using h
    obtain ⟨n, hn⟩ := (Asymptotics.isEquivalent_zero_iff_eventually_zero.mp hz).exists
    have hv : 0 < Nat.card V := Nat.card_pos
    change (minCover G n : ℝ) = 0 at hn
    rw [no_edges G h0, Nat.cast_pow] at hn
    exact (by positivity : (Nat.card V : ℝ)^n ≠ 0) hn
  · intro he
    let e := Finite.equivFin V
    let _ : Nonempty (Fin (Nat.card V)) := Nonempty.map e inferInstance
    exact from_asymptotic (SimpleGraph.Iso.map e G) he

/-- For empty V Lean's real division by zero forces every positive-dimensional
value to zero. Hence even the normalized claim needs nonemptiness. -/
theorem normalized_iff [Finite V] (G : SimpleGraph V) :
    Tendsto (normalized G) atTop (𝓝 1) ↔ Nonempty V := by
  constructor
  · intro ht
    by_contra hv
    have h0 : Nat.card V = 0 := Nat.card_eq_zero.mpr (Or.inl (not_nonempty_iff.mp hv))
    have hz : Tendsto (normalized G) atTop (𝓝 0) := by
      apply (tendsto_const_nhds (x := (0 : ℝ))).congr'
      filter_upwards [eventually_gt_atTop 0] with n hn
      rw [normalized_formula, h0, Nat.cast_zero, zero_pow hn.ne', div_zero]
    exact one_ne_zero (tendsto_nhds_unique ht hz)
  · intro hv
    let e := Finite.equivFin V
    let _ : Nonempty (Fin (Nat.card V)) := Nonempty.map e hv
    exact from_acpd (SimpleGraph.Iso.map e G)

/-- Purely analytic cross-check, independent of the graph results. -/
theorem normalizations_iff {v m : ℝ} (hv : 0 < v) (hm : 0 < m) (a : ℕ → ℝ) :
    Tendsto (fun n : ℕ => (1 + (n : ℝ) * (2 * m / v)) * a n / v^n) atTop (𝓝 1) ↔
    a ~[atTop] (fun n : ℕ => v^(n+1) / (2 * (n : ℝ) * m)) := by
  let L := fun n : ℕ => v^(n+1) / (2 * (n : ℝ) * m)
  let r := fun n : ℕ => 1 + (v / (2*m)) * (n : ℝ)⁻¹
  have hr : Tendsto r atTop (𝓝 1) := by
    have hi : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    simpa only [mul_zero, add_zero] using
      (tendsto_const_nhds (x := (1 : ℝ))).add (hi.const_mul (v / (2*m)))
  have hz : ∀ᶠ n : ℕ in atTop, L n ≠ 0 := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    unfold L
    positivity
  have heq : (fun n : ℕ => (1 + (n : ℝ) * (2 * m / v)) * a n / v^n) =ᶠ[atTop]
      r * (a / L) := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    simp only [Pi.mul_apply, Pi.div_apply, L, r, pow_succ]
    field_simp
    ring
  rw [tendsto_congr' heq, Asymptotics.isEquivalent_iff_tendsto_one hz]
  constructor
  · intro ht
    have hs := ht.div hr one_ne_zero
    rw [div_one] at hs
    apply hs.congr
    intro n
    simp only [Pi.mul_apply, Pi.div_apply]
    have hrn : r n ≠ 0 := by unfold r; positivity
    exact mul_div_cancel_left₀ _ hrn
  · intro ht
    have hs := hr.mul ht
    rw [one_mul] at hs
    exact hs
end GeneralProbe

#check @ACPD.acpd
#check @ACPD.acpd_explicit
#check @ACPD.dominationNumber_boxPower_asymptotic
#print axioms ACPD.acpd
#print axioms ACPD.acpd_explicit
#print axioms ACPD.dominationNumber_boxPower_asymptotic
#print axioms GeneralProbe.min_eq
#print axioms GeneralProbe.all_finite
#print axioms GeneralProbe.original
#print axioms GeneralProbe.normalized_iff
#print axioms GeneralProbe.leading_iff
#print axioms GeneralProbe.normalizations_iff
