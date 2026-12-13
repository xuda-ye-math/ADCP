import ADCP.Packing.System

/-!
# Accepted matching and query-local dependence `Q(v)` (Section 4, Lemma 2)

The newest offer is at index zero. A vertex `v` traces its outcome backwards
through eligible incident offers. This backward vertex-dependency closure `deps`
depends only on the ambient potential hypergraph and the offer sequence, so it
works simultaneously across all initial live sets `V₀` (and tables) and induces
the queried block set `Q(v)` in Section 4, Lemma 2 (eq. (4.6) (`eq:queries`)).
-/

noncomputable section
namespace ADCP.Packing.System
open Finset
open scoped BigOperators

variable {V E : Type} {k B : ℕ} [DecidableEq V] [DecidableEq E]
variable (G : System V E k B)

/-- Accepted edge labels in a history. -/
def picked (s : Finset V) : {t : ℕ} → (Fin t → E) → Finset E
  | 0, _ => ∅
  | _+1, w =>
    if w 0 ∈ G.active (G.play s (Fin.tail w)) then
      insert (w 0) (picked s (Fin.tail w))
    else picked s (Fin.tail w)

/-- The edge that removed a vertex, if there was one. -/
def choice (s : Finset V) : {t : ℕ} → (Fin t → E) → V → Option E
  | 0, _, _ => none
  | _+1, w, v =>
    if w 0 ∈ G.inc (G.play s (Fin.tail w)) v then some (w 0)
    else choice s (Fin.tail w) v

section Matching
variable (s : Finset V) {t : ℕ} (w : Fin t → E)

theorem picked_subset_active : G.picked s w ⊆ G.active s := by
  induction t with
  | zero => simp [picked]
  | succ t ih =>
    rw [picked]
    split
    next h =>
      obtain ⟨he, hs⟩ := (G.mem_active).mp h
      exact insert_subset ((G.mem_active).mpr ⟨he, hs.trans (G.play_subset s _)⟩) (ih _)
    next => exact ih _

theorem play_eq_sdiff : G.play s w = s \ (G.picked s w).biUnion G.edge := by
  induction t with
  | zero => simp [play, picked]
  | succ t ih =>
    rw [play, step, picked]
    split
    · rw [ih, biUnion_insert]
      ext v
      simp only [mem_sdiff, mem_union, not_or]
      tauto
    · exact ih _

theorem mem_play_iff (v : V) :
    v ∈ G.play s w ↔ v ∈ s ∧ ∀ e ∈ G.picked s w, v ∉ G.edge e := by
  simp [G.play_eq_sdiff, mem_biUnion]

@[simp] theorem choice_eq_some_iff (v : V) (e : E) :
    G.choice s w v = some e ↔ e ∈ G.picked s w ∧ v ∈ G.edge e := by
  induction t with
  | zero => simp [choice, picked]
  | succ t ih =>
    rw [choice, picked]
    by_cases h : w 0 ∈ G.active (G.play s (Fin.tail w))
    · rw [ite_eq_left h]
      by_cases hv : v ∈ G.edge (w 0)
      · rw [ite_eq_left ((G.mem_inc).mpr ⟨h, hv⟩), Option.some.injEq, mem_insert]
        have hprior := ((G.mem_play_iff s (Fin.tail w) v).mp (((G.mem_active).mp h).2 hv)).2
        constructor
        · rintro rfl
          exact ⟨Or.inl rfl, hv⟩
        · rintro ⟨he | he, hve⟩
          · exact he.symm
          · exact (hprior e he hve).elim
      · rw [ite_eq_right (fun hi => hv ((G.mem_inc).mp hi).2), ih, mem_insert]
        constructor
        · exact fun ⟨he, hve⟩ => ⟨Or.inr he, hve⟩
        · rintro ⟨he | he, hve⟩
          · exact (hv (he ▸ hve)).elim
          · exact ⟨he, hve⟩
    · rw [ite_eq_right (fun hi => h ((G.mem_inc).mp hi).1), ite_eq_right h, ih]

/-- For a vertex present initially, survival is equivalent to having no selected edge. -/
theorem mem_play_iff_choice_none (v : V) :
    v ∈ G.play s w ↔ v ∈ s ∧ G.choice s w v = none := by
  rw [G.mem_play_iff, and_congr_right_iff]
  intro _
  constructor
  · intro h
    cases hc : G.choice s w v with
    | none => rfl
    | some e =>
      obtain ⟨he, hv⟩ := (G.choice_eq_some_iff s w v e).mp hc
      exact (h e he hv).elim
  · intro h e he hv
    have hc := (G.choice_eq_some_iff s w v e).mpr ⟨he, hv⟩
    rw [h] at hc
    contradiction

/-- The accepted edges form a matching, even if a label is offered repeatedly. -/
theorem picked_pairwiseDisjoint :
    (↑(G.picked s w) : Set E).PairwiseDisjoint G.edge := by
  intro e he f hf hne
  apply disjoint_left.mpr
  intro v hv hv'
  have h₁ := (G.choice_eq_some_iff s w v e).mpr ⟨he, hv⟩
  have h₂ := (G.choice_eq_some_iff s w v f).mpr ⟨hf, hv'⟩
  exact hne (Option.some.inj (h₁.symm.trans h₂))

theorem card_play_add_card_picked :
    (G.play s w).card + k * (G.picked s w).card = s.card := by
  have hs : (G.picked s w).biUnion G.edge ⊆ s :=
    biUnion_subset.mpr fun _ he => ((G.mem_active).mp (G.picked_subset_active s w he)).2
  have hc := card_sdiff_add_card_eq_card hs
  rw [← G.play_eq_sdiff, card_biUnion (G.picked_pairwiseDisjoint s w)] at hc
  have hu (e : E) (he : e ∈ G.picked s w) : (G.edge e).card = k :=
    G.uniform e ((G.mem_active).mp (G.picked_subset_active s w he)).1
  rw [sum_const_nat hu, mul_comm] at hc
  exact hc

end Matching

/-- The backward search reads every endpoint of an eligible incident offer.
It is independent of which vertices are present in the actual input. -/
def deps : {t : ℕ} → (Fin t → E) → V → Finset V
  | 0, _, v => {v}
  | _+1, w, v =>
    if w 0 ∈ G.eligible ∧ v ∈ G.edge (w 0) then
      (G.edge (w 0)).biUnion (fun u => deps (Fin.tail w) u)
    else deps (Fin.tail w) v

section Locality
variable {t : ℕ}

theorem deps_tail_subset (w : Fin (t+1) → E) (v : V) :
    G.deps (Fin.tail w) v ⊆ G.deps w v := by
  rw [deps]
  split
  next h => exact subset_biUnion_of_mem _ h.2
  next => exact Subset.rfl

theorem deps_endpoint_subset (w : Fin (t+1) → E) (v u : V)
    (h : w 0 ∈ G.eligible ∧ v ∈ G.edge (w 0)) (hu : u ∈ G.edge (w 0)) :
    G.deps (Fin.tail w) u ⊆ G.deps w v := by
  rw [deps, ite_eq_left h]
  exact subset_biUnion_of_mem _ hu

@[simp] theorem mem_deps_self (w : Fin t → E) (v : V) : v ∈ G.deps w v := by
  induction t with
  | zero => simp [deps]
  | succ t ih => exact G.deps_tail_subset w v (ih _)

theorem deps_subset_carrier (w : Fin t → E) {v : V} (hv : v ∈ G.carrier) :
    G.deps w v ⊆ G.carrier := by
  induction t generalizing v with
  | zero => simpa [deps] using hv
  | succ t ih =>
    rw [deps]
    split
    next h => exact biUnion_subset.mpr fun u hu => ih _ (G.sub _ h.1 hu)
    next => exact ih _ hv

theorem mem_step_iff_not_inc (s : Finset V) (e : E) (v : V) :
    v ∈ G.step s e ↔ v ∈ s ∧ e ∉ G.inc s v := by
  unfold step
  split <;> simp_all only [G.mem_inc, mem_sdiff, true_and, false_and, not_false_eq_true, and_true]

/-- Agreement on the potential search determines both survival and the chosen edge. -/
theorem play_choice_congr (s s' : Finset V) (w : Fin t → E) (v : V)
    (h : ∀ u ∈ G.deps w v, u ∈ s ↔ u ∈ s') :
    (v ∈ G.play s w ↔ v ∈ G.play s' w) ∧ G.choice s w v = G.choice s' w v := by
  induction t generalizing v with
  | zero =>
    have hv := h v (G.mem_deps_self w v)
    simp only [play, choice, hv, and_self]
  | succ t ih =>
    have hv := ih (Fin.tail w) v (fun u hu => h u (G.deps_tail_subset w v hu))
    have hi : w 0 ∈ G.inc (G.play s (Fin.tail w)) v ↔
        w 0 ∈ G.inc (G.play s' (Fin.tail w)) v := by
      simp only [G.mem_inc, G.mem_active]
      by_cases hd : w 0 ∈ G.eligible ∧ v ∈ G.edge (w 0)
      · have hu (u : V) (hu : u ∈ G.edge (w 0)) :
            u ∈ G.play s (Fin.tail w) ↔ u ∈ G.play s' (Fin.tail w) :=
          (ih (Fin.tail w) u (fun z hz => h z (G.deps_endpoint_subset w v u hd hu hz))).1
        have hs : G.edge (w 0) ⊆ G.play s (Fin.tail w) ↔
            G.edge (w 0) ⊆ G.play s' (Fin.tail w) :=
          ⟨fun ha u hmem => (hu u hmem).mp (ha hmem),
            fun ha u hmem => (hu u hmem).mpr (ha hmem)⟩
        rw [hs]
      · tauto
    simp only [play, mem_step_iff_not_inc, choice, hv.1, hv.2, hi, and_self]

theorem mem_play_congr (s s' : Finset V) (w : Fin t → E) (v : V)
    (h : ∀ u ∈ G.deps w v, u ∈ s ↔ u ∈ s') :
    v ∈ G.play s w ↔ v ∈ G.play s' w :=
  (G.play_choice_congr s s' w v h).1

theorem choice_congr (s s' : Finset V) (w : Fin t → E) (v : V)
    (h : ∀ u ∈ G.deps w v, u ∈ s ↔ u ∈ s') :
    G.choice s w v = G.choice s' w v :=
  (G.play_choice_congr s s' w v h).2

end Locality

section Average
variable [Fintype E]

omit [DecidableEq E] in
private lemma expect_newest (t : ℕ) (f : (Fin (t+1) → E) → ℝ) :
    (𝔼 w, f w) = 𝔼 e : E, 𝔼 w : Fin t → E, f (Fin.cons e w) := by
  rw [← expect_product', univ_product_univ]
  exact (Fintype.expect_equiv (Fin.consEquiv (fun _ : Fin (t+1) => E)) _ f
    (fun _ => rfl)).symm

/-- With the newest label fixed, an incident offer has at most `k` old searches. -/
private lemma expect_deps_cons_le (t : ℕ) (v : V) (e : E) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ u, (𝔼 w : Fin t → E, ((G.deps w u).card : ℝ)) ≤ C) :
    (𝔼 w : Fin t → E, ((G.deps (Fin.cons (α := fun _ => E) e w) v).card : ℝ)) ≤
      C + if e ∈ G.eligible.filter (fun f => v ∈ G.edge f) then (k : ℝ) * C else 0 := by
  simp only [deps, Fin.cons_zero, Fin.tail_cons, mem_filter]
  by_cases he : e ∈ G.eligible ∧ v ∈ G.edge e
  · simp only [he, and_self, ite_true]
    apply le_trans _ (le_add_of_nonneg_left hC)
    calc
      _ ≤ 𝔼 w : Fin t → E, ∑ u ∈ G.edge e, ((G.deps w u).card : ℝ) := by
        refine expect_le_expect fun w _ => ?_
        exact_mod_cast (card_biUnion_le (s := G.edge e) (t := fun u => G.deps w u))
      _ ≤ ∑ _u ∈ G.edge e, C := by
        rw [expect_sum_comm]
        exact sum_le_sum fun u _ => h u
      _ = _ := by rw [sum_const, nsmul_eq_mul, G.uniform e he.1]
  · simpa only [he, ite_false, add_zero] using h v

variable [Nonempty E]

/-- Finite vertex-dependency estimate: the mean size of the backward closure
`deps` grows by at most `1 + k B / |E|` per offer, giving `(1 + k B / |E|)^j`
after `j` offers (Section 4, Lemma 2, eq. (4.6) (`eq:queries`)). In Section 5.3,
this yields the slightly looser finite query bound `exp((r + 1) s₁)` in place of
the paper's `C₁ = (r / (r + 1)) (exp((r + 1) s₁) - 1)`. -/
theorem expect_card_deps_le (j : ℕ) (v : V) :
    (𝔼 w : Fin j → E, ((G.deps w v).card : ℝ)) ≤
      (1 + (k : ℝ) * B / Fintype.card E) ^ j := by
  induction j generalizing v with
  | zero =>
    simp only [deps, card_singleton, Nat.cast_one, Fintype.expect_one, pow_zero, le_refl]
  | succ j ih =>
    let C := (1 + (k : ℝ) * B / Fintype.card E) ^ j
    have hC : 0 ≤ C := by unfold C; positivity
    let S := G.eligible.filter fun f => v ∈ G.edge f
    have hS : (S.card : ℝ) ≤ B := by exact_mod_cast G.degree v
    rw [expect_newest, pow_succ]
    calc
      _ ≤ 𝔼 e : E, (C + if e ∈ S then (k : ℝ) * C else 0) :=
        expect_le_expect fun e _ => G.expect_deps_cons_le j v e hC ih
      _ = C + (S.card : ℝ) * (k * C) / Fintype.card E := by
        rw [expect_add_distrib, Fintype.expect_const, Fintype.expect_eq_sum_div_card,
          ← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul]
      _ ≤ C + (B : ℝ) * (k * C) / Fintype.card E := by gcongr
      _ = C * (1 + (k : ℝ) * B / Fintype.card E) := by ring

end Average

end ADCP.Packing.System
