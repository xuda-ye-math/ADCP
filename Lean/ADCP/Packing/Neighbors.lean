import ADCP.Packing.System

/-!
# Active neighbors `Γ(v)` and removed counts `Y_v` (Section 4)

The active edges through a live vertex `v` are disjoint away from `v`.
Consequently a step preserving `v` reduces its active degree `d_j(v)` by
the exact count `Y_v` of vertices in `Γ(v)` removed by the offered edge.
-/

noncomputable section
namespace ADCP.Packing.System
open Finset

variable {V E : Type} {k B : ℕ} [DecidableEq V] [DecidableEq E]
variable (G : System V E k B)

/-- Active neighbors `Γ(v)`: vertices other than `v` on active edges through `v` (Section 4). -/
def neighbors (V_j : Finset V) (v : V) : Finset V :=
  (G.inc V_j v).biUnion fun e => (G.edge e).erase v

/-- Removed-neighbor count `Y_v` among `Γ(v)` at offer `f`, retained even if `v` itself is removed.
This upper-bounds the updated quadratic potential `Z_{j+1}` by a sum over all `v ∈ V_j`. -/
def hits (V_j : Finset V) (v : V) (f : E) : ℕ :=
  ∑ w ∈ G.neighbors V_j v, if f ∈ G.inc V_j w then 1 else 0

theorem neighbors_subset (s : Finset V) (v : V) : G.neighbors s v ⊆ s := by
  intro w hw
  obtain ⟨e, he, hwe⟩ := mem_biUnion.mp hw
  exact (G.mem_active.mp (G.mem_inc.mp he).1).2 (mem_erase.mp hwe).2

theorem mem_neighbors_symm {s : Finset V} {v w : V} (hw : w ∈ G.neighbors s v) :
    v ∈ G.neighbors s w := by
  obtain ⟨e, he, hwe⟩ := mem_biUnion.mp hw
  obtain ⟨ha, hv⟩ := G.mem_inc.mp he
  obtain ⟨hne, hw'⟩ := mem_erase.mp hwe
  exact mem_biUnion.mpr ⟨e, G.mem_inc.mpr ⟨ha, hw'⟩, mem_erase.mpr ⟨hne.symm, hv⟩⟩

theorem incident_disjoint (s : Finset V) (v : V) :
    (G.inc s v : Set E).PairwiseDisjoint fun e => (G.edge e).erase v := by
  intro e he f hf hne
  obtain ⟨ha, hve⟩ := G.mem_inc.mp he
  obtain ⟨hb, hvf⟩ := G.mem_inc.mp hf
  have h := G.linear e (G.mem_active.mp ha).1 f (G.mem_active.mp hb).1 hne
  refine disjoint_left.mpr fun w hwe hwf => ?_
  exact (mem_erase.mp hwe).1 (card_le_one.mp h w
    (mem_inter.mpr ⟨(mem_erase.mp hwe).2, (mem_erase.mp hwf).2⟩) v (mem_inter.mpr ⟨hve, hvf⟩))

theorem card_neighbors (s : Finset V) (v : V) :
    (G.neighbors s v).card = G.deg s v * (k - 1) := by
  rw [neighbors, card_biUnion (G.incident_disjoint s v)]
  apply sum_const_nat
  intro e he
  obtain ⟨ha, hv⟩ := G.mem_inc.mp he
  rw [card_erase_of_mem hv, G.uniform e (G.mem_active.mp ha).1]

theorem card_neighbors_le (s : Finset V) (v : V) :
    (G.neighbors s v).card ≤ k * B := by
  rw [G.card_neighbors, mul_comm]
  exact Nat.mul_le_mul (Nat.sub_le _ _) (G.deg_le s v)

/-- Reverse all ordered neighbor pairs, leaving a multiplicity at the endpoint. -/
theorem sum_neighbors (s : Finset V) (g : V → ℝ) :
    (∑ v ∈ s, ∑ w ∈ G.neighbors s v, g w) =
      ∑ w ∈ s, ((G.neighbors s w).card : ℝ) * g w := by
  calc
    _ = ∑ v ∈ s, ∑ w ∈ s, if w ∈ G.neighbors s v then g w else 0 := by
      refine sum_congr rfl fun v _ => ?_
      rw [sum_ite_mem, inter_eq_right.mpr (G.neighbors_subset s v)]
    _ = ∑ w ∈ s, ∑ v ∈ s, if v ∈ G.neighbors s w then g w else 0 := by
      rw [sum_comm]
      refine sum_congr rfl fun w _ => sum_congr rfl fun v _ => ?_
      have h : w ∈ G.neighbors s v ↔ v ∈ G.neighbors s w :=
        ⟨G.mem_neighbors_symm, G.mem_neighbors_symm⟩
      simp only [h]
    _ = _ := by
      refine sum_congr rfl fun w _ => ?_
      rw [sum_ite_mem, inter_eq_right.mpr (G.neighbors_subset s w), sum_const, nsmul_eq_mul]

theorem hits_le (s : Finset V) (v : V) (f : E) : G.hits s v f ≤ k := by
  by_cases hf : f ∈ G.active s
  · simp only [hits, mem_inc, hf, true_and, ← card_filter, filter_mem_eq_inter]
    exact (card_le_card inter_subset_right).trans (G.uniform f (G.mem_active.mp hf).1).le
  · simp only [hits, mem_inc, hf, false_and, ↓reduceIte, sum_const_zero, Nat.zero_le]

theorem sum_hits [Fintype E] (s : Finset V) (v : V) :
    (∑ f, G.hits s v f) = ∑ w ∈ G.neighbors s v, G.deg s w := by
  unfold hits
  rw [sum_comm]
  simp only [← card_filter, filter_mem_eq_inter, univ_inter, deg]

theorem sum_hits_le [Fintype E] (s : Finset V) (v : V) :
    (∑ f, G.hits s v f) ≤ k * B ^ 2 := by
  rw [G.sum_hits]
  calc
    _ ≤ ∑ _w ∈ G.neighbors s v, B := sum_le_sum fun w _ => G.deg_le s w
    _ = (G.neighbors s v).card * B := by rw [sum_const, smul_eq_mul]
    _ ≤ k * B * B := Nat.mul_le_mul_right _ (G.card_neighbors_le s v)
    _ = _ := by ring

private lemma incident_step {s : Finset V} {v : V} {e f : E}
    (hv : v ∈ G.step s f) (he : e ∈ G.inc s v) :
    (if e ∈ G.inc (G.step s f) v then 1 else 0) +
      (∑ w ∈ (G.edge e).erase v, if f ∈ G.inc s w then 1 else 0) = 1 := by
  by_cases hf : f ∈ G.active s
  · have hvf : v ∉ G.edge f := by
      rw [step, ite_eq_left hf] at hv
      exact (mem_sdiff.mp hv).2
    obtain ⟨ha, hve⟩ := G.mem_inc.mp he
    obtain ⟨hel, hes⟩ := G.mem_active.mp ha
    have hne : e ≠ f := fun h => hvf (h ▸ hve)
    have hlin := G.linear e hel f (G.mem_active.mp hf).1 hne
    have hinter : (G.edge e).erase v ∩ G.edge f = G.edge e ∩ G.edge f := by
      ext w
      by_cases hw : w = v <;> simp [hw, hvf]
    have hsurvive : e ∈ G.inc (G.step s f) v ↔ (G.edge e ∩ G.edge f).card = 0 := by
      rw [mem_inc, mem_active, step, ite_eq_left hf, subset_sdiff, card_eq_zero,
        ← disjoint_iff_inter_eq_empty]
      simp only [hel, hes, hve, true_and, and_true]
    have hcount : (∑ w ∈ (G.edge e).erase v, if f ∈ G.inc s w then 1 else 0) =
        (G.edge e ∩ G.edge f).card := by
      simp only [mem_inc, hf, true_and, ← card_filter, filter_mem_eq_inter, hinter]
    simp only [hcount, hsurvive]
    split <;> omega
  · rw [step, ite_eq_right hf, ite_eq_left he]
    simp only [mem_inc, hf, false_and, ↓reduceIte, sum_const_zero, add_zero]

/-- For every surviving vertex the hit count is exactly its degree decrement. -/
theorem deg_step_add_hits {s : Finset V} {v : V} {f : E} (hv : v ∈ G.step s f) :
    G.deg (G.step s f) v + G.hits s v f = G.deg s v := by
  have hsub : G.inc (G.step s f) v ⊆ G.inc s v := by
    intro e he
    obtain ⟨ha, hve⟩ := G.mem_inc.mp he
    obtain ⟨hel, hes⟩ := G.mem_active.mp ha
    exact G.mem_inc.mpr ⟨G.mem_active.mpr ⟨hel, hes.trans (G.step_subset s f)⟩, hve⟩
  have hd : G.deg (G.step s f) v =
      ∑ e ∈ G.inc s v, if e ∈ G.inc (G.step s f) v then 1 else 0 := by
    rw [← card_filter, filter_mem_eq_inter, inter_eq_right.mpr hsub]
    rfl
  rw [hd, hits, neighbors, sum_biUnion (G.incident_disjoint s v), ← sum_add_distrib]
  simpa only [mul_one, deg] using sum_const_nat (m := 1)
    (s := G.inc s v) (fun _ he => G.incident_step hv he)

end ADCP.Packing.System
