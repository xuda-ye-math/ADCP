import Mathlib

/-!
# Random greedy matching in linear uniform hypergraphs (Section 3)

Each round offers one uniformly random position from the padded list `E`
(of length `Π` in Section 3). An empty position or an inactive edge has no
effect. An eligible edge is accepted precisely when all its vertices remain
in the live set `V_j`. A history is stored newest offer first.
-/

noncomputable section
namespace ADCP.Packing
open Finset
open scoped BigOperators

/-- A `k`-uniform linear hypergraph on carrier vertices `V` with padded offer
list `E` (of length `Π = N B`) and potential vertex degree cap `B` (corresponding
to `b_* M` in Section 3). The formalization keeps `eligible` fixed as the ambient
potential hypergraph while varying the initial live vertex set `V₀` across seeds
and tables. -/
structure System (V E : Type) (k B : ℕ) [DecidableEq V] [DecidableEq E] where
  carrier : Finset V
  eligible : Finset E
  edge : E → Finset V
  sub : ∀ e ∈ eligible, edge e ⊆ carrier
  uniform : ∀ e ∈ eligible, (edge e).card = k
  linear : ∀ e ∈ eligible, ∀ f ∈ eligible, e ≠ f → (edge e ∩ edge f).card ≤ 1
  degree : ∀ v, (eligible.filter fun e => v ∈ edge e).card ≤ B

namespace System
variable {V E : Type} {k B : ℕ} [DecidableEq V] [DecidableEq E]
variable (G : System V E k B)

/-- Active edges whose vertices all remain in the live set `V_j`. -/
def active (V_j : Finset V) : Finset E := G.eligible.filter fun e => G.edge e ⊆ V_j

/-- Active edges incident to `v`. -/
def inc (V_j : Finset V) (v : V) : Finset E := (G.active V_j).filter fun e => v ∈ G.edge e

/-- Active degree `d_j(v)` of `v` in the live set `V_j`. -/
def deg (V_j : Finset V) (v : V) : ℕ := (G.inc V_j v).card

/-- One random greedy offer step updating the live set `V_j`. -/
def step (V_j : Finset V) (e : E) : Finset V :=
  if e ∈ G.active V_j then V_j \ G.edge e else V_j

/-- Quadratic degree potential `Z_j = ∑_{v ∈ V_j} (d_j(v) - D_j)^2` (Section 3). -/
def err (V_j : Finset V) (D : ℝ) : ℝ := ∑ v ∈ V_j, ((G.deg V_j v : ℝ) - D)^2

/-- Live vertex set `V_j` after `j` offers (newest offer at index `0`). -/
def play (V₀ : Finset V) : {j : ℕ} → (Fin j → E) → Finset V
  | 0, _ => V₀
  | _+1, w => G.step (play V₀ (Fin.tail w)) (w 0)

@[simp] theorem mem_active {e : E} {V_j : Finset V} :
    e ∈ G.active V_j ↔ e ∈ G.eligible ∧ G.edge e ⊆ V_j := mem_filter

@[simp] theorem mem_inc {e : E} {V_j : Finset V} {v : V} :
    e ∈ G.inc V_j v ↔ e ∈ G.active V_j ∧ v ∈ G.edge e := mem_filter

theorem step_subset (V_j : Finset V) (e : E) : G.step V_j e ⊆ V_j := by
  unfold step
  split
  · exact sdiff_subset
  · exact Subset.rfl

theorem play_subset (V₀ : Finset V) {j : ℕ} (w : Fin j → E) : G.play V₀ w ⊆ V₀ := by
  induction j with
  | zero => rw [play]
  | succ j ih =>
    rw [play]
    exact (G.step_subset _ _).trans (ih _)

theorem deg_le (V_j : Finset V) (v : V) : G.deg V_j v ≤ B := by
  refine le_trans (card_le_card ?_) (G.degree v)
  intro e he
  simp_all

theorem err_nonneg (V_j : Finset V) (D : ℝ) : 0 ≤ G.err V_j D :=
  sum_nonneg fun _ _ => sq_nonneg _

end System

/-- Deterministic degree trajectory `D_j` with decrement
`u_j = (k - 1) D_j^2 / P` where `P` is the padded list length `Π`
(Section 3, eq. (3.2) (`eq:trajectory`)). -/
def target (k P : ℕ) (D₀ : ℝ) : ℕ → ℝ
  | 0 => D₀
  | j+1 => let D_j := target k P D₀ j
           let u_j := ((k:ℝ)-1) * D_j^2 / P
           D_j - u_j

end ADCP.Packing
