import Supplement.Paired.Graph

/-!
# Preserving the degree data on unordered edges

The change of graph swaps the two hubs with the same index precisely
when the opposite endpoint requests this switch. This involution acts
on unordered edges and preserves both endpoint degrees.
-/

noncomputable section
namespace ADCP.Mixed
open Finset SimpleGraph Factor
open scoped Classical BigOperators

section Data

variable {W : Type} [Fintype W]

/-- Number of undirected edges whose two endpoint degrees form the
specified unordered pair. Edges between equal degrees are counted once. -/
def endpointCount (G : SimpleGraph W) (i j : ℕ) : ℕ :=
  {e : Sym2 W | e ∈ G.edgeSet ∧ e.map (fun x => G.degree x) = s(i,j)}.ncard

/-- Largest degree of a neighbor, with value zero at isolated vertices. -/
def largestNeighbor (G : SimpleGraph W) (x : W) : ℕ :=
  (G.neighborFinset x).sup (fun y => G.degree y)

/-- The first and last equalities hold pointwise on a common vertex set.
In particular the joint distribution at a uniform vertex is unchanged. -/
structure SameDegreeData (G H : SimpleGraph W) : Prop where
  degrees : ∀ x, G.degree x = H.degree x
  endpoints : ∀ i j, endpointCount G i j = endpointCount H i j
  largest : ∀ x, largestNeighbor G x = largestNeighbor H x

theorem SameDegreeData.joint {G H : SimpleGraph W} (h : SameDegreeData G H) (i j : ℕ) :
    (univ.filter fun x => G.degree x = i ∧ largestNeighbor G x = j).card =
      (univ.filter fun x => H.degree x = i ∧ largestNeighbor H x = j).card := by
  simp_rw [h.degrees,h.largest]

end Data

namespace Paired

variable {d l p : ℕ}

theorem deg_nat (c : Bool) (x : V d l p) :
    ((graph d l p c).degree x : ℝ) = (model d l p c).deg x :=
  (deg_eq_degree (model d l p c) x).symm

theorem same_degree (x : V d l p) :
    (graph d l p false).degree x = (graph d l p true).degree x := by
  apply Nat.cast_injective (R := ℝ)
  rw [deg_nat, deg_nat, degree_eq]

private def flag : V d l p → Bool
  | .inl (.inr (.inl (i,_))) => i
  | .inl (.inr (.inr (i,_,_))) => !i
  | _ => false

private def toggle (b : Bool) : V d l p → V d l p
  | .inl (.inl (i,j)) => hub (if b then !i else i,j)
  | z => z

def switch (x y : V d l p) := toggle (flag x) y

theorem switch_cancel (x y : V d l p) : switch x (switch x y) = y := by
  rcases y with ((⟨i,j⟩ | y) | y)
  · cases h : flag x <;> simp [switch, h, toggle, hub]
  · rfl
  · rfl

theorem switch_first (x y z : V d l p) : switch (switch x y) z = switch y z := by
  rcases y with ((⟨i,j⟩ | (⟨i,r⟩ | ⟨i,j,r⟩)) | t) <;> rfl

theorem switch_degree (x y : V d l p) :
    (graph d l p false).degree y = (graph d l p true).degree (switch x y) := by
  rw [same_degree]
  rcases y with ((⟨i,j⟩ | y) | y)
  · apply Nat.cast_injective (R := ℝ)
    rw [deg_nat,deg_nat]
    exact (hub_deg d l p true (i,j)).trans
      (hub_deg d l p true (if flag x then !i else i,j)).symm
  · rfl
  · rfl

private theorem switch_link (p : ℕ) (i : Bool) (j : Fin d) (z : Other d l) :
    link false (i,j) z ↔
      link true (if flag (p := p) (.inl (.inr z)) then !i else i,j) z := by
  rcases z with (⟨b,r⟩ | ⟨b,k,r⟩) <;> cases i <;> cases b <;> simp [link, flag]

theorem switch_adj (x y : V d l p) :
    (graph d l p false).Adj x y ↔ (graph d l p true).Adj (switch y x) (switch x y) := by
  rcases x with ((⟨i,j⟩ | z) | t) <;> rcases y with ((⟨b,k⟩ | w) | u) <;> try rfl
  · exact switch_link p i j w
  · exact switch_link p b k z

private def edgeSwitch : Sym2 (V d l p) → Sym2 (V d l p) :=
  Sym2.lift ⟨fun x y => s(switch y x, switch x y), fun _ _ => Sym2.eq_swap⟩

private theorem edgeSwitch_cancel :
    Function.Involutive (edgeSwitch (d := d) (l := l) (p := p)) := by
  intro e
  induction e using Sym2.ind with
  | _ x y =>
    change s(switch (switch x y) (switch y x), switch (switch y x) (switch x y)) = s(x,y)
    rw [switch_first, switch_first y x, switch_cancel, switch_cancel]

private theorem edgeSwitch_iff (e : Sym2 (V d l p)) (i j : ℕ) :
    (e ∈ (graph d l p false).edgeSet ∧
      e.map (fun x => (graph d l p false).degree x) = s(i,j)) ↔
    (edgeSwitch e ∈ (graph d l p true).edgeSet ∧
      (edgeSwitch e).map (fun x => (graph d l p true).degree x) = s(i,j)) := by
  induction e using Sym2.ind with
  | _ x y =>
    change ((graph d l p false).Adj x y ∧
      s((graph d l p false).degree x, (graph d l p false).degree y) = s(i,j)) ↔
        ((graph d l p true).Adj (switch y x) (switch x y) ∧
          s((graph d l p true).degree (switch y x),
            (graph d l p true).degree (switch x y)) = s(i,j))
    rw [switch_adj, switch_degree y x, switch_degree x y]

theorem endpoint_eq (d l p i j : ℕ) :
    endpointCount (graph d l p false) i j = endpointCount (graph d l p true) i j := by
  refine Set.ncard_congr (fun e _ => edgeSwitch e)
    (fun e he => (edgeSwitch_iff e i j).mp he)
    (fun _ _ _ _ h => edgeSwitch_cancel.injective h) ?_
  intro e he
  exact ⟨edgeSwitch e, (edgeSwitch_iff (edgeSwitch e) i j).mpr
    (by rw [edgeSwitch_cancel]; exact he), edgeSwitch_cancel e⟩

end Paired
end ADCP.Mixed
