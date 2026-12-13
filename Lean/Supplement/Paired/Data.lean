import Supplement.Paired.Edges

/-!
# Largest degree among neighbors

At a hub the anchor of the path is always a neighbor of largest
degree. Away from the hubs the edge switch is a bijection on the
neighbors of the fixed vertex.
-/

noncomputable section
namespace ACPD.Mixed.Paired
open Finset SimpleGraph Factor
open scoped Classical BigOperators

variable {d l p : ℕ}

private theorem adjacent {x y : V d l p} {c : Bool} :
    y ∈ (graph d l p c).neighborFinset x ↔ (graph d l p c).Adj x y := by
  rw [mem_neighborFinset]

private theorem hub_upper (hd : 0 < d) (c : Bool) (i : Hub d) (y : V d l p)
    (ha : (graph d l p c).Adj (hub i) y) :
    (graph d l p c).degree y ≤ (graph d l p c).degree (spine 0) := by
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  apply (Nat.cast_le (α := ℝ)).mp
  rw [deg_nat, deg_nat, spine_deg, ite_eq_left rfl]
  rcases y with ((j | (z | k)) | t)
  · exact False.elim ha
  · rw [share_deg]
    linarith only [hd', Nat.cast_nonneg ((pathGraph (p+1)).degree 0) (α := ℝ)]
  · rw [leaf_deg]
    linarith only [hd', Nat.cast_nonneg ((pathGraph (p+1)).degree 0) (α := ℝ)]
  · have ht : t = 0 := ha.2
    rw [ht, spine_deg, ite_eq_left rfl]

theorem hub_largest (hd : 0 < d) (c : Bool) (i : Hub d) :
    largestNeighbor (graph d l p c) (hub i) = (graph d l p c).degree (spine 0) := by
  unfold largestNeighbor
  apply le_antisymm
  · exact Finset.sup_le fun y hy => hub_upper hd c i y (adjacent.mp hy)
  · exact Finset.le_sup (f := fun x => (graph d l p c).degree x) (adjacent.mpr
      (show (graph d l p c).Adj (hub i) (spine 0) from ⟨trivial, rfl⟩))

theorem fixed_largest (x : V d l p) (hx : ∀ y, switch y x = x) :
    largestNeighbor (graph d l p false) x = largestNeighbor (graph d l p true) x := by
  have h (y) : (graph d l p false).Adj x y ↔ (graph d l p true).Adj x (switch x y) := by
    rw [switch_adj, hx]
  unfold largestNeighbor
  apply le_antisymm
  · refine Finset.sup_le fun y hy => ?_
    rw [switch_degree x y]
    exact Finset.le_sup (f := fun x => (graph d l p true).degree x)
      (adjacent.mpr ((h y).mp (adjacent.mp hy)))
  · refine Finset.sup_le fun y hy => ?_
    have hs : (graph d l p false).Adj x (switch x y) :=
      (h (switch x y)).mpr (by rw [switch_cancel]; exact adjacent.mp hy)
    have hd := switch_degree x (switch x y)
    rw [switch_cancel] at hd
    rw [← hd]
    exact Finset.le_sup (f := fun x => (graph d l p false).degree x) (adjacent.mpr hs)

theorem largest_eq (hd : 0 < d) (x : V d l p) :
    largestNeighbor (graph d l p false) x = largestNeighbor (graph d l p true) x := by
  rcases x with ((i | z) | t)
  · exact (hub_largest hd false i).trans
      ((same_degree (spine 0)).trans (hub_largest hd true i).symm)
  · exact fixed_largest _ (fun _ => rfl)
  · exact fixed_largest _ (fun _ => rfl)

theorem data (hd : 0 < d) (l p : ℕ) :
    SameDegreeData (graph d l p false) (graph d l p true) :=
  ⟨same_degree,endpoint_eq d l p,largest_eq hd⟩

end ACPD.Mixed.Paired
