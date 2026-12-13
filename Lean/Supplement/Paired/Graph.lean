import Supplement.Hubs.Join
import Supplement.Hubs.Basic

/-!
# Two connected graphs with the same degree data

The two groups of hubs both have size d. The parameter concentrated
routes all common neighbors to group false and all private leaves to
group true. With it turned off, each group gets one set of common
neighbors and half of the private leaves.
-/

noncomputable section
namespace ACPD.Mixed.Paired
open Factor Finset SimpleGraph
open scoped Classical BigOperators

abbrev Hub (d : ℕ) := Bool × Fin d
abbrev Common (l : ℕ) := Bool × Fin l
abbrev Leaf (d l : ℕ) := Bool × Fin d × Fin l
abbrev Other (d l : ℕ) := Common l ⊕ Leaf d l
abbrev Core (d l : ℕ) := Hub d ⊕ Other d l
abbrev V (d l p : ℕ) := Core d l ⊕ Fin (p+1)

variable {d l p : ℕ}

abbrev hub (i : Hub d) : V d l p := .inl (.inl i)
abbrev shared (i : Common l) : V d l p := .inl (.inr (.inl i))
abbrev leaf (i : Leaf d l) : V d l p := .inl (.inr (.inr i))
abbrev spine (i : Fin (p+1)) : V d l p := .inr i

def link (concentrated : Bool) (i : Hub d) : Other d l → Prop
  | .inl (b,_) => i.1 = (if concentrated then false else b)
  | .inr (b,j,_) => i = (if concentrated then true else b, j)

def internal (d l : ℕ) (c : Bool) : SimpleGraph (Core d l) where
  Adj x y := match x,y with
    | .inl i, .inr v => link c i v
    | .inr v, .inl i => link c i v
    | _, _ => False
  symm.symm x y := by cases x <;> cases y <;> exact fun h => h
  loopless.irrefl x := by cases x <;> exact id

def isHub : Core d l → Prop
  | .inl _ => True
  | .inr _ => False

def graph (d l p : ℕ) (c : Bool) : SimpleGraph (V d l p) :=
  PathJoin.graph (internal d l c) isHub p

abbrev model (d l p : ℕ) (c : Bool) : Factor :=
  PathJoin.factor (internal d l c) isHub p

theorem connected (hd : 0 < d) (l p : ℕ) (c : Bool) : (graph d l p c).Connected := by
  apply PathJoin.connected
  rintro (i | (⟨b,k⟩ | ⟨b,j,k⟩))
  · exact Or.inl trivial
  · exact Or.inr ⟨.inl (if c then false else b, ⟨0,hd⟩), rfl, trivial⟩
  · exact Or.inr ⟨.inl (if c then true else b, j), rfl, trivial⟩

theorem order (d l p : ℕ) (c : Bool) :
    Fintype.card (model d l p c).V = 2*d + (2*l + 2*(d*l)) + (p+1) := by
  rw [model, PathJoin.order]
  simp [Core, Other, Hub, Common, Leaf]

theorem sum_hubs (d l : ℕ) :
    (∑ x : Core d l, if isHub x then (1:ℝ) else 0) = 2 * d := by
  rw [Fintype.sum_sum_type]
  simp [isHub, Hub]

theorem spine_deg (d l p : ℕ) (c : Bool) (i : Fin (p+1)) :
    (model d l p c).deg (spine i) =
      (if i = 0 then 2 * (d:ℝ) else 0) + ((pathGraph (p+1)).degree i : ℝ) := by
  rw [PathJoin.deg_right (internal d l c) isHub p i, sum_hubs]

theorem share_deg (d l p : ℕ) (c : Bool) (i : Common l) :
    (model d l p c).deg (shared i) = d := by
  rw [PathJoin.deg_left (internal d l c) isHub p (.inr (.inl i))]
  obtain ⟨b,k⟩ := i
  rw [Fintype.sum_sum_type]
  rw [Fintype.sum_prod_type]
  simp [internal, isHub, link]

theorem leaf_deg (d l p : ℕ) (c : Bool) (i : Leaf d l) :
    (model d l p c).deg (leaf i) = 1 := by
  rw [PathJoin.deg_left (internal d l c) isHub p (.inr (.inr i))]
  obtain ⟨b,j,k⟩ := i
  rw [Fintype.sum_sum_type]
  simp [internal, isHub, link]

theorem hub_deg (d l p : ℕ) (c : Bool) (i : Hub d) :
    (model d l p c).deg (hub i) = 2 * l + 1 := by
  rw [PathJoin.deg_left (internal d l c) isHub p (.inl i)]
  obtain ⟨b,j⟩ := i
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool]
  cases c <;> cases b <;>
    simp [internal, isHub, link, two_mul]

theorem degree_eq (d l p : ℕ) (x : V d l p) :
    (model d l p false).deg x = (model d l p true).deg x := by
  rcases x with ((i | (i | i)) | i)
  · exact (hub_deg d l p false i).trans (hub_deg d l p true i).symm
  · exact (share_deg d l p false i).trans (share_deg d l p true i).symm
  · exact (leaf_deg d l p false i).trans (leaf_deg d l p true i).symm
  · exact (spine_deg d l p false i).trans (spine_deg d l p true i).symm

end ACPD.Mixed.Paired
