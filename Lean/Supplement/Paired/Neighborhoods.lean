import Supplement.Paired.Moments

/-!
# Neighborhood unions in the two arrangements

Every hub has at most l private neighbors in the first graph. In the
second graph the hubs in one group reach every private leaf, and the
mass of the additional shared neighbors is negligible.
-/

noncomputable section
namespace ACPD.Mixed.Paired
open Finset Factor
open scoped Classical BigOperators

def commonSet (d l p : ℕ) : Finset (V d l p) :=
  insert (spine 0) (univ.image shared)

def leafSet (d l p : ℕ) : Finset (V d l p) := univ.image leaf

def exceptional (d l p : ℕ) : Finset (V d l p) := leafSet d l p ∪ commonSet d l p

def centers (d l p : ℕ) : Finset (V d l p) :=
  univ.image fun j : Fin d => hub (true,j)

theorem card_common (d l p : ℕ) : (commonSet d l p).card = 2*l + 1 := by
  have hi : Function.Injective (shared (d := d) (l := l) (p := p)) := by
    intro x y he
    simpa [shared] using he
  have hn : (spine 0 : V d l p) ∉ (univ.image shared) := by simp [spine, shared]
  rw [commonSet, card_insert_of_notMem hn, card_image_of_injective _ hi, card_univ]
  simp [Common]

theorem card_leaves (d l p : ℕ) : (leafSet d l p).card = 2*d*l := by
  have hi : Function.Injective (leaf (d := d) (l := l) (p := p)) := by
    intro x y he
    simpa [leaf] using he
  rw [leafSet, card_image_of_injective _ hi, card_univ]
  simp [Leaf, mul_assoc]

theorem card_centers (d l p : ℕ) : (centers d l p).card = d := by
  have hi : Function.Injective (fun j : Fin d => (hub (true,j) : V d l p)) := by
    intro x y he
    simpa [hub] using he
  rw [centers, card_image_of_injective _ hi, card_univ, Fintype.card_fin]

theorem card_exceptional (d l p : ℕ) :
    (exceptional d l p).card = 2*d*l + (2*l+1) := by
  have h : Disjoint (leafSet d l p) (commonSet d l p) := by
    apply disjoint_left.mpr
    intro x hx
    obtain ⟨y,_,rfl⟩ := mem_image.mp hx
    simp [leaf, commonSet, spine, shared]
  rw [exceptional, card_union_of_disjoint h, card_leaves, card_common]

variable {d l p : ℕ} {c : Bool} {i : Hub d} {x : V d l p}

private theorem incident (ha : (graph d l p c).Adj x (hub i)) :
    x ∈ commonSet d l p ∨ ∃ b j k, x = leaf (b,j,k) ∧ i = (if c then true else b,j) := by
  rcases x with ((z | (a | ⟨b,j,k⟩)) | t)
  · exact False.elim ha
  · exact Or.inl (mem_insert_of_mem (mem_image_of_mem shared (mem_univ a)))
  · exact Or.inr ⟨b,j,k,rfl,ha⟩
  · have h : t = 0 := ha.2
    exact Or.inl (mem_insert.mpr (Or.inl (congrArg spine h)))

theorem adj_exceptional (ha : (graph d l p c).Adj x (hub i)) :
    x ∈ exceptional d l p := by
  rcases incident ha with hx | ⟨b,j,k,rfl,_⟩
  · exact mem_union_right _ hx
  · exact mem_union_left _ (mem_image_of_mem leaf (mem_univ _))

private theorem private_bound (d l p : ℕ) (i : Hub d) :
    (((model d l p false).neighbors (hub i) \ commonSet d l p).card : ℝ) ≤ l := by
  let f := fun k : Fin l => (leaf (i.1,i.2,k) : V d l p)
  have hs : (model d l p false).neighbors (hub i) \ commonSet d l p ⊆ univ.image f := by
    intro x hx
    obtain ⟨hx,hn⟩ := mem_sdiff.mp hx
    have ha : (graph d l p false).Adj x (hub i) := (mem_filter.mp hx).2.symm
    obtain ⟨b,j,k,rfl,hi⟩ := (incident ha).resolve_left hn
    exact mem_image.mpr ⟨k, mem_univ _, by unfold f; rw [hi]; rfl⟩
  exact Nat.cast_le.mpr ((card_le_card hs).trans
    (card_image_le.trans_eq (card_univ.trans (Fintype.card_fin l))))

/-- In the first graph the private part of any union costs no more
than l per hub. -/
theorem first_surplus {r : ℝ} (hr : (l:ℝ) ≤ r) (hd : 2*(d:ℝ)+2 ≤ r) (p : ℕ) :
    (model d l p false).surplus r ≤ (2*l+1)/size d l p := by
  have h : (model d l p false).surplus r ≤ (model d l p false).mass (commonSet d l p) := by
    apply Hubs.surplus_shared
    intro x
    by_cases hx : ∃ i : Hub d, x = hub i
    · obtain ⟨i,rfl⟩ := hx
      exact (private_bound d l p i).trans hr
    have hu := ordinary_bound (d := d) (l := l) (p := p) (x := x) false (not_exists.mp hx)
    refine le_trans ?_ (hu.trans hd)
    exact Nat.cast_le.mpr (card_le_card sdiff_subset)
  refine h.trans_eq ?_
  change ((commonSet d l p).card : ℝ) / Fintype.card (model d l p false).V = _
  rw [size_eq, card_common]
  push_cast
  rfl

theorem leaves_hit (d l p : ℕ) :
    leafSet d l p ⊆ (model d l p true).openSet (centers d l p) := by
  intro x hx
  obtain ⟨⟨b,j,k⟩,_,rfl⟩ := mem_image.mp hx
  have hi : (hub (true,j) : V d l p) ∈ centers d l p :=
    mem_image_of_mem (fun j : Fin d => hub (true,j)) (mem_univ j)
  exact mem_openSet.mpr ⟨hub (true,j), hi, rfl⟩

theorem hit_subset (d l p : ℕ) :
    (model d l p true).openSet (centers d l p) ⊆ exceptional d l p := by
  intro x hx
  obtain ⟨y,hy,hxy⟩ := mem_openSet.mp hx
  change V d l p at y
  change y ∈ centers d l p at hy
  obtain ⟨j,_,rfl⟩ := mem_image.mp hy
  exact adj_exceptional (i := (true,j)) (c := true) hxy

theorem exception_mass (d l p : ℕ) :
    (model d l p true).mass (exceptional d l p) =
      2*d*l / size d l p + (2*l+1) / size d l p := by
  change ((exceptional d l p).card : ℝ) / Fintype.card (model d l p true).V = _
  rw [size_eq, card_exceptional, ← add_div]
  push_cast
  rfl

theorem hit_mass (d l p : ℕ) :
    2*(d:ℝ)*l / size d l p ≤
      (model d l p true).mass ((model d l p true).openSet (centers d l p)) := by
  rw [mass, size_eq]
  refine div_le_div_of_nonneg_right ?_ (size_pos _ _ _).le
  exact_mod_cast (card_leaves d l p).symm.le.trans (card_le_card (leaves_hit d l p))

theorem coverage_rate (d l p : ℕ) :
    (2*(l:ℝ)) * (model d l p true).mass (centers d l p) ≤
      (model d l p true).mass ((model d l p true).openSet (centers d l p)) := by
  refine le_trans (le_of_eq ?_) (hit_mass d l p)
  change (2*(l:ℝ)) * ((centers d l p).card / (Fintype.card (model d l p true).V : ℝ)) = _
  rw [size_eq, card_centers]
  ring

end ACPD.Mixed.Paired
