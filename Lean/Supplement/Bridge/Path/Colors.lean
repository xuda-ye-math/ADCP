import Supplement.Bridge.Path.Interior

/-!
# A cyclic coloring of path powers

At an interior word both signs of each of the increments from 1 to n
are available. Together with zero these exhaust the cyclic group.
-/

noncomputable section
namespace ACPD.Mixed.Bridge.PathCover
open Finset SimpleGraph
open scoped BigOperators Classical

variable {m n : ℕ}

/-- Every nonzero residue has a representative of absolute value at most n. -/
private theorem increments (d : ZMod (2*n+1)) :
    d = 0 ∨ ∃ i : Fin n, d = ↑(i.val+1) ∨ d = -↑(i.val+1) := by
  by_cases h : d = 0
  · exact Or.inl h
  have hpos : d.val ≠ 0 := mt (ZMod.val_eq_zero d).mp h
  have hlt := ZMod.val_lt d
  by_cases hlo : d.val ≤ n
  · let i : Fin n := ⟨d.val-1,by omega⟩
    refine Or.inr ⟨i,Or.inl ?_⟩
    rw [show i.val+1 = d.val by dsimp [i]; omega,ZMod.natCast_zmod_val]
  let i : Fin n := ⟨2*n-d.val,by omega⟩
  refine Or.inr ⟨i,Or.inr ?_⟩
  have hi : d.val+(i.val+1) = 2*n+1 := by dsimp [i]; omega
  rw [eq_neg_iff_add_eq_zero,← ZMod.natCast_zmod_val d,
    ← Nat.cast_add,hi,ZMod.natCast_self]

def color (x : Power.Vec (Fin m) n) : ZMod (2*n+1) :=
  ∑ i, ((i.val+1 : ℕ) : ZMod (2*n+1)) * (x i).val

private theorem forward {x y : Power.Vec (Fin m) n} {i : Fin n}
    (hi : (x i).val + 1 = (y i).val) (he : ∀ j, j ≠ i → x j = y j) :
    color y - color x = ↑(i.val+1) := by
  unfold color
  rw [← sum_sub_distrib,sum_eq_single_of_mem i (mem_univ i)]
  · rw [← hi,Nat.cast_add (x i).val,Nat.cast_one,mul_add,mul_one,add_sub_cancel_left]
  intro j _ hj
  rw [he j hj,sub_self]

theorem reach_color [NeZero m] {x : Power.Vec (Fin m) n}
    (hx : x ∈ interior m n) (c : ZMod (2*n+1)) :
    ∃ y, Power.Touch (pathGraph m) x y ∧ color y = c := by
  rcases increments (c - color x) with h | ⟨i,h⟩
  · exact ⟨x,Or.inl rfl,(sub_eq_zero.mp h).symm⟩
  obtain ⟨hlo,hhi⟩ := interior_step m n hx i
  rcases h with h|h
  · let y := Function.update x i (⟨(x i).val+1,hhi⟩ : Fin m)
    have hi : (x i).val + 1 = (y i).val := by simp [y]
    have he : ∀ j, j ≠ i → x j = y j := fun _ hj =>
      (Function.update_of_ne hj _ _).symm
    refine ⟨y, Or.inr ⟨i,pathGraph_adj.mpr (Or.inl hi),he⟩,?_⟩
    exact sub_left_inj.mp ((forward hi he).trans h.symm)
  let y := Function.update x i (⟨(x i).val-1,by omega⟩ : Fin m)
  have hi : (y i).val + 1 = (x i).val := by
    simp only [y,Function.update_self]
    omega
  have he : ∀ j, j ≠ i → x j = y j := fun _ hj =>
    (Function.update_of_ne hj _ _).symm
  refine ⟨y, Or.inr ⟨i,pathGraph_adj.mpr (Or.inr hi),he⟩,?_⟩
  have hr := forward hi (fun j hj => (he j hj).symm)
  rw [← hr,neg_sub] at h
  exact sub_left_inj.mp h.symm

end ACPD.Mixed.Bridge.PathCover
