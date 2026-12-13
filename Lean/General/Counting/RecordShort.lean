import General.Actions.Movement

/-!
# Recovering the row and short increments

The first component of a proposed color recovers a direction from a
source and phase. The final component then recovers the short probe at
any proposed row, even when that row was used by the actual move.
-/

noncomputable section
namespace ACPD.General.Frame
open Finset

variable {F K 𝕂 : Type} {L : ℕ} [Field F] [AddCommGroup K] [Module F K]
    [Field 𝕂] [Algebra F 𝕂]
variable (g : Frame F K 𝕂)

/-- Row and phase read from the two offsets and the reported phase. -/
def dirAt (h : K) (d : Fˣ) (h' : K) : Dir F K :=
  ((↑(d⁻¹) : F) • (h' - h), d)

@[simp] theorem dirAt_snd (h : K) (d : Fˣ) (h' : K) : (dirAt h d h').2 = d := rfl

@[simp] theorem dirAt_add (h : K) (a : Dir F K) :
    dirAt h a.2 (h + (a.2 : F) • a.1) = a := by
  refine Prod.ext ?_ rfl
  simp only [dirAt, add_sub_cancel_left, smul_smul, Units.inv_mul, one_smul]

theorem dirAt_offset (h : K) (a : Dir F K) (κ : K) :
    dirAt h a.2 (h + (a.2 : F) • a.1 + κ) = mate κ a := by
  rw [add_assoc, ← smul_mate]
  exact dirAt_add h (mate κ a)

variable [Fintype K] [DecidableEq K] [NeZero L]

/-- Sum of all short labels outside one specified row. -/
def offSum (c : K → Fin L) (i : K) : Fin L := ∑ k ∈ univ.erase i, c k

omit [AddCommGroup K] in
theorem offSum_eq_sub (c : K → Fin L) (i : K) :
    offSum c i = (∑ k, c k) - c i :=
  eq_sub_of_add_eq (sum_erase_add univ c (mem_univ i))

theorem sum_hit (a : Dir F K) (X : State K 𝕂 L) (x : 𝕂) (t : Fin L) :
    (∑ k, (g.hit a X x t).2.2 k) = (∑ k, X.2.2 k) + t := by
  simp [hit, sum_add_distrib, Pi.single_apply]

theorem offSum_hit {i : K} {a : Dir F K} (hi : i ≠ a.1) (X : State K 𝕂 L)
    (x : 𝕂) (t : Fin L) :
    offSum (g.hit a X x t).2.2 i = offSum X.2.2 i + t := by
  rw [offSum_eq_sub, sum_hit, offSum_eq_sub]
  simp only [hit, Pi.add_apply, Pi.single_eq_of_ne hi, add_zero]
  abel

theorem probe_short (a : Dir F K) (X : State K 𝕂 L) (x : 𝕂) (t : Fin L) :
    (∑ k, (g.hit a X x t).2.2 k) - offSum X.2.2 a.1 = (g.hit a X x t).2.2 a.1 := by
  rw [sum_hit, offSum_eq_sub]
  simp only [hit, Pi.add_apply, Pi.single_eq_same]
  abel

theorem line_hit_congr (a : Dir F K) (X : State K 𝕂 L) (x y : 𝕂) (t : Fin L) :
    g.line a (g.hit a X x t) = g.line a (g.hit a X y t) := by
  simp [line, hit]

theorem proposed_hit {a b : Dir F K} (hab : a.1 ≠ b.1) (X : State K 𝕂 L) (x : 𝕂) (t : Fin L) :
    g.proposed a (g.hit b X x t) =
      (X.1 + (b.2 : F) • b.1, g.label a (X.2.1 + g.axis b x), offSum X.2.2 a.1 + t) := by
  exact Prod.ext rfl (Prod.ext rfl (g.offSum_hit hab X x t))

end ACPD.General.Frame
