import ACPD.Binary.Virtual
import ACPD.Binary.Cone

/-!
# Realizing block movements in the cone model

Write each row of a cone point as an element of the additive group
`ZMod 2 × K × W`. A block contributes only to its own row. Its bit, field
coordinate and binary vector change by fixed increments on every flip,
whereas its cyclic coordinate changes by the difference of the labels.
-/

noncomputable section
open Cone Finset
namespace ACPD.ConeModel

def bit : Bool ≃ ZMod 2 where
  toFun b := if b then 1 else 0
  invFun a := decide (a = 1)
  left_inv := by decide
  right_inv := by decide

lemma bit_not (b : Bool) : bit (!b) = bit b + 1 := by decide +revert

abbrev Rows (K W : Type) := K → ZMod 2 × K × W

def rows {K W : Type} : Point K W ≃ Rows K W where
  toFun x k := (bit (x.t k), x.a k, x.d k)
  invFun z := ⟨fun k => bit.symm (z k).1, fun k => (z k).2.1, fun k => (z k).2.2⟩
  left_inv x := by simp
  right_inv z := by funext k; simp

section Shift
variable {K W : Type} [Field K] [AddCommGroup W]

/-- Translate all rows at once, including their parity bits. -/
def shift (z : Rows K W) : Equiv.Perm (Point K W) :=
  (rows.trans (Equiv.addRight z)).trans rows.symm

lemma rows_shift (z : Rows K W) (x : Point K W) : rows (shift z x) = rows x + z := by
  simp [shift]

variable [DecidableEq K]

def delta (e : Act K W) : Rows K W :=
  Pi.single e.row (1, e.u, e.v)

lemma rows_move (x : Point K W) (e : Act K W) :
    rows (move x e) = rows x + delta e := by
  funext k
  by_cases hk : k = e.row
  · subst k
    simp [rows, move, delta, bit_not]
  · simp [rows, move, delta, hk, Pi.single_eq_of_ne]

end Shift

section Blocks
variable {K H : Type} [Field K] [AddCommGroup H] [DecidableEq K] {q : ℕ} [NeZero q]

/-- The contribution of a block to the simultaneous translation. -/
def contribution (j : K × K × H) (p : ZMod 2) (v : Fin q) : Rows K (H × Fin q) :=
  Pi.single j.1 (p, if p = 1 then j.2.1 else 0, (if p = 1 then j.2.2 else 0, v))

variable [CharP K 2]

lemma contribution_flip (hH : ∀ h : H, h + h = 0) (j : K × K × H) (p : ZMod 2)
    (u v : Fin q) :
    contribution j (p + 1) v = contribution j p u +
      delta (K := K) (W := H × Fin q) ⟨j.1, j.2.1, (j.2.2, v - u)⟩ := by
  unfold contribution delta
  rw [← Pi.single_add]
  rcases (show ∀ t : ZMod 2, t = 0 ∨ t = 1 by decide) p with rfl | rfl <;>
    simp [Prod.mk_add_mk, CharTwo.add_self_eq_zero, hH]

variable [Fintype K] [Fintype H]

def displacement (p : K × K × H → ZMod 2) (l : K × K × H → Fin q) : Rows K (H × Fin q) :=
  ∑ j, contribution j (p j) (l j)

variable [DecidableEq H]

lemma displacement_update (hH : ∀ h : H, h + h = 0) (p : K × K × H → ZMod 2)
    (l : K × K × H → Fin q) (j : K × K × H) (v : Fin q) :
    displacement (Function.update p j (p j + 1)) (Function.update l j v) =
      displacement p l + delta ⟨j.1, j.2.1, (j.2.2, v - l j)⟩ := by
  let z := delta (K := K) (W := H × Fin q) ⟨j.1, j.2.1, (j.2.2, v - l j)⟩
  have h (i : K × K × H) :
      contribution i (Function.update p j (p j + 1) i) (Function.update l j v i) =
        contribution i (p i) (l i) + if i = j then z else 0 := by
    by_cases hi : i = j
    · subst i
      simp only [Function.update_self, ite_true]
      exact contribution_flip hH j (p j) (l j) v
    · simp [hi]
  unfold displacement
  simp_rw [h]
  rw [sum_add_distrib, Fintype.sum_ite_eq']

end Blocks

/-- A block `(j,t,v₀)` with cyclic increment `v₁` acts by the cone translation
with row `j`, field increment `t`, and vector increment `(v₀,v₁)`. -/
def movement (K H : Type) [Field K] [Fintype K] [CharP K 2] [DecidableEq K]
    [AddCommGroup H] [Fintype H] [DecidableEq H] (hH : ∀ h : H, h + h = 0)
    (q : ℕ) [NeZero q] : Movement (K × K × H) (Point K (H × Fin q)) q where
  act j v := translation ⟨j.1, j.2.1, (j.2.2, v)⟩
  shift p l := shift (displacement p l)
  spec p l j v ξ := by
    apply rows.injective
    change rows _ = rows (move _ ⟨j.1, j.2.1, (j.2.2, v - l j)⟩)
    rw [rows_shift, displacement_update hH, rows_move, rows_shift, add_assoc]

section Interface
variable {K H : Type} [Field K] [Fintype K] [CharP K 2] [DecidableEq K]
  [AddCommGroup H] [Fintype H] [DecidableEq H] (hH : ∀ h : H, h + h = 0)
  {q : ℕ} [NeZero q]

theorem movement_act (j : K × K × H) (v : Fin q) :
    (movement K H hH q).act j v = translation ⟨j.1, j.2.1, (j.2.2, v)⟩ := rfl

@[simp] theorem movement_act_apply (j : K × K × H) (v : Fin q) (x : Point K (H × Fin q)) :
    (movement K H hH q).act j v x = move x ⟨j.1, j.2.1, (j.2.2, v)⟩ := rfl

@[simp] theorem movement_act_symm_apply (j : K × K × H) (v : Fin q)
    (x : Point K (H × Fin q)) :
    ((movement K H hH q).act j v).symm x = back x ⟨j.1, j.2.1, (j.2.2, v)⟩ := rfl

theorem movement_shift_rows (p : K × K × H → ZMod 2) (l : K × K × H → Fin q)
    (ξ : Point K (H × Fin q)) :
    rows ((movement K H hH q).shift p l ξ) = rows ξ + displacement p l :=
  rows_shift _ _

end Interface

end ACPD.ConeModel
