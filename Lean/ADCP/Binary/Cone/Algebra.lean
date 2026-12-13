import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.DeriveFintype
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp

/-!
# Finite field actions, primary colors and backup lines

In the algebra below, K is any field of characteristic two. Finiteness of K
is used only for summing over rows. No restriction on the exponent of W.
-/
namespace Cone

variable {K W : Type*}
section Algebra
variable [Field K]

def ignoreRow (j P l r : K) := (r + j*l) / (l + j*P)
def increment (j P l i : K) := (l + i*P) / (i + j)

def Good (j P l r : K) : Prop :=
  l + j*P ≠ 0 ∧ ignoreRow j P l r ≠ 0 ∧ ignoreRow j P l r ≠ j

def OnCone (p l r : K) : Prop := l ≠ 0 ∧ r ≠ 0 ∧ p = l^2/r

variable [CharP K 2]

lemma cancelMiddle (x y z : K) : x + y + (z + y) = x + z := by
  rw [add_add_add_comm, CharTwo.add_self_eq_zero, add_zero]

private lemma invL (j P l u : K) : l + j*u + j*(P+u) = l + j*P := by
  rw [mul_add, cancelMiddle]

private lemma invR (j l r u : K) : r + j^2*u + j*(l+j*u) = r + j*l := by
  rw [mul_add, ← mul_assoc j j u, ← sq, cancelMiddle]

/-- Solve the second-coordinate equation in the proposed direction. -/
theorem increment_iff {j P l i u : K} (hne : i ≠ j) :
    u = increment j P l i ↔ l + j*u = i*(P+u) := by
  have hsum : i+j ≠ 0 := mt CharTwo.add_eq_zero.mp hne
  rw [increment, eq_div_iff hsum, mul_comm u, add_mul, mul_add]
  constructor
  · intro e
    calc
      _ = l + (i*u + j*u) + i*u := by
        rw [← add_assoc, add_assoc l, add_comm (i*u), ← add_assoc,
            CharTwo.add_cancel_right]
      _ = _ := by rw [e, CharTwo.add_cancel_left]
  · intro e
    calc
      _ = (l + j*u) + i*u + l := by
        rw [add_comm (i*u), add_assoc l, add_comm l, CharTwo.add_cancel_right]
      _ = _ := by rw [e, CharTwo.add_cancel_right, add_comm]

/-- Adding `increment` makes the new shifted zeroth moment nonzero. -/
theorem newP {j P l i : K} (hne : i ≠ j) :
    P + increment j P l i = (l+j*P)/(i+j) := by
  have hsum : i+j ≠ 0 := mt CharTwo.add_eq_zero.mp hne
  rw [eq_div_iff hsum, add_mul, increment, div_mul_cancel₀ _ hsum,
      mul_comm P, add_mul, add_comm (i*P) (j*P), cancelMiddle, add_comm]

/-- Forward direction of `ignoreRow`/`increment`, including the actual nonzero conditions on the endpoint. -/
theorem cone_forward {j P l r : K} (g : Good j P l r) :
    let i := ignoreRow j P l r
    let u := increment j P l i
    P + u ≠ 0 ∧ OnCone (P+u) (l+j*u) (r+j^2*u) ∧ (r+j^2*u)/(l+j*u) = i := by
  let i := ignoreRow j P l r
  let u := increment j P l i
  obtain ⟨hd, hi, hij⟩ := g
  have hp : P + u ≠ 0 := by
    unfold u i
    rw [newP hij]
    exact div_ne_zero hd (mt CharTwo.add_eq_zero.mp hij)
  have hl : l+j*u = i*(P+u) := (increment_iff hij).mp rfl
  have hln : l+j*u ≠ 0 := hl.symm ▸ mul_ne_zero hi hp
  have hr : r+j^2*u = i*(l+j*u) := by
    apply add_right_cancel (b := j*(l+j*u))
    rw [invR]
    calc
      r+j*l = i*(l+j*P) := (div_mul_cancel₀ _ hd).symm
      _ = _ := by
        rw [← invL j P l u, mul_add i, mul_left_comm i j, ← hl]
  have hrn : r+j^2*u ≠ 0 := hr.symm ▸ mul_ne_zero hi hln
  refine ⟨hp, ⟨hln, hrn, (eq_div_iff hrn).mpr ?_⟩, (div_eq_iff hln).mpr hr⟩
  rw [hr, ← mul_assoc, mul_comm (P+u), ← hl, sq]

/-- Any regular endpoint of the required colour has this same ignored row. -/
theorem cone_reverse {j P l r u : K} (hd : l+j*P ≠ 0)
    (hc : OnCone (P+u) (l+j*u) (r+j^2*u)) :
    ignoreRow j P l r = (r+j^2*u)/(l+j*u) ∧
    u = increment j P l (ignoreRow j P l r) := by
  obtain ⟨hln, hrn, hp⟩ := hc
  let s := (r+j^2*u)/(l+j*u)
  have hs : s*(l+j*u) = r+j^2*u := div_mul_cancel₀ _ hln
  have hl : l+j*u = s*(P+u) := by
    rw [hp]
    unfold s
    field_simp
  have idx : ignoreRow j P l r = s := by
    rw [ignoreRow, div_eq_iff hd, ← invL j P l u, mul_add s, mul_left_comm s j, ← hl,
        hs, invR]
  have hne : s ≠ j := by
    intro e
    apply hd
    rw [← invL j P l u, hl, e, CharTwo.add_self_eq_zero]
  exact ⟨idx, by rw [idx]; exact (increment_iff hne).mpr hl⟩

end Algebra

end Cone
