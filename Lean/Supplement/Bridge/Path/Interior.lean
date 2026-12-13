import Supplement.Bridge.Powers

/-!
# Boundary words in a power of a path

A word is interior when all its coordinates avoid the two endpoints.
Its complement has relative size at most twice the dimension divided
by the number of letters. This holds in dimension zero as well.
-/

noncomputable section
namespace ACPD.Mixed.Bridge.PathCover
open Finset
open scoped BigOperators Classical

variable (m : ℕ) [NeZero m] (n : ℕ)

private def lastLetter : Fin m := ⟨m-1,by have := NeZero.ne m; omega⟩

private def middle : Finset (Fin m) := (univ.erase 0).erase (lastLetter m)

def interior : Finset (Power.Vec (Fin m) n) :=
  Fintype.piFinset fun _ : Fin n => middle m

theorem interior_step {x : Power.Vec (Fin m) n} (hx : x ∈ interior m n) (i : Fin n) :
    0 < (x i).val ∧ (x i).val + 1 < m := by
  have hi : x i ∈ middle m := Fintype.mem_piFinset.mp hx i
  obtain ⟨hhi,hlo⟩ := mem_erase.mp hi
  have h₁ : (x i).val ≠ m-1 := fun he => hhi (Fin.ext he)
  have h₂ : (x i).val ≠ 0 := fun he => (mem_erase.mp hlo).1 (Fin.ext he)
  omega

private theorem middle_card (hm : 2 ≤ m) : (middle m).card = m-2 := by
  have h : lastLetter m ≠ 0 := by
    intro he
    have hv := congrArg Fin.val he
    change m-1 = 0 at hv
    omega
  rw [middle,card_erase_of_mem (mem_erase.mpr ⟨h,mem_univ _⟩),
    card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
  omega

theorem boundary_bound (hm : 2 ≤ m) :
    (((interior m n)ᶜ.card : ℝ) / Fintype.card (Power.Vec (Fin m) n)) ≤ 2*(n:ℝ)/m := by
  have hcard : (interior m n).card = (m-2)^n := by
    rw [interior,Fintype.card_piFinset,prod_const,card_univ,Fintype.card_fin,middle_card m hm]
  have hp : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hbase : (-2 : ℝ) ≤ -2 / m := by
    rw [le_div_iff₀ hp]
    linarith only [show (2 : ℝ) ≤ m by exact_mod_cast hm]
  have he : ((m:ℝ)-2)/m = 1 + -2/(m:ℝ) := by field_simp; ring
  rw [card_compl,Nat.cast_sub (card_le_univ _),hcard,Power.card_vec,Fintype.card_fin,
    Nat.cast_pow,Nat.cast_pow,Nat.cast_sub hm,Nat.cast_ofNat,
    sub_div,div_self (by positivity),← div_pow,he]
  rw [show 2*(n:ℝ)/m = -((n:ℝ) * (-2/(m:ℝ))) by ring]
  linarith only [one_add_mul_le_pow hbase n]

end ACPD.Mixed.Bridge.PathCover
