import Mathlib

/-! # Translating one of two permutations -/

noncomputable section
namespace ACPD.LocalCode

abbrev Code (q : ℕ) := ZMod 2 → Equiv.Perm (Fin q)

variable {q : ℕ} [NeZero q]

/-- Translate the outputs of the permutation for the opposite parity. -/
def translate (p : ZMod 2) (t : Fin q) : Equiv.Perm (Code q) where
  toFun π s := if s = p then π s else (π s).trans (Equiv.addRight t)
  invFun π s := if s = p then π s else (π s).trans (Equiv.addRight t).symm
  left_inv π := by
    funext s
    ext i
    by_cases hs : s = p <;> simp [hs]
  right_inv π := by
    funext s
    ext i
    by_cases hs : s = p <;> simp [hs]

@[simp] lemma translate_here (π : Code q) (p : ZMod 2) (t c : Fin q) :
    translate p t π p c = π p c := by
  simp [translate]

@[simp] lemma translate_there (π : Code q) (p : ZMod 2) (t c : Fin q) :
    translate p t π (p + 1) c = π (p + 1) c + t := by
  have h : p + 1 ≠ p := by simp
  simp [translate, h]

end ACPD.LocalCode
