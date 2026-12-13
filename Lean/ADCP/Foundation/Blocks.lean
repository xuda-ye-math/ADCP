import Mathlib

/-! # Uniform averages and products of independent coordinates -/

noncomputable section
namespace ADCP.Blocks
open Finset
open scoped Classical BigOperators

variable (J : Type) [Fintype J] (b : ℕ)

/-- Index a long input by a block and a coordinate within that block. -/
def coord : (J × Fin b) ≃ Fin (Fintype.card J * b) :=
  Fintype.equivFinOfCardEq (by simp)

/-- Split an input of arbitrary alphabet into blocks of length `b`. -/
def split {α : Type*} : (Fin (Fintype.card J * b) → α) ≃ (J → Fin b → α) :=
  ((coord J b).symm.arrowCongr (Equiv.refl α)).trans (Equiv.curry J (Fin b) α)

theorem split_apply {α : Type*} (x : Fin (Fintype.card J * b) → α) (ν : J) (i : Fin b) :
    split J b x ν i = x (coord J b (ν, i)) := rfl

@[simp] theorem split_symm_coord {α : Type*} (x : J → Fin b → α) (ν : J) (i : Fin b) :
    (split J b).symm x (coord J b (ν, i)) = x ν i := by
  exact congrFun (congrFun ((split J b).apply_symm_apply x) ν) i

/-- Reindex a sum over a long input by the full family of blocks. -/
theorem sum_split {α : Type*} [Fintype α] {M : Type*} [AddCommMonoid M]
    (g : (J → Fin b → α) → M) :
    (∑ x : Fin (Fintype.card J * b) → α, g (split J b x)) = ∑ y, g y :=
  (split J b).sum_comp g

variable [DecidableEq J]

/-- A single projection of a uniform family has the uniform distribution. -/
theorem expect_eval {α : Type*} [Fintype α] [Nonempty α] (ν : J) (g : α → ℝ) :
    (𝔼 z : J → α, g (z ν)) = 𝔼 y, g y := by
  calc
    _ = 𝔼 p : α × ({μ : J // μ ≠ ν} → α), g p.1 :=
      Fintype.expect_equiv (Equiv.funSplitAt ν α) _ _ (fun _ => rfl)
    _ = _ := by
      rw [← univ_product_univ, expect_product]
      simp

/-- The expectation of a product of functions of separate blocks factors. -/
theorem expect_prod_eval {α : Type*} [Fintype α] (g : J → α → ℝ) :
    (𝔼 y : J → α, ∏ ν, g ν (y ν)) = ∏ ν, 𝔼 z, g ν z := by
  simp only [Fintype.expect_eq_sum_div_card, prod_div_distrib, Fintype.prod_sum,
    prod_const, card_univ, Fintype.card_fun, Nat.cast_pow]

end ADCP.Blocks
