import ACPD.P3.Lift

/-!
# Averaging the binary lift

First fix the code permutations and the initial state and average over binary
inputs. Then average over the seed. The shifted state is uniform conditional
on the input and codes, and reindexing the latter gives one seed per block.
-/

noncomputable section
namespace ACPD.Lift
open Finset Blocks LocalCode
open scoped BigOperators

variable {J X : Type} {b q r : ℕ} [Fintype J] [DecidableEq J]

section FixedSeed
variable (m : Movement J X q) (R : Rule J X q r) (F : Coloring b q) (π : J → Code q) (ξ : X)

/-- Mean number of distinct colors reached while holding the table fixed. -/
def seen : ℝ :=
  𝔼 z : Word (Fintype.card J * b) × Bits (Fintype.card J * b),
    ((frozen m R (state m F π ξ z.2 (endB z.1)) (table F π z.2 (endB z.1))).card : ℝ)

/-- Mean number of moves whose destinations query the moving block. -/
def lost : ℝ :=
  𝔼 z : Word (Fintype.card J * b) × Bits (Fintype.card J * b),
    (losses m R (state m F π ξ z.2 (endB z.1)) : ℝ)

/-- Mean number of blocks queried at the compressed state. -/
def queried : ℝ :=
  𝔼 z : Word (Fintype.card J * b) × Bits (Fintype.card J * b),
    ((R.query (state m F π ξ z.2 (endB z.1))).card : ℝ)

theorem seen_nonneg : 0 ≤ seen m R F π ξ :=
  expect_nonneg fun _ _ => Nat.cast_nonneg _

theorem lost_nonneg : 0 ≤ lost m R F π ξ :=
  expect_nonneg fun _ _ => Nat.cast_nonneg _

theorem queried_nonneg : 0 ≤ queried m R F π ξ :=
  expect_nonneg fun _ _ => Nat.cast_nonneg _

/-- The frozen color count is bounded by the total number of permitted moves. -/
theorem seen_le [NeZero q] : seen m R F π ξ ≤ (Fintype.card J : ℝ) * meanU F := by
  rw [seen, ← mean_available J b F, mean_eq_expect]
  refine expect_le_expect fun z _ => ?_
  exact_mod_cast frozen_le_sum m R F π z.2 (endB z.1) (state m F π ξ z.2 (endB z.1))

/-- Average the loss bound over inputs at this seed. -/
theorem seen_le_meanU_add_lost :
    seen m R F π ξ ≤ meanU (color m R F π ξ) + lost m R F π ξ := by
  rw [seen, meanU, mean_eq_expect, lost, ← expect_add_distrib]
  refine expect_le_expect fun z _ => ?_
  exact_mod_cast frozen_le m R F π ξ z.2 (endB z.1)

/-- The contribution of queried blocks to mask sensitivity is at most their
mean count times the block length. -/
theorem meanI_le :
    meanI (color m R F π ξ) ≤
      (Fintype.card J : ℝ) * meanI F + b * queried m R F π ξ := by
  rw [← mean_sensitive J b F, meanI, mean_eq_expect, mean_eq_expect, queried, mul_expect,
    ← expect_add_distrib]
  refine expect_le_expect fun z _ => ?_
  exact_mod_cast sensitive_le m R F π ξ z.2 (endB z.1)

end FixedSeed

/-- Regroup the input pair and family of permutations into a family of
independent triples `(word, bits, code)`. -/
def seedEquiv (J : Type) [Fintype J] (b q : ℕ) :
    ((Word (Fintype.card J * b) × Bits (Fintype.card J * b)) × (J → Code q)) ≃
      (J → BlockSeed b q) :=
  (((splitPair J b).prodCongr (Equiv.refl (J → Code q))).trans
    (Equiv.arrowProdEquivProdArrow J (fun _ => Word b × Bits b) (fun _ => Code q)).symm).trans
    (Equiv.piCongrRight (fun _ => Equiv.prodAssoc (Word b) (Bits b) (Code q)))

omit [DecidableEq J] in
@[simp] theorem seedEquiv_apply
    (p : (Word (Fintype.card J * b) × Bits (Fintype.card J * b)) × (J → Code q)) (ν : J) :
    seedEquiv J b q p ν = (split J b p.1.1 ν, split J b p.1.2 ν, p.2 ν) := rfl

section AllSeeds
variable [Fintype X] (m : Movement J X q) (R : Rule J X q r) (F : Coloring b q)

/-- The joint law of compressed state and permitted moves at a uniform input
and seed. The state is uniform and independent of the entire table. -/
theorem expect_state_table (g : X → Table J q → ℝ) :
    (𝔼 p : (J → Code q) × X,
      𝔼 z : Word (Fintype.card J * b) × Bits (Fintype.card J * b),
        g (state m F p.1 p.2 z.2 (endB z.1)) (table F p.1 z.2 (endB z.1))) =
    𝔼 s : J → BlockSeed b q, 𝔼 x : X, g x (fun ν => seedMoves F (s ν)) := by
  rw [expect_comm]
  calc
    _ = 𝔼 z : Word (Fintype.card J * b) × Bits (Fintype.card J * b),
          𝔼 π : J → Code q, 𝔼 x : X, g x (table F π z.2 (endB z.1)) := by
      refine expect_congr rfl fun z _ => ?_
      rw [← univ_product_univ, expect_product]
      refine expect_congr rfl fun π _ => ?_
      exact Fintype.expect_equiv
        (m.shift (parities J b z.2) (labels F π z.2 (endB z.1))) _ _ (fun _ => rfl)
    _ = _ := by
      rw [← expect_product', univ_product_univ]
      exact Fintype.expect_equiv (seedEquiv J b q) _ _ (fun _ => rfl)

/-- Averaging the frozen count gives the virtual experiment. -/
theorem expect_seen :
    (𝔼 p : (J → Code q) × X, seen m R F p.1 p.2) =
      𝔼 s : J → BlockSeed b q, 𝔼 x : X,
        ((frozen m R x (fun ν => seedMoves F (s ν))).card : ℝ) :=
  expect_state_table m F (fun x T => (frozen m R x T).card)

/-- For losses only the marginal law of the state is needed. -/
theorem expect_lost :
    (𝔼 p : (J → Code q) × X, lost m R F p.1 p.2) = 𝔼 x : X, (losses m R x : ℝ) :=
  (expect_state_table m F (fun x _ => (losses m R x : ℝ))).trans (Fintype.expect_const _)

/-- Query counts also have the uniform state average. -/
theorem expect_queried :
    (𝔼 p : (J → Code q) × X, queried m R F p.1 p.2) = 𝔼 x : X, ((R.query x).card : ℝ) :=
  (expect_state_table m F (fun x _ => ((R.query x).card : ℝ))).trans (Fintype.expect_const _)

end AllSeeds
end ACPD.Lift
