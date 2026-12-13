import Mixed.Surplus.Definitions
import Mixed.Reserve.RepairCore

/-!
# Counting covered targets by fibers

Splitting a cover partitions its centers exactly. A target with several
usable centers is assigned to just one of the two parts. Bounds for each
fiber can then be summed without multiplying the normalized surplus.
-/

noncomputable section
namespace ACPD.Mixed.Factor.SurplusCount
open Finset
open scoped Classical BigOperators

/-- Split centers according to a predicate and assign covered targets to
the first part whenever possible. -/
theorem split {A : Factor} {T S : Finset A.V} (h : A.Covers T S) (p : A.V → Prop)
    (r a b : ℝ)
    (left : ∀ U ⊆ T, ∀ W ⊆ S, (∀ y ∈ W, p y) → A.Covers U W →
      (U.card : ℝ) ≤ r * W.card + a * Fintype.card A.V)
    (right : ∀ U ⊆ T, ∀ W ⊆ S, (∀ y ∈ W, ¬p y) → A.Covers U W →
      (U.card : ℝ) ≤ r * W.card + b * Fintype.card A.V) :
    (T.card : ℝ) ≤ r * S.card + (a + b) * Fintype.card A.V := by
  let q := fun x => ∃ y ∈ S.filter p, x = y ∨ A.G.Adj x y
  have h₁ : A.Covers (T.filter q) (S.filter p) := fun _ hx => (mem_filter.mp hx).2
  have h₂ : A.Covers (T.filter fun x => ¬q x) (S.filter fun y => ¬p y) := by
    intro x hx
    obtain ⟨hx, hq⟩ := mem_filter.mp hx
    obtain ⟨y, hy, hxy⟩ := h x hx
    exact ⟨y, mem_filter.mpr ⟨hy, fun hp => hq ⟨y, mem_filter.mpr ⟨hy, hp⟩, hxy⟩⟩, hxy⟩
  have hS : ((S.filter p).card : ℝ) + (S.filter fun y => ¬p y).card = S.card := by
    exact_mod_cast card_filter_add_card_filter_not (s := S) p
  have hT : ((T.filter q).card : ℝ) + (T.filter fun x => ¬q x).card = T.card := by
    exact_mod_cast card_filter_add_card_filter_not (s := T) q
  refine hT.symm.trans_le ((add_le_add
    (left _ (filter_subset _ _) _ (filter_subset _ _) (fun _ hy => (mem_filter.mp hy).2) h₁)
    (right _ (filter_subset _ _) _ (filter_subset _ _) (fun _ hy => (mem_filter.mp hy).2) h₂)).trans_eq ?_)
  rw [← hS]
  ring

variable {X Y : Type} [Fintype X] [Fintype Y]

def leftFiber (S : Finset (X × Y)) (z : Y) : Finset X :=
  univ.filter fun x => (x,z) ∈ S

def rightFiber (S : Finset (X × Y)) (x : X) : Finset Y :=
  univ.filter fun z => (x,z) ∈ S

omit [Fintype Y] in
theorem mem_leftFiber {S : Finset (X × Y)} {x : X} {z : Y} :
    x ∈ leftFiber S z ↔ (x,z) ∈ S := by simp [leftFiber]

omit [Fintype X] in
theorem mem_rightFiber {S : Finset (X × Y)} {x : X} {z : Y} :
    z ∈ rightFiber S x ↔ (x,z) ∈ S := by simp [rightFiber]

private theorem sum_leftFiber (S : Finset (X × Y)) :
    (∑ z, ((leftFiber S z).card : ℝ)) = S.card := by
  have hs : (∑ u : X × Y, if u ∈ S then (1 : ℝ) else 0) = S.card := by
    rw [sum_boole, filter_mem_eq_inter, univ_inter]
  rw [← hs, Fintype.sum_prod_type, sum_comm]
  simp_rw [leftFiber, ← sum_boole]

private theorem sum_rightFiber (S : Finset (X × Y)) :
    (∑ x, ((rightFiber S x).card : ℝ)) = S.card := by
  have hs : (∑ u : X × Y, if u ∈ S then (1 : ℝ) else 0) = S.card := by
    rw [sum_boole, filter_mem_eq_inter, univ_inter]
  rw [← hs, Fintype.sum_prod_type]
  simp_rw [rightFiber, ← sum_boole]

variable {A B : Factor} {T S : Finset (A.V × B.V)} {r a : ℝ}

theorem sum_left (h : ∀ z, ((leftFiber T z).card : ℝ) ≤
    r * (leftFiber S z).card + a * Fintype.card A.V) :
    (T.card : ℝ) ≤ r * S.card + a * Fintype.card (A.box B).V := by
  have hs := sum_le_sum (s := univ) fun z _ => h z
  rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, card_univ,
    sum_leftFiber, sum_leftFiber] at hs
  rw [card_box, Nat.cast_mul]
  linarith only [hs]

theorem sum_right (h : ∀ x, ((rightFiber T x).card : ℝ) ≤
    r * (rightFiber S x).card + a * Fintype.card B.V) :
    (T.card : ℝ) ≤ r * S.card + a * Fintype.card (A.box B).V := by
  have hs := sum_le_sum (s := univ) fun x _ => h x
  rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, card_univ,
    sum_rightFiber, sum_rightFiber] at hs
  rw [card_box, Nat.cast_mul]
  linarith only [hs]

end ACPD.Mixed.Factor.SurplusCount
