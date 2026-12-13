import General.Matching.WebCost
import ADCP.Foundation.Independence

/-!
# Tests on independent arrays

A test reads three independent lists of coordinates, for marks, reserve
bits, and block masks. Distinct tokens of the same block need not be
independent. We distinguish a token test from the coordinate it reads.
-/

noncomputable section
namespace ADCP.General
open Finset
open scoped Classical BigOperators

abbrev Sample (I J A B C : Type) := (I → A) × (I → B) × (J → C)

structure Tests (I J U : Type) where
  marks : Finset I
  coins : Finset I
  checks : Finset (J × U)

namespace Tests

variable {I J U A B C : Type}

def holds (t : Tests I J U) (a : A → Prop) (b : B → Prop) (c : J → U → C → Prop)
    (s : Sample I J A B C) :=
  (∀ i ∈ t.marks, a (s.1 i)) ∧
  (∀ i ∈ t.coins, b (s.2.1 i)) ∧
  ∀ j ∈ t.checks, c j.1 j.2 (s.2.2 j.1)

def separate [DecidableEq J] (t u : Tests I J U) :=
  Disjoint t.marks u.marks ∧ Disjoint t.coins u.coins ∧
    Disjoint (t.checks.image Prod.fst) (u.checks.image Prod.fst)

def ind (p : Prop) : ℝ := if p then 1 else 0

@[simp] theorem ind_and (p q : Prop) : ind (p ∧ q) = ind p * ind q := by
  by_cases h : p <;> simp [ind, h]

theorem ind_nonneg (p : Prop) : 0 ≤ ind p := by unfold ind; split <;> norm_num

theorem ind_le (p : Prop) : ind p ≤ 1 := by unfold ind; split <;> norm_num

theorem ind_iff {p q : Prop} (h : p ↔ q) : ind p = ind q := congrArg ind (propext h)

variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype A] [Nonempty A]
  [Fintype B] [Nonempty B] [Fintype C] [Nonempty C]
  {a : A → Prop} {b : B → Prop} {c : J → U → C → Prop}

omit [Nonempty A] [Nonempty B] [Nonempty C] in
theorem expect_samples (f : (I → A) → ℝ) (g : (I → B) → ℝ) (h : (J → C) → ℝ) :
    (𝔼 s : Sample I J A B C, f s.1 * (g s.2.1 * h s.2.2)) =
      (𝔼 s, f s) * ((𝔼 s, g s) * 𝔼 s, h s) := by
  rw [← univ_product_univ, expect_product, ← univ_product_univ]
  simp_rw [expect_product, ← mul_expect, ← expect_mul]

theorem expect_holds (t : Tests I J U) {p q r : ℝ}
    (ha : (𝔼 s, ind (a s)) = p) (hb : (𝔼 s, ind (b s)) = q)
    (hc : ∀ i z, (𝔼 s, ind (c i z s)) = r)
    (hinj : Set.InjOn Prod.fst (t.checks : Set (J × U))) :
    (𝔼 s, ind (t.holds a b c s)) =
      p ^ t.marks.card * (q ^ t.coins.card * r ^ t.checks.card) := by
  have single {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [Nonempty Y] (d : Y → Prop)
      (T : Finset X) {p : ℝ} (hd : (𝔼 s, ind (d s)) = p) :
      (𝔼 s : X → Y, ind (∀ i ∈ T, d (s i))) = p ^ T.card := by
    have he := Palette.expect_prod_blocks T id (fun _ v => ind (d v))
      (Set.injOn_id (s := (T : Set X)))
    simp_rw [hd, prod_const] at he
    refine Eq.trans (expect_congr rfl fun s _ => ?_) he
    simp [ind, prod_boole]
  have ht : (𝔼 s : J → C, ind (∀ j ∈ t.checks, c j.1 j.2 (s j.1))) = r ^ t.checks.card := by
    have he := Palette.expect_prod_blocks t.checks Prod.fst (fun j v => ind (c j.1 j.2 v)) hinj
    simp_rw [hc, prod_const] at he
    refine Eq.trans (expect_congr rfl fun s _ => ?_) he
    simp [ind, prod_boole]
  simp only [holds, ind_and]
  rw [expect_samples (fun s => ind (∀ i ∈ t.marks, a (s i)))
    (fun s => ind (∀ i ∈ t.coins, b (s i)))
    (fun s => ind (∀ j ∈ t.checks, c j.1 j.2 (s j.1))), single a _ ha, single b _ hb, ht]

theorem independent {t u : Tests I J U} (hs : t.separate u)
    (a : A → Prop) (b : B → Prop) (c : J → U → C → Prop) :
    (𝔼 s, ind (t.holds a b c s) * ind (u.holds a b c s)) =
      (𝔼 s, ind (t.holds a b c s)) * 𝔼 s, ind (u.holds a b c s) := by
  let f := fun (t : Tests I J U) (s : I → A) => ind (∀ i ∈ t.marks, a (s i))
  let g := fun (t : Tests I J U) (s : I → B) => ind (∀ i ∈ t.coins, b (s i))
  let h := fun (t : Tests I J U) (s : J → C) => ind (∀ j ∈ t.checks, c j.1 j.2 (s j.1))
  have hf (t : Tests I J U) : Palette.reads t.marks (f t) := by
    intro s v he
    apply ind_iff
    exact forall_congr' fun i => forall_congr' fun hi => by rw [he i hi]
  have hg (t : Tests I J U) : Palette.reads t.coins (g t) := by
    intro s v he
    apply ind_iff
    exact forall_congr' fun i => forall_congr' fun hi => by rw [he i hi]
  have hh (t : Tests I J U) : Palette.reads (t.checks.image Prod.fst) (h t) := by
    intro s v he
    apply ind_iff
    exact forall_congr' fun j => forall_congr' fun hj => by rw [he _ (mem_image_of_mem _ hj)]
  simp only [holds, ind_and]
  refine Eq.trans (b := 𝔼 s : Sample I J A B C,
    (f t s.1 * f u s.1) * ((g t s.2.1 * g u s.2.1) * (h t s.2.2 * h u s.2.2))) ?_ ?_
  · refine expect_congr rfl fun s _ => ?_
    dsimp [f, g, h]
    ring
  rw [expect_samples (fun s => f t s * f u s) (fun s => g t s * g u s)
    (fun s => h t s * h u s), Palette.expect_mul_of_disjoint (hf t) (hf u) hs.1,
    Palette.expect_mul_of_disjoint (hg t) (hg u) hs.2.1,
    Palette.expect_mul_of_disjoint (hh t) (hh u) hs.2.2]
  exact (show _ = ((𝔼 s, f t s) * ((𝔼 s, g t s) * 𝔼 s, h t s)) *
    ((𝔼 s, f u s) * ((𝔼 s, g u s) * 𝔼 s, h u s)) by ring).trans
    (congrArg₂ (· * ·) (expect_samples (f t) (g t) (h t)).symm
      (expect_samples (f u) (g u) (h u)).symm)

end Tests
end ADCP.General
