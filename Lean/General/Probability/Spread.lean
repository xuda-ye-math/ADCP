import General.Probability.Tests

/-! # Controlling intersections between lists of tested coordinates -/

noncomputable section
namespace ACPD.General
open Finset
open scoped Classical BigOperators

variable {I X G J U : Type}

def Spread [DecidableEq X] (T : Finset I) (key : I → Finset X) (d : ℕ) : Prop :=
  (∀ i ∈ T, (key i).card ≤ d) ∧ ∀ x, (T.filter fun i => x ∈ key i).card ≤ d

namespace Spread
variable [DecidableEq X]

theorem mono {T : Finset I} {key key' : I → Finset X} {d d' : ℕ} (h : Spread T key d)
    (hsub : ∀ i ∈ T, key' i ⊆ key i) (hd : d ≤ d') : Spread T key' d' := by
  refine ⟨fun i hi => (card_le_card (hsub i hi)).trans ((h.1 i hi).trans hd), fun x => ?_⟩
  refine (card_le_card ?_).trans ((h.2 x).trans hd)
  intro i hi
  obtain ⟨hit, hx⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨hit, hsub i hit hx⟩

theorem empty (T : Finset I) (d : ℕ) : Spread T (fun _ => (∅ : Finset X)) d := by
  simp [Spread]

theorem cover {T : Finset I} {key : I → Finset X} {d : ℕ} (L : Finset G)
    (f : G → I → X) (hd : L.card ≤ d)
    (h : ∀ i ∈ T, ∀ x ∈ key i, ∃ l ∈ L, x = f l i)
    (hinj : ∀ l ∈ L, Set.InjOn (f l) T) : Spread T key d := by
  constructor
  · intro i hi
    refine le_trans (b := (L.image fun l => f l i).card)
      (card_le_card fun x hx => ?_) (card_image_le.trans hd)
    obtain ⟨l, hl, he⟩ := h i hi x hx
    exact mem_image.mpr ⟨l, hl, he.symm⟩
  · intro x
    let S := fun l => T.filter fun i => f l i = x
    have hs : T.filter (fun i => x ∈ key i) ⊆ L.biUnion S := by
      intro i hi
      obtain ⟨hit, hx⟩ := mem_filter.mp hi
      obtain ⟨l, hl, he⟩ := h i hit x hx
      exact mem_biUnion.mpr ⟨l, hl, mem_filter.mpr ⟨hit, he.symm⟩⟩
    have hS : ∀ l ∈ L, (S l).card ≤ 1 := by
      intro l hl
      refine card_le_one.mpr fun i hi j hj => ?_
      obtain ⟨hit, he⟩ := mem_filter.mp hi
      obtain ⟨hjt, he'⟩ := mem_filter.mp hj
      exact hinj l hl hit hjt (he.trans he'.symm)
    calc
      _ ≤ (L.biUnion S).card := card_le_card hs
      _ ≤ ∑ l ∈ L, (S l).card := card_biUnion_le
      _ ≤ ∑ _l ∈ L, 1 := sum_le_sum hS
      _ ≤ d := by simpa using hd

theorem one {T : Finset I} {key : I → Finset X} {d : ℕ} (f : I → X)
    (hd : 1 ≤ d) (h : ∀ i ∈ T, ∀ x ∈ key i, x = f i)
    (hinj : Set.InjOn f T) : Spread T key d :=
  cover ({()} : Finset Unit) (fun _ => f) (by simpa using hd)
    (fun i hi x hx => ⟨(), mem_singleton_self _, h i hi x hx⟩) (fun _ _ => hinj)

theorem union {T : Finset I} {u v : I → Finset X} {a b d : ℕ}
    (hu : Spread T u a) (hv : Spread T v b) (hd : a+b ≤ d) :
    Spread T (fun i => u i ∪ v i) d := by
  constructor
  · intro i hi
    exact (card_union_le _ _).trans ((Nat.add_le_add (hu.1 i hi) (hv.1 i hi)).trans hd)
  · intro x
    refine le_trans (b := ((T.filter fun i => x ∈ u i) ∪
      (T.filter fun i => x ∈ v i)).card) (card_le_card ?_)
      ((card_union_le _ _).trans ((Nat.add_le_add (hu.2 x) (hv.2 x)).trans hd))
    intro i hi
    obtain ⟨hit, hmem⟩ := mem_filter.mp hi
    exact mem_union.mpr ((mem_union.mp hmem).imp (fun h => mem_filter.mpr ⟨hit, h⟩)
      fun h => mem_filter.mpr ⟨hit,h⟩)

theorem neighbors {T : Finset I} {key : I → Finset X} {d : ℕ}
    (h : Spread T key d) {i : I} (hi : i ∈ T) :
    (T.filter fun l => ¬ Disjoint (key i) (key l)).card ≤ d*d := by
  let S := fun x => T.filter fun l => x ∈ key l
  have hs : T.filter (fun l => ¬ Disjoint (key i) (key l)) ⊆ (key i).biUnion S := by
    intro l hl
    obtain ⟨hl, hn⟩ := mem_filter.mp hl
    obtain ⟨x, hx, hxl⟩ := not_disjoint_iff.mp hn
    exact mem_biUnion.mpr ⟨x, hx, mem_filter.mpr ⟨hl,hxl⟩⟩
  calc
    _ ≤ ((key i).biUnion S).card := card_le_card hs
    _ ≤ ∑ x ∈ key i, (S x).card := card_biUnion_le
    _ ≤ ∑ _x ∈ key i, d := sum_le_sum fun x _ => h.2 x
    _ ≤ d*d := by simpa using Nat.mul_le_mul_right d (h.1 i hi)

end Spread

namespace Tests

variable [DecidableEq J] [DecidableEq I]

def sparse (T : Finset X) (e : X → Tests I J U) (d : ℕ) :=
  Spread T (fun i => (e i).marks) d ∧
  Spread T (fun i => (e i).coins) d ∧
  Spread T (fun i => (e i).checks.image Prod.fst) d

theorem sparse_bound {T : Finset X} {e : X → Tests I J U} {d : ℕ}
    (h : sparse T e d) {i : X} (hi : i ∈ T) :
    (T.filter fun j => ¬ (e i).separate (e j)).card ≤ d*d + d*d + d*d := by
  have h₁ := h.1.neighbors hi
  have h₂ := h.2.1.neighbors hi
  have h₃ := h.2.2.neighbors hi
  have hh := Nat.add_le_add (Nat.add_le_add h₁ h₂) h₃
  refine le_trans ?_ hh
  refine le_trans ?_ ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) _))
  refine card_le_card ?_
  intro j hj
  obtain ⟨hj, hn⟩ := mem_filter.mp hj
  unfold separate at hn
  simp only [mem_filter, mem_union]
  tauto

end Tests
end ACPD.General
