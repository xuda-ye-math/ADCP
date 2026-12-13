import Supplement.Cubes.Basic

/-!
# A cover of a longer binary cube

The words (x,x+v,parity x), with v in a cover in dimension n, form
a cover in dimension 2n+1. This includes the case of dimension zero.
-/

noncomputable section
namespace ADCP.Mixed.Cube
open Finset Factor
open scoped BigOperators Fin.CommRing

variable {n : ℕ}

def parity (x : Word n) : Bit := ∑ i, x i

private lemma cancel_bit (x y : Bit) : x + (x + y) = y := by
  revert x y
  decide

private lemma other_bit (x y z : Bit) (hx : x ≠ y) (hz : z ≠ y) : x = z := by
  revert x y z
  decide

private lemma cancel (x y : Word n) : x + (x + y) = y := by
  funext i
  exact cancel_bit (x i) (y i)

private lemma parity_ne {x y : Word n} (h : (cube n).G.Adj x y) :
    parity x ≠ parity y := by
  obtain ⟨i,hi,h⟩ := h
  have hsum : ∑ j ∈ univ.erase i, x j = ∑ j ∈ univ.erase i, y j :=
    sum_congr rfl fun j hj => h j (mem_erase.mp hj).1
  rw [parity, parity, ← add_sum_erase _ x (mem_univ i), ← add_sum_erase _ y (mem_univ i), hsum]
  exact fun heq => hi.ne (add_right_cancel heq)

private lemma shift_adj {x y : Word n} (h : (cube n).G.Adj x y) (w : Word n) :
    (cube n).G.Adj (w+x) (w+y) := by
  obtain ⟨i,hi,h⟩ := h
  refine ⟨i, ?_, fun j hj => congrArg (w j + ·) (h j hj)⟩
  exact (SimpleGraph.top_adj _ _).mpr fun heq => hi.ne (add_left_cancel heq)

private def doubleSet (S : Finset (Word n)) : Finset ((Word n × Word n) × Bit) :=
  (univ ×ˢ S).image fun p : Word n × Word n => ((p.1,p.1+p.2),parity p.1)

private lemma size_bound (S : Finset (Word n)) : (doubleSet S).card ≤ 2^n * S.card := by
  unfold doubleSet
  apply card_image_le.trans
  rw [card_product, card_univ, Power.card_vec, Fintype.card_fin]

private lemma doubled_dom (S : Finset (Word n)) (hS : IsDominatingSet (cube n).G S) :
    IsDominatingSet (((cube n).box (cube n)).box edge).G
      (doubleSet S) := by
  refine isDominatingSet_iff.mpr ?_
  intro u
  change (Word n × Word n) × Bit at u
  obtain ⟨⟨x,y⟩,b⟩ := u
  have mem (a v : Word n) (hv : v ∈ S) :
      ((a,a+v),parity a) ∈ ((univ ×ˢ S).image fun p : Word n × Word n =>
        ((p.1,p.1+p.2),parity p.1)) :=
    mem_image.mpr ⟨(a,v), mem_product.mpr ⟨mem_univ _, hv⟩, rfl⟩
  obtain ⟨v,hv,h⟩ := isDominatingSet_iff.mp hS (x+y)
  change Word n at v
  rcases h with h | h
  · subst v
    refine ⟨_, mem x _ hv, ?_⟩
    rw [cancel]
    rcases eq_or_ne b (parity x) with hb | hb
    · exact Or.inl (by rw [hb])
    · exact Or.inr (SimpleGraph.boxProd_adj.mpr (.inr ⟨(SimpleGraph.top_adj _ _).mpr hb, rfl⟩))
  by_cases hb : b = parity x
  · have hadj := shift_adj h x
    rw [cancel] at hadj
    exact ⟨_,mem x _ hv, .inr (SimpleGraph.boxProd_adj.mpr (.inl
      ⟨SimpleGraph.boxProd_adj.mpr (.inr ⟨hadj,rfl⟩),hb⟩))⟩
  · have hadj := shift_adj h y
    rw [add_comm x y, cancel] at hadj
    have hp := other_bit b (parity x) (parity (y+v)) hb (parity_ne hadj).symm
    have heq : y+v+v = y := by rw [add_comm (y+v) v, add_comm y v, cancel]
    refine ⟨_,mem (y+v) v hv,.inr ?_⟩
    rw [heq]
    exact SimpleGraph.boxProd_adj.mpr (.inl
      ⟨SimpleGraph.boxProd_adj.mpr (.inl ⟨hadj,rfl⟩),hp⟩)

/-- One step of the binary doubling construction halves the fraction. -/
theorem doubled (n : ℕ) : 2 * g (2*n+1) ≤ g n := by
  let H := ((cube n).box (cube n)).box edge
  have he : (cube (2*n+1)).Similar H := by
    rw [two_mul]
    refine (cube_add _ _).trans ((cube_add _ _).box ?_)
    exact (chain_cube 1).symm.trans (chain_singleton edge)
  obtain ⟨S,hS,hs⟩ := dominationNumber_spec (cube n).G
  have bd : dominationNumber H.G ≤ 2^n * dominationNumber (cube n).G := by
    apply (dominationNumber_le (doubled_dom S hS)).trans
    rw [← hs]
    exact size_bound S
  have hc : Fintype.card H.V = 2^n * 2^n * 2 := by
    rw [← he.card, cube_card, two_mul, pow_succ, pow_add]
  rw [g, he.frac, frac, hc, g, frac, cube_card]
  simp only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow]
  have br : (dominationNumber H.G : ℝ) ≤ 2^n * dominationNumber (cube n).G := by
    exact_mod_cast bd
  field_simp
  linarith

end ADCP.Mixed.Cube
