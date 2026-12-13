import ACPD.Binary.Cone.Lines

/-! # Uniformity and incidence counts -/

namespace Cone
variable {K W : Type*}

/-! Uniformity of `(h, p, l, r)` and the `3/m` failure bound (`failure_bound`), in integer form. -/
section Uniform
open Finset
open scoped Classical

private theorem uniform_size {X G : Type*} [Fintype X] [Fintype G] [DecidableEq G]
    [AddGroup G] (f : X → G) (shift : ∀ a, ∃ e : X ≃ X, ∀ x, f (e x) = f x + a) (b : G) :
    (univ.filter fun x => f x = b).card * Fintype.card G = Fintype.card X := by
  have same (c : G) :
      (univ.filter fun x => f x = b).card = (univ.filter fun x => f x = c).card := by
    obtain ⟨e,he⟩ := shift (-b+c)
    apply card_bijective e e.bijective
    intro x
    simp only [mem_filter, mem_univ, true_and, he]
    have hh : b + (-b+c) = c := by rw [← add_assoc, add_neg_cancel, zero_add]
    exact ⟨fun h => by rw [h,hh], fun h => add_right_cancel (h.trans hh.symm)⟩
  calc
    _ = ∑ _ : G, (univ.filter fun x => f x = b).card := by simp [mul_comm]
    _ = ∑ c : G, ∑ _x ∈ univ.filter (fun x => f x = c), 1 :=
      sum_congr rfl fun c _ => (same c).trans (card_eq_sum_ones _)
    _ = Fintype.card X := by rw [sum_fiberwise]; simp

variable [Field K] [Fintype K] [DecidableEq K] [CharP K 2] [AddCommGroup W]

/-- An explicit three-row solution for the moment increments, plus a bit correction. -/
theorem shift_moments (hm : 4 ≤ Fintype.card K) (A B C D : K) :
    ∃ e : Point K W ≃ Point K W, ∀ x,
      h (e x) = h x + A ∧ p (e x) = p x + B ∧ l (e x) = l x + C ∧ r (e x) = r x + D := by
  have hlt : ({0,1} : Finset K).card < (univ : Finset K).card := by
    rw [card_pair zero_ne_one, card_univ]
    omega
  obtain ⟨t,_,ht⟩ := exists_mem_notMem_of_card_lt_card hlt
  have ht0 : t ≠ 0 := fun h => ht (by simp [h])
  have ht1 : t ≠ 1 := fun h => ht (by simp [h])
  have ht' : t^2-t ≠ 0 := by
    rw [sq, ← mul_sub_one]
    exact mul_ne_zero ht0 (sub_ne_zero.mpr ht1)
  let u := (D-C)/(t^2-t)
  let v := C - t*u
  let z := B - v - u
  have hu : t^2*u - t*u = D-C := by
    rw [← sub_mul]
    exact mul_div_cancel₀ _ ht'
  refine ⟨(((translation ⟨0,z,0⟩).trans (translation ⟨1,v,0⟩)).trans
    (translation ⟨t,u,0⟩)).trans (translation ⟨A-1-t,0,0⟩), ?_⟩
  intro x
  simp only [Equiv.trans_apply, translation, Equiv.coe_fn_mk, h_move, p_move, l_move, r_move]
  refine ⟨by ring, ?_, ?_, ?_⟩
  · unfold z
    ring
  · unfold v
    ring
  · calc
      _ = r x + C + (t^2*u - t*u) := by unfold v; ring
      _ = _ := by rw [hu]; ring

variable [Fintype W]

/-- Every prescribed (h,p,l,r) occurs exactly N/m⁴ times. -/
theorem moments_uniform (hm : 4 ≤ Fintype.card K) (b : K × K × K × K) :
    (univ.filter fun x : Point K W => (h x,p x,l x,r x) = b).card * (Fintype.card K)^4 =
      Fintype.card (Point K W) := by
  have hc : (Fintype.card K)^4 = Fintype.card (K × K × K × K) := by
    simp only [Fintype.card_prod]
    ring
  rw [hc]
  refine uniform_size (fun x : Point K W => (h x,p x,l x,r x)) ?_ b
  rintro ⟨A,B,C,D⟩
  obtain ⟨e,he⟩ := shift_moments (W := W) hm A B C D
  refine ⟨e, fun x => ?_⟩
  obtain ⟨ha,hb,hc,hd⟩ := he x
  rw [ha,hb,hc,hd]
  rfl

/-- The three possible failures are zero sets of three uniform coordinates.
    Overlap of these sets (e.g. j=0) is allowed. -/
theorem failure_bound (hm : 4 ≤ Fintype.card K) (c : Color K W) :
    (univ.filter fun x : Point K W => ¬GoodFor x c).card * Fintype.card K ≤
      3 * Fintype.card (Point K W) := by
  let a := fun x => l x + row x c * shifted x c
  let b := fun x => r x + row x c * l x
  let d := fun x => b x - row x c * a x
  let zeroes := fun f : Point K W → K => univ.filter fun x => f x = 0
  have sa : (zeroes a).card * Fintype.card K = Fintype.card (Point K W) := by
    refine uniform_size a (fun z => ?_) 0
    obtain ⟨e,he⟩ := shift_moments (W := W) hm 0 0 z 0
    refine ⟨e, fun x => ?_⟩
    obtain ⟨ha,hb,hc,_⟩ := he x
    simp only [a, row, shifted, ha, hb, hc, add_zero]
    ring
  have sb : (zeroes b).card * Fintype.card K = Fintype.card (Point K W) := by
    refine uniform_size b (fun z => ?_) 0
    obtain ⟨e,he⟩ := shift_moments (W := W) hm 0 0 0 z
    refine ⟨e, fun x => ?_⟩
    obtain ⟨ha,_,hc,hd⟩ := he x
    simp only [b, row, ha, hc, hd, add_zero]
    ring
  have sd : (zeroes d).card * Fintype.card K = Fintype.card (Point K W) := by
    refine uniform_size d (fun z => ?_) 0
    obtain ⟨e,he⟩ := shift_moments (W := W) hm 0 0 0 z
    refine ⟨e, fun x => ?_⟩
    obtain ⟨ha,hb,hc,hd⟩ := he x
    simp only [d, b, a, row, shifted, ha, hb, hc, hd, add_zero]
    ring
  have sub : (univ.filter fun x => ¬GoodFor x c) ⊆ zeroes a ∪ zeroes b ∪ zeroes d := by
    intro x hx
    simp only [zeroes, mem_union, mem_filter, mem_univ, true_and]
    by_cases h₁ : a x = 0
    · exact Or.inl (Or.inl h₁)
    by_cases h₂ : b x = 0
    · exact Or.inl (Or.inr h₂)
    right
    by_contra h₃
    exact (mem_filter.mp hx).2 ⟨h₁, div_ne_zero h₂ h₁,
      fun h => h₃ (sub_eq_zero.mpr ((div_eq_iff h₁).mp h))⟩
  have bound := (card_le_card sub).trans
    ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
  refine (Nat.mul_le_mul_right _ bound).trans ?_
  rw [add_mul, add_mul, sa, sb, sd]
  omega

end Uniform

/-! Action double count (`action_double_count`). Count every virtual action, including blocked ones. -/
section QueryCount
open Finset

theorem query_count {X E B I : Type*} [Fintype X] [Fintype E] [Fintype B] [Fintype I]
    [DecidableEq B] (index : E ≃ B × I) (moveBy : E → X ≃ X) (Q : X → Finset B) :
    (∑ x, ∑ e, if (index e).1 ∈ Q (moveBy e x) then 1 else 0 : ℕ) =
      Fintype.card I * ∑ y, (Q y).card := by
  calc
    _ = ∑ e, ∑ y, if (index e).1 ∈ Q y then 1 else 0 := by
      rw [sum_comm]
      exact sum_congr rfl fun e _ =>
        (moveBy e).sum_comp (fun y => if (index e).1 ∈ Q y then (1 : ℕ) else 0)
    _ = ∑ a : B × I, ∑ y, if a.1 ∈ Q y then 1 else 0 :=
      index.sum_comp (fun a => ∑ y, if a.1 ∈ Q y then (1 : ℕ) else 0)
    _ = _ := by
      rw [sum_comm, mul_sum]
      refine sum_congr rfl fun y _ => ?_
      rw [Fintype.sum_prod_type, sum_comm]
      simp

def blockIndex {H G : Type*} : Act K (H × G) ≃ (K × K × H) × G :=
  ⟨fun e => ((e.row,e.u,e.v.1),e.v.2),
   fun a => ⟨a.1.1,a.1.2.1,(a.1.2.2,a.2)⟩, fun _ => rfl, fun _ => rfl⟩

theorem action_double_count {H G : Type*} [Field K] [CharP K 2] [AddCommGroup H]
    [AddCommGroup G] [Fintype K] [Fintype H] [Fintype G] [DecidableEq K] [DecidableEq H]
    (Q : Point K (H × G) → Finset (K × K × H)) :
    (∑ x, ∑ e : Act K (H × G), if (e.row,e.u,e.v.1) ∈ Q (move x e) then 1 else 0 : ℕ) =
      Fintype.card G * ∑ y, (Q y).card :=
  query_count blockIndex translation Q

end QueryCount

/-! Deterministic factors in the regular-point count (`regular_count`), before sampling palette and table. -/
section LinesCount
open Finset
open scoped Classical

variable [Field K] [DecidableEq K] [Fintype K] [AddCommGroup W] [Fintype W]

theorem regular_count [CharP K 2] (hm : 4 ≤ Fintype.card K) :
    (univ.filter (Regular (K := K) (W := W))).card * (Fintype.card K)^2 =
      (Fintype.card K - 1)^2 * Fintype.card (Point K W) := by
  let f := fun x : Point K W => (l x, r x)
  let nz := (univ : Finset K).erase 0
  have hnz : nz.card = Fintype.card K - 1 := by simp [nz]
  have size (b : K × K) :
      (univ.filter fun x => f x = b).card * (Fintype.card K)^2 =
        Fintype.card (Point K W) := by
    rw [sq, ← Fintype.card_prod]
    refine uniform_size f ?_ b
    rintro ⟨a,d⟩
    obtain ⟨e,he⟩ := shift_moments (W := W) hm 0 0 a d
    exact ⟨e, fun x => Prod.ext (he x).2.2.1 (he x).2.2.2⟩
  have hreg : univ.filter (Regular (K := K) (W := W)) =
      univ.filter fun x => f x ∈ nz ×ˢ nz := by
    apply filter_congr
    intro x _
    simp [nz, f, Regular]
  rw [hreg, ← sum_card_fiberwise_eq_card_filter, sum_mul]
  rw [sum_const_nat (m := Fintype.card (Point K W)) (fun b _ => size b), card_product, hnz, sq]

abbrev Triple (K W : Type*) := Point K W × K × W
def lineOf (z : Triple K W) := line z.1 z.2.1 z.2.2

noncomputable def triples (A : Line K W → Prop) : Finset (Triple K W) :=
  univ.filter fun z => Valid z.1 z.2.1 ∧ A (lineOf z)

omit [AddCommGroup W] [Fintype W] in
private theorem valid_directions {y : Point K W} (hy : Regular y) :
    (univ.filter (Valid y)).card = Fintype.card K - 2 := by
  have h : univ.filter (Valid y) = univ \ ({0, slope y} : Finset K) := by
    ext i
    simp [Valid, hy, not_or]
  rw [h, card_sdiff, inter_univ, card_pair (slope_ne hy).symm, card_univ]

/-- Counting all triples by their endpoints, prior to identifying equal lines. -/
theorem triples_count :
    (triples (fun _ : Line K W => True)).card =
      (univ.filter (Regular (K := K) (W := W))).card *
        ((Fintype.card K - 2) * Fintype.card W) := by
  unfold triples
  rw [card_filter, Fintype.sum_prod_type, card_filter, sum_mul]
  refine sum_congr rfl fun y _ => ?_
  rw [Fintype.sum_prod_type]
  by_cases hy : Regular y
  · simp only [hy, ite_true, one_mul]
    rw [← valid_directions hy, card_filter, sum_mul]
    refine sum_congr rfl fun i _ => ?_
    by_cases hv : Valid y i <;> simp [hv]
  · simp [Valid, hy]

/-- A line predicate A may encode all of the actual demand tests. Each accepted
    line is counted exactly |W| times among the accepted triples. -/
theorem line_double_count (A : Line K W → Prop) :
    (triples A).card = ((triples A).image lineOf).card * Fintype.card W := by
  rw [card_eq_sum_card_image lineOf (triples A)]
  refine sum_const_nat ?_
  intro L hL
  obtain ⟨⟨y,i,w⟩,hy,rfl⟩ := mem_image.mp hL
  obtain ⟨hyi,hA⟩ := (mem_filter.mp hy).2
  change Valid y i at hyi
  change A (line y i w) at hA
  symm
  rw [← card_univ]
  refine card_bij (fun v _ => (vary y i v, i, w)) ?_ ?_ ?_
  · intro v _
    have hv : Valid (vary y i v) i := hyi
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hv, by simpa only [lineOf, line_vary] using hA⟩,
      line_vary y i w v⟩
  · intro v _ v' _ he
    have hv := congrArg (fun z : Triple K W => z.1.d i) he
    simpa [vary] using hv
  · rintro ⟨z,j,w'⟩ hz
    have he : line z j w' = line y i w := (mem_filter.mp hz).2
    have hj : j = i := congrArg Line.i he
    have hw : w' = w := congrArg Line.w he
    subst j w'
    obtain ⟨v,rfl,_⟩ := line_param.mp he
    exact ⟨v,mem_univ _,rfl⟩

end LinesCount

end Cone
