import Mixed.Bounds.Transform
import Mixed.Reserve.Repair

/-!
# Independent marking and repair

Mark each vertex with probability p. A vertex of degree d remains uncovered
with probability (1-p)^(d+1). For a product, we can pass the covered part of
the suffix to a partial cover and repair the rest with a prefix dominating set.
-/

noncomputable section
namespace ACPD.Mixed.Factor
open Finset
open scoped Classical BigOperators

namespace Mark

variable {V : Type} [Fintype V] {p : ℝ}

def coin (p : ℝ) (b : Bool) : ℝ := if b then p else 1-p

def mass (p : ℝ) (ω : V → Bool) := ∏ x, coin p (ω x)

lemma mass_nonneg (hp : 0 ≤ p) (hp' : p ≤ 1) (ω : V → Bool) : 0 ≤ mass p ω :=
  prod_nonneg fun _ _ => ite_nonneg hp (sub_nonneg.mpr hp')

/-- The weight of all markings with prescribed common value on T. -/
lemma fixed (p : ℝ) (T : Finset V) (b : Bool) :
    (∑ ω : V → Bool, mass p ω * (if ∀ y ∈ T, ω y = b then 1 else 0)) =
      coin p b ^ T.card := by
  let f := fun (x : V) (v : Bool) =>
    coin p v * (if x ∈ T then (if v = b then 1 else 0) else 1)
  have hf (x : V) : (∑ v, f x v) = if x ∈ T then coin p b else 1 := by
    by_cases hx : x ∈ T
    · simp [f, hx]
    · simp [f, hx, coin]
  calc
    _ = ∑ ω : V → Bool, ∏ x, f x (ω x) := by
      refine sum_congr rfl fun ω _ => ?_
      simp only [f, prod_mul_distrib, prod_ite_mem, univ_inter, prod_boole, mass]
      by_cases h : ∀ y ∈ T, ω y = b <;> simp [h]
    _ = _ := by
      rw [← Fintype.prod_sum f]
      simp_rw [hf, prod_ite_mem, univ_inter, prod_const]

lemma mass_sum (p : ℝ) : (∑ ω : V → Bool, mass p ω) = 1 := by
  simpa using fixed p (∅ : Finset V) true

def hits (T : V → Finset V) (b : Bool) (ω : V → Bool) :=
  univ.filter fun x => ∀ y ∈ T x, ω y = b

lemma mean_hits (p : ℝ) (T : V → Finset V) (b : Bool) :
    (∑ ω : V → Bool, mass p ω * ((hits T b ω).card / (Fintype.card V : ℝ))) =
      𝔼 x, coin p b ^ (T x).card := by
  rw [Fintype.expect_eq_sum_div_card]
  simp_rw [← mul_div_assoc, ← sum_div, hits, ← sum_boole, mul_sum]
  rw [sum_comm]
  exact congrArg (· / (Fintype.card V : ℝ)) (sum_congr rfl fun x _ => fixed p (T x) b)

def marked (ω : V → Bool) := hits (fun x => {x}) true ω

lemma mean_marked [Nonempty V] (p : ℝ) :
    (∑ ω : V → Bool, mass p ω * ((marked ω).card / (Fintype.card V : ℝ))) = p := by
  unfold marked
  rw [mean_hits]
  simp [coin]

variable (A : Factor)

def missed (ω : A.V → Bool) := hits (fun x => insert x (A.neighbors x)) false ω

lemma covers (ω : A.V → Bool) : A.Covers (missed A ω)ᶜ (marked ω) := by
  intro x hx
  simp only [missed, hits, mem_compl, mem_filter, mem_univ, true_and] at hx
  push Not at hx
  obtain ⟨y, hy, hω⟩ := hx
  refine ⟨y, by simp [marked, hits, hω], ?_⟩
  simpa [neighbors, eq_comm] using hy

lemma mean_missed (hp' : p ≤ 1) :
    (∑ ω : A.V → Bool, mass p ω * ((missed A ω).card / (Fintype.card A.V : ℝ))) ≤
      (1-p) * A.laplace p := by
  unfold missed laplace
  rw [mean_hits, mul_expect]
  refine expect_le_expect fun x _ => ?_
  have hx : x ∉ A.neighbors x := by simp [neighbors]
  rw [card_insert_of_notMem hx, pow_succ', deg, mul_comm (-p), Real.exp_nat_mul]
  have he : 1-p ≤ Real.exp (-p) := by linarith only [Real.add_one_le_exp (-p)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sub_nonneg.mpr hp') he _) (sub_nonneg.mpr hp')

/-- Average any pointwise estimate linear in the two set sizes. -/
lemma bound (hp : 0 ≤ p) (hp' : p ≤ 1) {a b d c : ℝ} (hd : 0 ≤ d)
    (h : ∀ ω : A.V → Bool, c ≤ a + b * ((marked ω).card / (Fintype.card A.V : ℝ)) +
      d * ((missed A ω).card / (Fintype.card A.V : ℝ))) :
    c ≤ a + b * p + d * ((1-p) * A.laplace p) := by
  have hsum := sum_le_sum (s := univ) fun ω _ =>
    mul_le_mul_of_nonneg_left (h ω) (mass_nonneg hp hp' ω)
  simp_rw [mul_add, mul_left_comm (mass p _) b, mul_left_comm (mass p _) d] at hsum
  rw [← sum_mul, mass_sum, one_mul, sum_add_distrib, sum_add_distrib, ← sum_mul, mass_sum,
    one_mul, ← mul_sum, ← mul_sum, mean_marked] at hsum
  exact hsum.trans (add_le_add_right (mul_le_mul_of_nonneg_left (mean_missed A hp') hd) _)

end Mark

open Mark

/-- Mark vertices independently, then add each vertex left uncovered. -/
theorem frac_mark (A : Factor) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) :
    A.frac ≤ p + (1-p) * A.laplace p := by
  have h (ω : A.V → Bool) : A.frac ≤ (marked ω).card / (Fintype.card A.V : ℝ) +
      (missed A ω).card / (Fintype.card A.V : ℝ) := by
    have hc := A.coverFraction_union (missed A ω) (missed A ω)ᶜ
    rw [union_compl, coverFraction_univ, add_comm] at hc
    exact hc.trans (add_le_add (coverFraction_le (covers A ω)) (A.coverFraction_le_size _))
  simpa only [zero_add, one_mul] using
    (bound A hp hp' (a := 0) (b := 1) (d := 1) (c := A.frac) zero_le_one
      (fun ω => by simpa only [zero_add, one_mul] using h ω))

/-- Copy a minimum dominating prefix into each requested suffix. -/
theorem coverFraction_box_prefix (A B : Factor) (T : Finset B.V) :
    (A.box B).coverFraction (univ ×ˢ T) ≤ A.frac * ((T.card : ℝ) / Fintype.card B.V) := by
  obtain ⟨S, hS, hs⟩ := dominationNumber_spec A.G
  have h : (A.box B).Covers (univ ×ˢ T) (S ×ˢ T) := by
    rintro ⟨x,z⟩ hz
    obtain ⟨y, hy, hxy⟩ := isDominatingSet_iff.mp hS x
    refine ⟨(y,z), mem_product.mpr ⟨hy, (mem_product.mp hz).2⟩, ?_⟩
    exact hxy.imp (congrArg (fun u => (u,z))) SimpleGraph.boxProd_adj_left.mpr
  refine (coverFraction_le h).trans_eq ?_
  change ((S ×ˢ T).card : ℝ) / Fintype.card (A.box B).V = _
  rw [card_product, hs, card_box, Nat.cast_mul, Nat.cast_mul, frac, div_mul_div_comm]

/-- An arbitrary partial suffix cover can be supplemented on its complement
by taking one minimum prefix cover for each remaining suffix. -/
theorem frac_le_reserve (A B : Factor) (U : Finset B.V) :
    (A.box B).frac ≤ (reserve B Uᶜ).cost A + A.frac * ((U.card : ℝ) / Fintype.card B.V) := by
  let T : Finset (A.box B).V := univ ×ˢ Uᶜ
  let S : Finset (A.box B).V := univ ×ˢ U
  have he : T ∪ S = univ := by
    ext v
    rw [mem_union, iff_true_intro (mem_univ _), iff_true]
    obtain ⟨x,z⟩ := v
    by_cases hz : z ∈ U
    · exact Or.inr (mem_product.mpr ⟨mem_univ _, hz⟩)
    · exact Or.inl (mem_product.mpr ⟨mem_univ _, mem_compl.mpr hz⟩)
  have hc := (A.box B).coverFraction_union T S
  rw [he, coverFraction_univ] at hc
  exact hc.trans (add_le_add_right (coverFraction_box_prefix A B U) _)

/-- An affine estimate for a partial suffix demand, including a fixed
initial cost for centers selected before the suffix is marked. -/
theorem frac_mark_affine (A B : Factor) {p a b : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hb : 0 ≤ b)
    (h : ∀ T : Finset B.V, (reserve B T).cost A ≤ a + b * (reserve B T).price) :
    (A.box B).frac ≤ a + b*p + A.frac * ((1-p) * B.laplace p) := by
  refine bound B hp hp' A.frac_nonneg fun ω => ?_
  refine (frac_le_reserve A B (missed B ω)).trans (add_le_add_left ?_ _)
  exact (h _).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (coverFraction_le (covers B ω)) hb))

/-- Mark the suffix, then use the reserve estimate on the vertices covered
by those marks. Only the missed vertices require a full prefix cover. -/
theorem frac_mark_box_prefix (A B : Factor) {p a b : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ T : Finset B.V, (reserve B T).cost A ≤
      a * (reserve B T).mass + b * (reserve B T).price) :
    (A.box B).frac ≤ a + b*p + A.frac * ((1-p) * B.laplace p) := by
  refine frac_mark_affine A B hp hp' hb fun T => ?_
  refine (h T).trans (add_le_add (mul_le_of_le_one_right ha ?_) le_rfl)
  exact (div_le_one (by positivity : 0 < (Fintype.card B.V : ℝ))).mpr
    (Nat.cast_le.mpr (card_le_univ _))

theorem frac_mark_affine_box (A B : Factor) {p a b : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hb : 0 ≤ b)
    (h : ∀ T : Finset B.V, (reserve B T).cost A ≤ a + b * (reserve B T).price) :
    (A.box B).frac ≤ a + b*p + p * ((1-p) * B.laplace p) +
      ((1-p) * A.laplace p) * ((1-p) * B.laplace p) := by
  have hn : 0 ≤ (1-p) * B.laplace p :=
    mul_nonneg (sub_nonneg.mpr hp') (expect_nonneg fun _ _ => (Real.exp_pos _).le)
  rw [add_assoc (a + b*p), ← add_mul]
  exact (frac_mark_affine A B hp hp' hb h).trans
    (add_le_add_right (mul_le_mul_of_nonneg_right (A.frac_mark hp hp') hn) _)

/-- Applying independent marking in the prefix as well gives a bound
expressed entirely through the two degree transforms. -/
theorem frac_mark_box (A B : Factor) {p a b : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ T : Finset B.V, (reserve B T).cost A ≤
      a * (reserve B T).mass + b * (reserve B T).price) :
    (A.box B).frac ≤ a + b*p + p * ((1-p) * B.laplace p) +
      ((1-p) * A.laplace p) * ((1-p) * B.laplace p) := by
  refine frac_mark_affine_box A B hp hp' hb fun T => ?_
  refine (h T).trans (add_le_add (mul_le_of_le_one_right ha ?_) le_rfl)
  exact (div_le_one (by positivity : 0 < (Fintype.card B.V : ℝ))).mpr
    (Nat.cast_le.mpr (card_le_univ _))

end ACPD.Mixed.Factor
