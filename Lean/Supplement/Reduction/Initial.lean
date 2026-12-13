import Mixed.Labels.Start

/-!
# Initial labels with the unordered pair estimate

The core library charges a collision in both orders. Here we count it
only at the insertion of the later vertex, as in the paper.
-/

noncomputable section
namespace ACPD.Mixed
open Finset General Tests
open scoped Classical BigOperators

section Image

variable {X E : Type} [Fintype X] [Fintype E] [DecidableEq X] [DecidableEq E]
  [AddCommGroup E]

omit [Fintype X] [Fintype E] [AddCommGroup E] in
private theorem step_image (S : Finset X) (x : X) (φ : X → E) :
    ((S.image φ).card:ℝ) + 1 ≤ (((insert x S).image φ).card:ℝ) +
      ∑ y ∈ S, ind (φ x = φ y) := by
  rw [image_insert]
  by_cases h : φ x ∈ S.image φ
  · rw [insert_eq_of_mem h]
    obtain ⟨y, hy, he⟩ := mem_image.mp h
    have hs := single_le_sum (f := fun z => ind (φ x = φ z)) (fun _ _ => ind_nonneg _) hy
    exact add_le_add le_rfl ((show (1:ℝ) = ind (φ x = φ y) by simp [ind,he]).le.trans hs)
  rw [card_insert_of_notMem h, Nat.cast_add, Nat.cast_one]
  exact le_add_of_nonneg_right (sum_nonneg fun _ _ => ind_nonneg _)

/-- The expected number of repetitions is at most the expected number
of unordered colliding pairs. -/
theorem image_repetitions (S : Finset X) :
    (S.card:ℝ) ≤ (𝔼 φ : X → E, ((S.image φ).card:ℝ)) +
      (S.card:ℝ) * (S.card-1:ℝ) / (2 * Fintype.card E) := by
  have hE : (0:ℝ) < Fintype.card E := by positivity
  induction S using Finset.induction_on with
  | empty => simp
  | @insert x S hx ih =>
    have hs := expect_le_expect (s := univ) fun (φ : X → E) _ => step_image S x φ
    rw [expect_add_distrib, Fintype.expect_const, expect_add_distrib, expect_sum_comm] at hs
    have hr : (∑ y ∈ S, 𝔼 φ : X → E, ind (φ x = φ y)) =
        (S.card:ℝ) * (1 / Fintype.card E) := by
      rw [← nsmul_eq_mul, ← sum_const]
      exact sum_congr rfl fun y hy => sameColor (by rintro rfl; exact hx hy)
    rw [hr] at hs
    rw [card_insert_of_notMem hx, Nat.cast_add, Nat.cast_one]
    have hd : (S.card:ℝ) * (S.card-1:ℝ) / (2 * Fintype.card E) + S.card * (1 / (Fintype.card E:ℝ)) ≤
        ((S.card:ℝ)+1)*((S.card:ℝ)+1-1) / (2 * Fintype.card E) := by field_simp; linarith
    linarith only [hs,hd,ih]

end Image

namespace Label

variable {H : Factor} {F : Type} [Field F] [Fintype F] [DecidableEq F] {b : ℕ}

private theorem image_seen (φ : H.V → F × Fin b) (x : H.V) :
    (((H.neighbors x).image φ).card:ℝ) ≤ (((fromPair H φ).seen x).card:ℝ) +
      ∑ y ∈ H.neighbors x, ind ((φ y).1 = (φ x).1) := by
  let act := fun c : Token F b => ((φ x).1 + (c.1:F), c.2)
  let B := (H.neighbors x).filter fun y => (φ y).1 = (φ x).1
  have hs : (H.neighbors x).image φ ⊆ ((fromPair H φ).seen x).image act ∪ B.image φ := by
    intro _ ha
    obtain ⟨y,hy,rfl⟩ := mem_image.mp ha
    by_cases he : (φ y).1 = (φ x).1
    · exact mem_union_right _ (mem_image_of_mem _ (mem_filter.mpr ⟨hy,he⟩))
    refine mem_union_left _ (mem_image.mpr ⟨(Units.mk0 ((φ y).1-(φ x).1)
      (sub_ne_zero.mpr he),(φ y).2), ?_, ?_⟩)
    · exact (mem_seen _).mpr ⟨y,(mem_filter.mp hy).2,by simp [fromPair],rfl⟩
    · simp [act]
  have hc := (card_le_card hs).trans ((card_union_le _ _).trans
    (Nat.add_le_add card_image_le card_image_le))
  have hb : (B.card:ℝ) = ∑ y ∈ H.neighbors x, ind ((φ y).1 = (φ x).1) := by
    unfold B
    rw [← sum_boole]
    refine sum_congr rfl fun y _ => ?_
    by_cases h : (φ y).1 = (φ x).1 <;> simp [ind,h]
  rw [← hb, ← Nat.cast_add]
  exact Nat.cast_le.mpr hc

variable (F) [NeZero b]

private theorem at_vertex (x : H.V) :
    H.deg x ≤ (𝔼 φ : H.V → F × Fin b, (((fromPair H φ).seen x).card:ℝ)) +
      (H.deg x / Fintype.card F + H.deg x ^ 2 / (2 * Fintype.card F * (b:ℝ))) := by
  have h := image_repetitions (E := F × Fin b) (H.neighbors x)
  have hs := expect_le_expect (s := univ) fun (φ : H.V → F × Fin b) _ => image_seen φ x
  rw [expect_add_distrib, expect_sum_comm] at hs
  have he : (∑ y ∈ H.neighbors x, 𝔼 φ : H.V → F × Fin b, ind ((φ y).1 = (φ x).1)) =
      H.deg x / Fintype.card F := by
    rw [Factor.deg, div_eq_mul_one_div, ← nsmul_eq_mul, ← sum_const]
    exact sum_congr rfl fun y hy => samePhase (mem_filter.mp hy).2.ne.symm
  rw [he] at hs
  rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, ← mul_assoc] at h
  refine le_trans h ?_
  rw [← add_assoc]
  refine add_le_add hs (div_le_div_of_nonneg_right ?_ (by positivity))
  rw [Factor.deg]
  nlinarith

/-- Initial labels with loss at most five divided by the field order. -/
theorem start_five (ha : H.admissible b) :
    HasLabel H F b ((1 - 5 / (Fintype.card F:ℝ)) * b) := by
  obtain ⟨φ,_,hp⟩ := exists_le_of_le_expect univ_nonempty
    (le_refl (𝔼 φ : H.V → F × Fin b, (fromPair H φ).weight))
  have hm : H.mean ≤ (𝔼 φ : H.V → F × Fin b, (fromPair H φ).weight) +
      (H.mean / Fintype.card F + H.second / (2 * Fintype.card F * (b:ℝ))) := by
    have h := expect_le_expect (s := univ) fun x _ => at_vertex (b := b) F (H := H) x
    rw [expect_add_distrib, expect_comm, expect_add_distrib] at h
    simp only [div_eq_mul_inv, ← expect_mul] at h
    simpa only [Factor.mean, Factor.second, weight, div_eq_mul_inv] using h
  obtain ⟨h₁,h₂,h₃⟩ := ha
  have hf : 0 < (Fintype.card F:ℝ) := by positivity
  have hb : 0 < (b:ℝ) := by exact_mod_cast NeZero.pos b
  have hd : H.mean / Fintype.card F + H.second / (2 * Fintype.card F * (b:ℝ)) ≤
      5 / (Fintype.card F:ℝ) * b := by
    calc
      _ ≤ 2*b / (Fintype.card F:ℝ) + 6*(b:ℝ)^2 / (2 * Fintype.card F * (b:ℝ)) := by gcongr
      _ = _ := by field_simp; ring
  refine ⟨fromPair H φ, ?_⟩
  linarith only [h₁,hd,hm,hp]

end Label
end ACPD.Mixed
