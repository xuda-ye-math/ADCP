import General.Counting.RecordBase
import General.Primary.Rate

/-!
# Mark probabilities and the exceptional report label

A mark indexed by a fixed place has the given marginal. At two distinct
places the marks are independent. A direction chosen from the initial
offset alone still has a uniform label in the other coordinates.
-/

noncomputable section
namespace ACPD.General.Frame
open Finset Tests
open scoped Classical BigOperators

section Marks
variable {K 𝕂 A B C : Type} [Fintype K] [DecidableEq K] [Fintype 𝕂] [DecidableEq 𝕂]
    [Fintype A] [Nonempty A] [Fintype B] [Nonempty B] [Fintype C] [Nonempty C]
    {f : A → Prop} {b : B → Prop}
    (hf : (𝔼 s, ind (f s)) = markRate (Fintype.card K))

include hf

theorem expect_trial_marks (S : Finset (Place K 𝕂)) :
    (𝔼 s : Trial K 𝕂 A B C, ind (∀ i ∈ S, (flags f b s).mark i)) =
      markRate (Fintype.card K) ^ S.card := by
  let t : Tests (Place K 𝕂) (K × 𝕂) Unit := ⟨S, ∅, ∅⟩
  have h := t.expect_holds (b := fun _ : B => True) (c := fun _ (_ : Unit) (_ : C) => True)
    (q := 1) (r := 1) hf (by simp [ind]) (by intro; simp [ind]) (by simp [t])
  simpa only [holds, flags, t, notMem_empty, false_implies, implies_true, and_true,
    one_pow, mul_one] using h

theorem expect_trial_mark (i : Place K 𝕂) :
    (𝔼 s : Trial K 𝕂 A B C, ind ((flags f b s).mark i)) = markRate (Fintype.card K) := by
  simpa only [mem_singleton, forall_eq, card_singleton, pow_one] using
    expect_trial_marks (b := b) (C := C) hf {i}

theorem expect_trial_pair {i j : Place K 𝕂} (hij : i ≠ j) :
    (𝔼 s : Trial K 𝕂 A B C, ind ((flags f b s).mark i ∧ (flags f b s).mark j)) =
      markRate (Fintype.card K) ^ 2 := by
  simpa only [forall_mem_insert, mem_singleton, forall_eq, card_pair hij] using
    expect_trial_marks (b := b) (C := C) hf {i, j}

end Marks

variable {F K 𝕂 A B C : Type} {L : ℕ} [Field F] [AddCommGroup K] [Module F K]
    [Field 𝕂] [Algebra F 𝕂] [Fintype K] [DecidableEq K] [Fintype 𝕂] [DecidableEq 𝕂]
    [Fintype A] [Nonempty A] [Fintype B] [Nonempty B] [Fintype C] [Nonempty C]
    (g : Frame F K 𝕂) {f : A → Prop} {b : B → Prop}
    (hf : (𝔼 s, ind (f s)) = markRate (Fintype.card K))

include hf in
theorem expect_singleMark (Y : State K 𝕂 L) (a : Dir F K) :
    (𝔼 s : Trial K 𝕂 A B C, ind (g.singleMark (flags f b s) Y a)) =
      markRate (Fintype.card K) := expect_trial_mark hf _

omit [DecidableEq 𝕂] in
theorem expect_label_of_offset (L : ℕ) [NeZero L] (v : K → Dir F K) (w : 𝕂) :
    (𝔼 X : State K 𝕂 L, ind (g.label (v X.1) X.2.1 = w)) = 1 / Fintype.card 𝕂 := by
  have he (i : K) :
      (𝔼 Z : Plane K 𝕂 × (K → Fin L), ind (g.label (v i) Z.1 = w)) = 1 / Fintype.card 𝕂 := by
    have h := g.expect_label_mem L (v i) {w}
    rw [← univ_product_univ, expect_product] at h
    simpa only [mem_singleton, card_singleton, Nat.cast_one, Fintype.expect_const] using h
  rw [← univ_product_univ, expect_product]
  simp only [he, Fintype.expect_const]

end ACPD.General.Frame
