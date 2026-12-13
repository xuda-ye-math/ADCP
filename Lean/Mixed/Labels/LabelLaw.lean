import Mixed.Labels.Label
import Mixed.Labels.Rate
import General.Actions.Recode

/-!
# Local actions and a common rational rate

Apply the recoding law to the available actions at each vertex.
When the available rates differ, give every sample the same number of copies
and keep exactly the desired fraction of the enlarged space for each token.
-/

noncomputable section
namespace ADCP.Mixed
open Finset General General.Labels
open scoped Classical BigOperators

variable {H : Factor} {F : Type} [Field F] {L : ℕ}

namespace Label

variable (ψ : Label H F L)

def Realizes (x : H.V) (c : Token F L) : Prop :=
  ∃ y, H.G.Adj x y ∧ ψ.phase y = ψ.phase x + (c.1 : F) ∧ ψ.label y - ψ.label x = c.2

def recode (π : Code F L) : Label H F L :=
  ⟨fun x => (π.1 : F) * ψ.phase x, fun x => π.2 (ψ.phase x) (ψ.label x)⟩

variable [Fintype F] [DecidableEq F]

def offers (s : H.V × Code F L) : Finset (Token F L) :=
  recodeSet (ψ.phase s.1) (ψ.label s.1) (ψ.seen s.1) s.2

lemma realizes_offer (s : H.V × Code F L) {c : Token F L} (hc : c ∈ ψ.offers s) :
    (ψ.recode s.2).Realizes s.1 c := by
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hc
  obtain ⟨y,hy,hp,hl⟩ := ψ.mem_seen.mp ha
  exact ⟨y,hy,by simp [recode,hp,mul_add],by simp [recode,hp,hl]⟩

lemma offers_law [NeZero L] (c : Token F L) :
    (𝔼 s, if c ∈ ψ.offers s then (1 : ℝ) else 0) = ψ.weight / capacity F L := by
  rw [← univ_product_univ, expect_product, weight, expect_div]
  exact expect_congr rfl fun x _ => recodeSet_law (ψ.phase x) (ψ.label x) (ψ.seen x) c

end Label

/-- Thin each event to an exact common rate. The extra coordinate clears
the denominator even when the original sample size is not a multiple of it. -/
theorem thin_events {J A E : Type} [Fintype A] [Nonempty A] [Fintype E] [DecidableEq E]
    {τ : ℝ} (ht : RationalRate τ) (P : J → A → Finset E)
    (hP : ∀ j e, τ ≤ 𝔼 x, if e ∈ P j x then (1 : ℝ) else 0) :
    ∃ b : ℕ, 0 < b ∧ ∃ Q : J → A × Fin b → Finset E,
      (∀ j x, Q j x ⊆ P j x.1) ∧
      (∀ j e, (𝔼 x, if e ∈ Q j x then (1 : ℝ) else 0) = τ) := by
  obtain ⟨a, b, hb, rfl⟩ := ht
  let _ : NeZero b := ⟨hb.ne'⟩
  let U := fun j e => univ.filter fun x : A × Fin b => e ∈ P j x.1
  have hcard : (a : ℝ) / b * Fintype.card (A × Fin b) = ↑(a * Fintype.card A) := by
    rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_mul,
      mul_comm (Fintype.card A : ℝ), ← mul_assoc, div_mul_cancel₀ _ (by positivity)]
  have hU (j : J) (e : E) : a * Fintype.card A ≤ (U j e).card := by
    have h : (a : ℝ) / b ≤ 𝔼 x : A × Fin b, if e ∈ P j x.1 then (1 : ℝ) else 0 := by
      rw [← univ_product_univ, expect_product]
      exact (hP j e).trans_eq (expect_congr rfl fun _ _ => (Fintype.expect_const _).symm)
    rw [Fintype.expect_eq_sum_div_card, sum_boole, le_div_iff₀ (by positivity), hcard] at h
    exact Nat.cast_le.mp h
  choose T hsub hsize using fun j e => exists_subset_card_eq (hU j e)
  refine ⟨b, hb, fun j x => univ.filter fun e => x ∈ T j e, ?_, ?_⟩
  · intro j x e he
    exact (mem_filter.mp (hsub j e (mem_filter.mp he).2)).2
  · intro j e
    rw [Fintype.expect_eq_sum_div_card, sum_boole, div_eq_iff (by positivity), hcard]
    simp [hsize]

/-- The input of row `j` separates into the vertex of that factor and a
seed fixed across the product graph. Each permitted action has a witness
edge for the corresponding labeling. -/
structure RowLaw {J : Type} (B : J → Factor) (F : Type) [Field F] (L : ℕ) (A : Type) where
  Seed : J → Type
  [fintype : ∀ j, Fintype (Seed j)]
  [nonempty : ∀ j, Nonempty (Seed j)]
  decode : ∀ j, A ≃ (B j).V × Seed j
  lab : ∀ j, Seed j → Label (B j) F L
  allowed : J → A → Finset (Token F L)
  realizes : ∀ j a c, c ∈ allowed j a →
    (lab j (decode j a).2).Realizes (decode j a).1 c

attribute [instance] RowLaw.fintype RowLaw.nonempty

private lemma expect_component {J : Type} [Fintype J] [DecidableEq J]
    (C : J → Type) [∀ j, Fintype (C j)] [∀ j, Nonempty (C j)] (j : J) (f : C j → ℝ) :
    (𝔼 x : ∀ i, C i, f (x j)) = 𝔼 y, f y := by
  calc
    _ = 𝔼 y : C j × (∀ i : {i // i ≠ j}, C i), f y.1 :=
      Fintype.expect_equiv (Equiv.piSplitAt j C) _ _ fun _ => rfl
    _ = _ := by
      rw [← univ_product_univ, expect_product]
      simp

/-- Place all block experiments on a common finite space. Each row selects
one component of its sample, using the others only in the thinning step. -/
theorem exists_row_law {J : Type} [Fintype J] [DecidableEq J]
    [Fintype F] [DecidableEq F] [NeZero L] {τ : ℝ}
    (ht : RationalRate τ) (B : J → Factor)
    (hB : ∀ j, HasLabel (B j) F L (τ * capacity F L)) :
    ∃ (A : Type) (_ : Fintype A) (_ : Nonempty A) (M : RowLaw B F L A),
      ∀ j e, (𝔼 x, if e ∈ M.allowed j x then (1 : ℝ) else 0) = τ := by
  choose D hD using hB
  let C := fun j => (B j).V × Code F L
  let P := fun (j : J) (x : ∀ i, C i) => (D j).offers (x j)
  have hP (j : J) (e : Token F L) : τ ≤ 𝔼 x, if e ∈ P j x then (1 : ℝ) else 0 := by
    unfold P
    rw [expect_component C j (fun s => if e ∈ (D j).offers s then (1 : ℝ) else 0),
      Label.offers_law, le_div_iff₀ (capacity_pos F (NeZero.pos L))]
    exact hD j
  obtain ⟨b, hb, Q, hsub, heq⟩ := thin_events ht P hP
  let _ : NeZero b := ⟨hb.ne'⟩
  let A := (∀ i, C i) × Fin b
  let S := fun (j : J) => Code F L × (∀ i : {i // i ≠ j}, C i.1) × Fin b
  let d : ∀ j, A ≃ (B j).V × S j := fun j =>
    (((Equiv.piSplitAt j C).prodCongr (Equiv.refl (Fin b))).trans
      (Equiv.prodAssoc _ _ _)).trans (Equiv.prodAssoc _ _ _)
  let M : RowLaw B F L A := {
    Seed := S
    decode := d
    lab := fun j s => (D j).recode s.1
    allowed := Q
    realizes := fun j a _ hc => (D j).realizes_offer (a.1 j) (hsub j a hc)
  }
  exact ⟨A, inferInstance, inferInstance, M, heq⟩

end ADCP.Mixed
