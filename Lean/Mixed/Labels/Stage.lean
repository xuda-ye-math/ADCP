import Mixed.Labels.Step
import Mixed.Labels.Start
import Mixed.Product.Reindex

/-!
# Prescribing one size for every group of admissible blocks

At a stage with n input blocks the second alphabet has size l·b. The
invariant reserves a fraction α of its nominal capacity. That part pays
the loss at the next step. In particular n and l are chosen before b.
-/

noncomputable section
namespace ADCP.Mixed
open Finset
open scoped Classical BigOperators

open General Factor

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {a α β h : ℝ} {l n : ℕ}

def Combine (F : Type) [Field F] [Fintype F] [DecidableEq F] : Prop :=
  ∀ {J : Type} [Fintype J] [DecidableEq J] {L J' : ℕ} [NeZero L] {t c : ℝ},
    Ready F J J' t c → RationalRate t → ∀ B : J → Factor,
    (∀ j, HasLabel (B j) F L (t * (Fintype.card Fˣ * (L:ℝ)))) →
    HasLabel (bundle B) F (J'*L) ((t-c)*(Fintype.card J * (Fintype.card Fˣ * (L:ℝ))))

def Stage (F : Type) [Field F] [Fintype F] [DecidableEq F] (a σ : ℝ) (n ℓ : ℕ) :=
  ∀ {b : ℕ}, 0 < b → ∀ H : List Factor, H.length = n → (∀ A ∈ H, A.admissible b) →
    HasLabel (chain H) F (ℓ*b) ((a*n + σ * (Fintype.card Fˣ * (ℓ:ℝ))) * b)

theorem firstStage {η : ℝ} (hQ : 8 / (Fintype.card F:ℝ) ≤ η) :
    Stage F (1-2*η) (η / Fintype.card Fˣ) 1 1 := by
  intro b hb L hlen ha
  let _ : NeZero b := ⟨hb.ne'⟩
  obtain ⟨A,rfl⟩ := List.length_eq_one_iff.mp hlen
  have hs := HasLabel.of_similar (chain_singleton A).symm (Label.start F (ha A (by simp)))
  rw [one_mul, Nat.cast_one, mul_one, mul_one,
    div_mul_cancel₀ η (by positivity : (Fintype.card Fˣ:ℝ) ≠ 0)]
  exact hs.mono (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))

private theorem stage_cost {j L T b : ℕ} {x t c : ℝ}
    (hx : x * ((T:ℝ) * l) = a*n + α * ((T:ℝ)*l))
    (hα : 0 < α) (ht : x - α*h ≤ t-c) (hL : (L:ℝ) ≤ (1-h)*j) :
    (a*(↑(j*n):ℝ) + α * ((T:ℝ) * (↑(L*l):ℝ))) * b ≤
      (t-c) * (j * ((T:ℝ) * (↑(l*b):ℝ))) := by
  push_cast
  calc
    _ ≤ (a*(j*n : ℝ) + α * (T * (((1-h)*j)*l))) * b := by gcongr
    _ = (x - α*h) * (j * ((T:ℝ) * (l*(b:ℝ)))) := by
      linear_combination - (j:ℝ) * b * hx
    _ ≤ _ := mul_le_mul_of_nonneg_right ht (by positivity)

theorem Stage.step (hs : Stage F a α n l) (hc : Combine F) (hr : Discounts F α β h)
    (ha : 0 ≤ a) (hα : 0 < α) (hw : a + α ≤ 1-β)
    (hl : 0 < l) (hlarge : (n:ℝ) < Fintype.card Fˣ * (l:ℝ)) :
    ∃ j L : ℕ, 0 < j ∧ 0 < L ∧ (L:ℝ) ≤ (1-h)*j ∧ Stage F a α (j*n) (L*l) := by
  let T := Fintype.card Fˣ
  let x := (a*n + α*((T:ℝ)*l)) / ((T:ℝ)*l)
  have hpos : 0 < (T:ℝ)*l := by unfold T; positivity
  have hx : x*((T:ℝ)*l) = a*n + α*((T:ℝ)*l) := div_mul_cancel₀ _ hpos.ne'
  have hx₀ : 0 < x := by unfold x T; positivity
  have hx₁ : x ≤ 1-β := by
    apply le_trans _ hw
    rw [div_le_iff₀ hpos, add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left hlarge.le ha) le_rfl
  obtain ⟨J,fJ,dJ,L,t,c,hJ,hL,ht,htx,hcst,hsize,hready⟩ := hr x hx₀ hx₁
  refine ⟨_,L,hJ,hL,hsize,?_⟩
  intro b hb S hlen had
  obtain ⟨B,hlen',hsub,hiso⟩ := batches J hlen
  let _ : NeZero (l*b) := ⟨(Nat.mul_pos hl hb).ne'⟩
  have hB (j : J) : HasLabel (chain (B j)) F (l*b) (t * (T * (↑(l*b):ℝ))) := by
    have hs' := hs hb (B j) (hlen' j) (fun A h => had A (hsub j A h))
    refine hs'.mono ?_
    rw [Nat.cast_mul, ← mul_assoc (T:ℝ), ← mul_assoc t, ← hx]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right htx hpos.le)
      (Nat.cast_nonneg _)
  have hd := hc hready ht (fun j => chain (B j)) hB
  rw [← Nat.mul_assoc] at hd
  exact (HasLabel.of_similar hiso.symm hd).mono (stage_cost hx hα hcst hsize)

end ADCP.Mixed
