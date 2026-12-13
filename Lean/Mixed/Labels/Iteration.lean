import Mixed.Labels.Lift
import Mixed.Labels.Stage

/-! # Stopping the reductions before choosing the size of the input graphs -/

noncomputable section
namespace ADCP.Mixed
open Finset
open scoped Classical BigOperators

open General Factor Filter
open scoped Topology

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {a α β h : ℝ} {n l : ℕ}

def Finished (F : Type) [Field F] [Fintype F] [DecidableEq F] (a α : ℝ) : Prop :=
  ∃ n l : ℕ, 0 < n ∧ 0 < l ∧ Fintype.card Fˣ * (l:ℝ) ≤ n ∧ Stage F a α n l

theorem Stage.iterate (hs : Stage F a α n l) (hc : Combine F) (hr : Discounts F α β h)
    (ha : 0 ≤ a) (hα : 0 < α) (hw : a + α ≤ 1-β) (hh : h < 1)
    (hn : 0 < n) (hl : 0 < l) (s : ℕ)
    (hsz : (1-h)^s * (Fintype.card Fˣ * (l:ℝ)) ≤ n) :
    Finished F a α := by
  induction s generalizing n l with
  | zero =>
    rw [pow_zero, one_mul] at hsz
    exact ⟨n,l,hn,hl,hsz,hs⟩
  | succ s ih =>
    rcases le_or_gt (Fintype.card Fˣ * (l:ℝ)) n with hf | hf
    · exact ⟨n,l,hn,hl,hf,hs⟩
    obtain ⟨j,L,hj,hL,hrat,hnext⟩ := hs.step hc hr ha hα hw hl hf
    refine ih hnext (Nat.mul_pos hj hn) (Nat.mul_pos hL hl) ?_
    rw [Nat.cast_mul, Nat.cast_mul]
    have hpos := pow_nonneg (sub_nonneg.mpr hh.le) s
    calc
      _ ≤ (1-h)^s * (Fintype.card Fˣ * (((1-h)*j) * l)) := by gcongr
      _ = (j:ℝ) * ((1-h)^(s+1) * (Fintype.card Fˣ * (l:ℝ))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hsz (Nat.cast_nonneg _)

theorem finish [CharP F 2] (hc : Combine F) {η : ℝ} (hη : 0 < η) (hsmall : η < 1/4)
    (hQ : 8 / (Fintype.card F:ℝ) ≤ η) :
    Finished F (1-2*η) (η / Fintype.card Fˣ) := by
  let α := η / Fintype.card Fˣ
  have hα : 0 < α := by unfold α; positivity
  have hα' : α ≤ η :=
    div_le_self hη.le (by exact_mod_cast (Fintype.card_pos (α := Fˣ)))
  obtain ⟨h,hh,hh',hr⟩ := discounts F hα hη (by linarith)
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr hh'.le)
    (sub_lt_self (1:ℝ) hh)
  obtain ⟨s,hs⟩ := (ht.eventually (gt_mem_nhds
    (show 0 < 1 / (Fintype.card Fˣ:ℝ) by positivity))).exists
  apply Stage.iterate (firstStage hQ) hc hr (by linarith) hα (by linarith) hh'
    (by decide) (by decide) s
  rw [Nat.cast_one, mul_one]
  exact ((lt_div_iff₀ (by positivity)).mp hs).le

/-- The block count `N₁` is independent of `b` and every factor order (Section 4.6, Proposition 2). -/
def Prefix (η : ℝ) (N₁ : ℕ) :=
  ∀ {b : ℕ}, 0 < b → ∀ H : List Factor, H.length = N₁ → (∀ A ∈ H, A.admissible b) →
  ∃ (Q : Type) (_ : Fintype Q) (_ : Nonempty Q) (_ : DecidableEq Q) (ψ : (chain H).V → Q),
    (1-2*η) * (N₁ * (b:ℝ)) ≤ (chain H).weight ψ ∧
    (Fintype.card Q:ℝ) ≤ (1+η) * (N₁ * (b:ℝ))

theorem prefix_of_finished {η : ℝ} (hη : 0 < η)
    (hT : 1 / (Fintype.card Fˣ:ℝ) ≤ η)
    (hf : Finished F (1-2*η) (η / Fintype.card Fˣ)) :
    ∃ N : ℕ, 0 < N ∧ Prefix η N := by
  obtain ⟨N,l,hN,hl,hcap,hstage⟩ := hf
  refine ⟨N,hN,?_⟩
  intro b hb L hlen ha
  obtain ⟨D,hd⟩ := hstage hb L hlen ha
  let _ : NeZero (l*b) := ⟨(Nat.mul_pos hl hb).ne'⟩
  refine ⟨F × Fin (l*b),inferInstance,inferInstance,inferInstance,
    fun x => (D.phase x,D.label x),?_,?_⟩
  · refine le_trans ?_ (hd.trans D.weight_le_joint)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (Nat.cast_nonneg _)
  · have ht := (div_le_iff₀ (show 0 < (Fintype.card Fˣ:ℝ) by positivity)).mp hT
    have hbase : (Fintype.card F:ℝ)*l ≤ (1+η)*N := by
      rw [Fintype.card_eq_card_units_add_one F, Nat.cast_add, Nat.cast_one]
      linarith only [hcap, mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg (α := ℝ) l),
        mul_le_mul_of_nonneg_left hcap hη.le]
    rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_mul,
      ← mul_assoc, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hbase (Nat.cast_nonneg _)

theorem uniform_prefix {η : ℝ} (hη : 0 < η) (hsmall : η < 1/4) :
    ∃ N : ℕ, 0 < N ∧ Prefix η N := by
  obtain ⟨d,hd⟩ := exists_nat_gt (8/η)
  let F := GaloisField 2 (d+1)
  let _ : Fintype F := .ofFinite F
  have hlarge : d+1 ≤ Fintype.card F := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 _ (Nat.succ_ne_zero _)]
    exact Nat.lt_two_pow_self.le
  have ht : (d:ℝ) ≤ Fintype.card Fˣ := by
    exact_mod_cast (show d ≤ Fintype.card Fˣ by rw [Fintype.card_units]; omega)
  have hq : (d:ℝ) ≤ Fintype.card F := by exact_mod_cast (show d ≤ Fintype.card F by omega)
  have hd' := (div_lt_iff₀ hη).mp hd
  have hQ : 8 / (Fintype.card F:ℝ) ≤ η := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [hd',mul_le_mul_of_nonneg_right hq hη.le]
  have hT : 1 / (Fintype.card Fˣ:ℝ) ≤ η := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [hd',mul_le_mul_of_nonneg_right ht hη.le]
  have hc : Combine F := by
    intro J _ _ L J' _ t c hs hr B hB
    exact lift_ready hs hr B hB
  exact prefix_of_finished hη hT (finish hc hη hsmall hQ)

end ADCP.Mixed
