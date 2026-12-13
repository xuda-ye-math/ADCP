import General.Actions.Parameters
import General.Powers.Lift

/-!
# A uniform reduction when the palette is too large

Fix a positive price α for one potential neighbor color. Whenever a fraction
β of the palette is unused, the step saves at least a fraction h of its
capacity at a cost of at most αh times the old capacity in mean weight.
We add one unused label to keep every subsequent step admissible.
-/

noncomputable section
namespace ACPD.General.Labels
open Filter
open scoped Classical Topology

variable {V F : Type} [Field F] [Fintype F] [DecidableEq F] [Fintype V]
  {G : SimpleGraph V} {C α β : ℝ}

/-- The unused label fits in the old capacity even for arbitrarily small deficits. -/
private lemma pad_le {L r J m : ℕ} (hq : 0 < L) (hJ : 0 < J) (hm : 3 ≤ m)
    {τ : ℝ} (ht : τ < 1)
    (hr : (r : ℝ) ≤ 1 / (1 + (1 - τ) / ((m : ℝ) - 1)) * (J * (L : ℝ))) :
    ((r+1 : ℕ) : ℝ) ≤ J * (L : ℝ) := by
  have hm' : 1 < (m : ℝ) := by exact_mod_cast (show 1 < m by omega)
  have hp := div_pos (sub_pos.mpr ht) (sub_pos.mpr hm')
  have hs : 1 / (1 + (1 - τ) / ((m : ℝ) - 1)) < 1 :=
    (div_lt_one (by positivity)).mpr (by linarith)
  have hlt : (r : ℝ) < J * (L : ℝ) :=
    hr.trans_lt (mul_lt_of_lt_one_left (by positivity) hs)
  exact_mod_cast (show r + 1 ≤ J * L by exact_mod_cast hlt)

def Reduction (F : Type) [Field F] [Fintype F] [DecidableEq F] (G : SimpleGraph V)
    (α β h : ℝ) : Prop :=
  ∀ {b L : ℕ}, 0 < L → ∀ D : Labels V F b L,
    0 < D.weight G → D.weight G < capacity F L →
    ∀ᶠ k : ℕ in atTop, ∃ r : ℕ, 0 < r ∧ ∃ E : Labels V F (b * Fintype.card F ^ k) r,
      E.weight G < capacity F r ∧
      capacity F r ≤ ((Fintype.card F ^ k : ℕ) : ℝ) * capacity F L ∧
      (D.weight G / capacity F L ≤ 1 - β →
        capacity F r ≤ (1 - h) * (((Fintype.card F ^ k : ℕ) : ℝ) * capacity F L)) ∧
      ((Fintype.card F ^ k : ℕ) : ℝ) * (D.weight G - α*h * capacity F L) ≤ E.weight G

theorem reduction_of_step [Nonempty V] (hs : Step F G C)
    (hα : 0 < α) (hβ : 0 < β) (hβ' : β ≤ 1) :
    ∃ h : ℝ, 0 < h ∧ h < 1 ∧ Reduction F G α β h := by
  obtain ⟨m, hm, hp, h, hh, hh', hc, hρ⟩ := parameters F C hα hβ hβ'
  refine ⟨h, hh, hh', fun {b L} hq D hu ht => ?_⟩
  filter_upwards [hs m hm hp hq D hu ht,
    (powers_large F).eventually (eventually_ge_atTop (1 / (h * L)))] with k hk hlarge
  obtain ⟨r, _, E, hr, hw⟩ := hk
  let J := Fintype.card F ^ k
  have hJ : 0 < J := by unfold J; positivity
  have hcap := capacity_pos F hq
  have ht' := (div_lt_one hcap).mpr ht
  refine ⟨r+1, Nat.succ_pos _, E.pad, E.weight_pad_lt G, ?_, ?_, ?_⟩
  · unfold capacity
    rw [mul_left_comm (J : ℝ)]
    exact mul_le_mul_of_nonneg_left (pad_le hq hJ hm ht' hr) (by positivity)
  · intro ht''
    have h1 := (div_le_iff₀ (by positivity : 0 < h * (L : ℝ))).mp
      (show 1 / (h * (L : ℝ)) ≤ (J : ℝ) from hlarge)
    have h2 := hr.trans (mul_le_mul_of_nonneg_right (hρ _ ht'')
      (by positivity : 0 ≤ (J : ℝ) * L))
    have h3 : ((r+1 : ℕ) : ℝ) ≤ (1-h) * ((J : ℝ) * L) := by
      rw [Nat.cast_succ]
      linarith only [h1, h2]
    unfold capacity
    rw [mul_left_comm (J : ℝ), mul_left_comm (1-h)]
    exact mul_le_mul_of_nonneg_left h3 (by positivity)
  · rw [weight_pad]
    exact le_trans (mul_le_mul_of_nonneg_left
      (sub_le_sub_left (mul_le_mul_of_nonneg_right hc hcap.le) _) (Nat.cast_nonneg J)) hw

end ACPD.General.Labels
