import Supplement.Tails.Jump

/-!
# Bounds on both tails from a real moment above two

For a fixed moment exponent we first choose a constant threshold for
the degree tail. The threshold for neighboring degrees can then grow
as any fixed positive multiple of the total mean.
-/

noncomputable section
namespace ACPD.Mixed.Factor
open Finset Filter
open scoped BigOperators Classical Topology

/-- Sum of the degree moments of order p of the individual factors. -/
def degreeMoment (L : List Factor) (p : ℝ) : ℝ :=
  (L.map fun A => 𝔼 x, A.deg x ^ p).sum

/-- The truncated first moment costs one fewer power of the threshold. -/
theorem degreeTail_mul_rpow (L : List Factor) {D p : ℝ} (hD : 0 ≤ D) (hp : 0 < p) :
    D ^ (1+p) * degreeTail L D ≤ degreeMoment L (2+p) := by
  rw [degreeTail,degreeMoment,← List.sum_map_mul_left]
  refine List.sum_le_sum fun A _ => ?_
  rw [letterTail,mul_expect]
  refine expect_le_expect fun x _ => ?_
  by_cases hx : D < A.deg x
  · rw [ite_eq_left hx,show 2+p = 1+p+1 by ring,Real.rpow_add_one (hD.trans_lt hx).ne']
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hD hx.le (by positivity))
      (A.deg_nonneg x)
  rw [ite_eq_right hx,mul_zero]
  exact Real.rpow_nonneg (A.deg_nonneg x) _

variable {p : ℝ}

/-- Choose the degree cutoff before the list, with no lower bound on its mean. -/
theorem moment_degree_cutoff (hp : 0 < p) (C : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ L : List Factor,
      degreeMoment L (2+p) ≤ C * (chain L).mean →
        degreeTail L D ≤ η * (chain L).mean := by
  let D := max 1 (C/η)
  have hD : 1 ≤ D := le_max_left _ _
  have hD' : 0 < D := zero_lt_one.trans_le hD
  have hc : C ≤ D ^ (1+p) * η :=
    ((div_le_iff₀ hη).mp (le_max_right 1 (C/η))).trans
      (mul_le_mul_of_nonneg_right
        (Real.self_le_rpow_of_one_le hD (le_add_of_nonneg_right hp.le)) hη.le)
  refine ⟨D,hD,?_⟩
  intro L h
  apply le_of_mul_le_mul_left _ (Real.rpow_pos_of_pos hD' (1+p))
  rw [← mul_assoc]
  exact (degreeTail_mul_rpow L hD'.le hp).trans
    (h.trans (mul_le_mul_of_nonneg_right hc (chain L).mean_nonneg))

/-- At threshold δ times the total mean, the probability of a large
neighbor is eventually below any prescribed η, uniformly in the list. -/
theorem moment_jump_cutoff (hp : 0 < p) (C : ℝ) {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) :
    ∃ M : ℝ, 0 < M ∧ ∀ L : List Factor, M ≤ (chain L).mean →
      degreeMoment L (2+p) ≤ C * (chain L).mean →
        jumpTail L (δ * (chain L).mean) ≤ η := by
  have ht : Tendsto (fun t : ℝ => η * δ * (δ*t) ^ p) atTop atTop :=
    Tendsto.const_mul_atTop (mul_pos hη hδ)
      ((tendsto_rpow_atTop hp).comp (Tendsto.const_mul_atTop hδ tendsto_id))
  obtain ⟨M,hM⟩ := eventually_atTop.mp (ht.eventually (eventually_ge_atTop C))
  refine ⟨max M 1,lt_of_lt_of_le zero_lt_one (le_max_right _ _),?_⟩
  intro L hL hm
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hL
  have hμ : 0 < (chain L).mean := zero_lt_one.trans_le h₂
  have hD := mul_pos hδ hμ
  refine (jumpTail_le_degreeTail L hD.le).trans ?_
  apply le_of_mul_le_mul_left _ (Real.rpow_pos_of_pos hD (1+p))
  refine (degreeTail_mul_rpow L hD.le hp).trans (hm.trans ?_)
  refine (mul_le_mul_of_nonneg_right (hM _ h₁) hμ.le).trans_eq ?_
  rw [add_comm (1:ℝ) p,Real.rpow_add_one hD.ne']
  ring

end ACPD.Mixed.Factor
