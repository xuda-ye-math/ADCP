import Mixed.Surplus.ResidualMoments
import Mixed.Surplus.ResidualCover

/-!
# One-factor deletion step for the residual product (Section 8.2, Lemma 23)

For any threshold `0 < ρ ≤ 1/2`, if the deleted fraction `p = |N_i(S)| / |V(G_i)|`
satisfies `p ≤ ρ`, keep the induced graph on its complement; otherwise pass to the
edgeless spanning subgraph on that complement. In either case `m₂' ≤ m₂ / (1 - ρ)` and
`d' ≥ d - (2 / ρ) √(p m₂)` while retaining survival factor `1 - p` towards `ϱ`.
Paper Lemma 23 specializes this to `ρ = 1/2`, giving `m₂' ≤ 2 m₂` and `d' ≥ d - 4 √(p m₂)`.
-/

noncomputable section
namespace ADCP.Mixed.Factor
open Finset
open scoped Classical BigOperators

private lemma second_edgeless (V : Type) [Fintype V] [Nonempty V] :
    (ofGraph (⊥ : SimpleGraph V)).second = 0 := by
  let B := ofGraph (⊥ : SimpleGraph V)
  have hz (x : B.V) : B.neighbors x = ∅ := by
    ext y
    simp [neighbors]
    exact fun h => h
  change B.second = 0
  simp [second, deg, hz]

/-- Choose one residual factor for every prefix, suffix and reserve demand. The same
choice controls its second moment and the loss of mean degree. -/
theorem residual (A : Factor) (S : Finset A.V) {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ ≤ 1/2)
    (hp : A.mass (A.openSet S) < 1) :
    ∃ B : Factor, B.second ≤ A.second / (1-ρ) ∧
      A.mean ≤ B.mean + (2/ρ) * Real.sqrt (A.mass (A.openSet S) * A.second) ∧
      ∀ (P Q Z : Factor) (T : Finset Z.V), (reserve Z T).cost (P.box (A.box Q)) ≤
        A.mass S + (1 - A.mass (A.openSet S)) * (reserve Z T).cost (P.box (B.box Q)) := by
  let U := A.openSet S
  let T := Uᶜ
  have hT : 0 < A.mass T := by rw [mass_compl]; exact sub_pos.mpr hp
  have hn : T.Nonempty := nonempty_iff_ne_empty.mpr fun he => by
    rw [he, mass_empty] at hT
    exact lt_irrefl _ hT
  let _ : Nonempty ↥T := nonempty_coe_sort.mpr hn
  have hpos : 0 < 1-ρ := by linarith only [hρ']
  rcases le_total (A.mass U) ρ with hsmall | hlarge
  · refine ⟨Residual.induced A T, ?_, ?_, ?_⟩
    · rw [le_div_iff₀ hpos, mul_comm]
      refine le_trans ?_ (Residual.second_induced A T)
      apply mul_le_mul_of_nonneg_right _ (second_nonneg _)
      rw [mass_compl]
      exact sub_le_sub_left hsmall _
    · refine (Residual.mean_induced A U).trans (add_le_add_right ?_ _)
      exact mul_le_mul_of_nonneg_right
        ((le_div_iff₀ hρ).mpr (by linarith only [hρ'])) (Real.sqrt_nonneg _)
    · exact Residual.cover A S (A.G.induce (T : Set A.V)) fun _ _ h => h
  · refine ⟨ofGraph (⊥ : SimpleGraph ↥T), ?_, ?_, ?_⟩
    · rw [second_edgeless]
      exact div_nonneg A.second_nonneg hpos.le
    · have hs : ρ * A.mean ≤ Real.sqrt (A.mass U * A.second) := by
        apply Real.le_sqrt_of_sq_le
        rw [mul_pow]
        exact mul_le_mul (by nlinarith only [hlarge, hρ, hρ']) A.mean_sq_le_second
          (sq_nonneg _) (A.mass_nonneg _)
      refine le_add_of_nonneg_of_le (mean_nonneg _) ?_
      rw [div_mul_eq_mul_div, le_div_iff₀ hρ]
      change A.mean * ρ ≤ 2 * Real.sqrt (A.mass U * A.second)
      linarith only [hs, Real.sqrt_nonneg (A.mass U * A.second)]
    · exact Residual.cover A S (⊥ : SimpleGraph ↥T) fun _ _ h => False.elim h

end ADCP.Mixed.Factor
