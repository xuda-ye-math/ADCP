import Mixed.Results.Limit
import Power.Foundation.Paths

/-!
# Grids with arbitrary side lengths

The number of coordinates tends to infinity. No restriction relates
the side lengths of different coordinates or rows.
-/

noncomputable section
namespace ACPD.Mixed
open Finset
open scoped Classical BigOperators
open Filter Factor
open scoped Topology

def gridGraph {I : Type} (m : I → ℕ) : SimpleGraph (∀ i, Fin (m i)) where
  Adj x y := ∃ i, (SimpleGraph.pathGraph (m i)).Adj (x i) (y i) ∧
    ∀ j, j ≠ i → x j = y j
  symm.symm x y := by
    rintro ⟨i,h,h'⟩
    exact ⟨i,h.symm,fun j hj => (h' j hj).symm⟩
  loopless.irrefl x := by
    rintro ⟨i,h,_⟩
    exact h.ne rfl

theorem uniform_grid_density (ε : ℝ) (he : 0 < ε) :
    ∃ N : ℕ, ∀ (I : Type) [Fintype I] (m : I → ℕ), N ≤ Fintype.card I →
      (∀ i, 2 ≤ m i) →
      |(1 + ∑ i, 2*((m i:ℝ)-1)/m i) * dominationNumber (gridGraph m) /
        (∏ i, (m i:ℝ)) - 1| < ε := by
  obtain ⟨M,_,h⟩ := uniform_mixed_density 2 ε (by norm_num) he
  obtain ⟨N,hN⟩ := exists_nat_gt M
  refine ⟨N,?_⟩
  intro I fI m hn hm
  have hp (i) : 1 ≤ m i := Nat.one_le_of_lt (hm i)
  let _ : ∀ i, Nonempty (Fin (m i)) := fun i => Fin.pos_iff_nonempty.mp (hp i)
  let A := fun i => ofGraph (SimpleGraph.pathGraph (m i))
  have hc (i) : Fintype.card (A i).V = m i := Fintype.card_fin _
  have ha (i) : (A i).mean = 2*((m i:ℝ)-1)/m i := by
    rw [mean_eq_average]
    change averageDegree (SimpleGraph.pathGraph (m i)) = _
    rw [Power.path_average_degree,Nat.cast_sub (hp i),Nat.cast_one]
  have hd (i) (x : (A i).V) : (A i).deg x ≤ 2 := by
    change (ofGraph (SimpleGraph.pathGraph (m i))).deg x ≤ 2
    rw [deg_eq_degree]
    exact_mod_cast (Power.path_degree_le_two x)
  have hμ : M ≤ ∑ i, (A i).mean := by
    calc
      _ ≤ (Fintype.card I:ℝ) := hN.le.trans (Nat.cast_le.mpr hn)
      _ = ∑ _i : I, (1:ℝ) := by simp
      _ ≤ _ := by
        refine sum_le_sum fun i _ => ?_
        have hi : (2:ℝ) ≤ m i := by exact_mod_cast hm i
        rw [ha,le_div_iff₀ (by positivity)]
        linarith
  have hv := h I A hd hμ
  simp_rw [ha,hc] at hv
  exact hv

theorem varying_grid_density {I : ℕ → Type} [∀ n, Fintype (I n)]
    (m : ∀ n, I n → ℕ) (hm : ∀ n i, 2 ≤ m n i)
    (hn : Tendsto (fun n => Fintype.card (I n)) atTop atTop) :
    Tendsto (fun n => (1 + ∑ i, 2*((m n i:ℝ)-1)/m n i) *
      dominationNumber (gridGraph (m n)) / (∏ i, (m n i:ℝ))) atTop (𝓝 1) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  obtain ⟨N,h⟩ := uniform_grid_density ε he
  filter_upwards [hn.eventually (eventually_ge_atTop N)] with n hh
  rw [Real.dist_eq]
  exact h _ (m n) hh (hm n)

end ACPD.Mixed
