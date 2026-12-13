import Supplement.Spectrum.Bridge
import Supplement.Spectrum.Trees

/-!
# Prescribed density sequences for varying connected base graphs (Section 8.5, Theorem 8)

For every `ε > 0` there is `n₀ ≥ 2` such that every `n ≥ n₀` and real `r ≥ 0`
admit a connected graph `G` of order at least `n` with `|D(G^{□ n}) - r| < ε`
(a tree whenever `0 ≤ r ≤ 1`), approximating any nonnegative sequence `r_n`
(Section 8.5, eq. (8.4) (`eq:values`)).
-/

noncomputable section
namespace ADCP.Mixed
open Filter
open scoped Topology

theorem uniform_connected_values {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ r : ℝ, 0 ≤ r →
      ∃ A : Factor, A.G.Connected ∧ max 2 n ≤ Fintype.card A.V ∧
        (r ≤ 1 → A.G.IsTree) ∧ |normalizedDominationDensity A.G n - r| < ε := by
  filter_upwards [uniform_tree_approximation he, Bridge.uniform_bridge_approximation he,
    eventually_ge_atTop 2] with n hlo hhi hn r hr
  rw [max_eq_right hn]
  rcases le_or_gt r 1 with h | h
  · obtain ⟨A,ht,hc,hd⟩ := hlo r hr h
    exact ⟨A,ht.connected,hc,fun _ => ht,hd⟩
  obtain ⟨m,hm,hc,hd⟩ := hhi r h.le
  have : NeZero m := ⟨by omega⟩
  refine ⟨Bridge.letterGraph m,hc,?_,fun h' => (h.not_ge h').elim,hd⟩
  rw [Bridge.letter_order]
  omega

private def errors (n : ℕ) (r : ℝ) : Set ℝ :=
  {x | ∃ A : Factor, A.G.Connected ∧ max 2 n ≤ Fintype.card A.V ∧
    (r ≤ 1 → A.G.IsTree) ∧ |normalizedDominationDensity A.G n - r| = x}

private theorem exists_near (n : ℕ) (r : ℝ) :
    ∃ A : Factor, A.G.Connected ∧ max 2 n ≤ Fintype.card A.V ∧
      (r ≤ 1 → A.G.IsTree) ∧
      |normalizedDominationDensity A.G n - r| < sInf (errors n r) + 1/(n+1:ℝ) := by
  have h : (errors n r).Nonempty := by
    refine ⟨_,Broom.base 1 n,(Broom.base_isTree _ _).connected,?_,
      fun _ => Broom.base_isTree _ _,rfl⟩
    rw [Broom.order]
    omega
  obtain ⟨_,⟨A,hc,hs,ht,rfl⟩,hd⟩ :=
    exists_lt_of_csInf_lt h (lt_add_of_pos_right _ (by positivity : (0:ℝ) < 1/(n+1:ℝ)))
  exact ⟨A,hc,hs,ht,hd⟩

/-- The targets may oscillate or be unbounded. The error always tends
to zero in absolute value. The base graphs are nontrivial at every index. -/
theorem prescribed_connected_values (r : ℕ → ℝ) (hr : ∀ n, 0 ≤ r n) :
    ∃ A : ℕ → Factor,
      (∀ n, (A n).G.Connected ∧ max 2 n ≤ Fintype.card (A n).V ∧
        (r n ≤ 1 → (A n).G.IsTree)) ∧
      Tendsto (fun n => normalizedDominationDensity (A n).G n - r n) atTop (𝓝 0) := by
  choose A hc hs ht hd using fun n => exists_near n (r n)
  refine ⟨A,fun n => ⟨hc n,hs n,ht n⟩,?_⟩
  have hm : Tendsto (fun n : ℕ => 1/(n+1:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have hp : 0 < ε/2 := by positivity
  filter_upwards [hm.eventually_lt_const hp,uniform_connected_values hp] with n hn h
  obtain ⟨B,hc',hs',ht',hd'⟩ := h (r n) (hr n)
  have hb : BddBelow (errors n (r n)) := by
    refine ⟨0,?_⟩
    rintro _ ⟨_,_,_,_,rfl⟩
    exact abs_nonneg _
  have hu := csInf_le hb (show |normalizedDominationDensity B.G n - r n| ∈ errors n (r n)
    from ⟨B,hc',hs',ht',rfl⟩)
  rw [Real.dist_eq,sub_zero]
  linarith only [hd n, hn, hd',hu]

end ADCP.Mixed
