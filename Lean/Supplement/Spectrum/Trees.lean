import Supplement.Trees.Limit

/-!
# Approximating every target between zero and one

For each positive target we use trees with bounded second moments.
Only finitely many such sequences are needed at any fixed accuracy,
including near zero.
-/

noncomputable section
namespace ADCP.Mixed
open Hubs Filter Finset Real
open scoped Topology

/-- A nonzero target up to one can be attained as a limit with uniformly
bounded second moments. The tree order eventually exceeds the dimension. -/
theorem tree_limit {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1) :
    ∃ G : ℕ → Factor, (∀ n, (G n).G.IsTree) ∧
      (∀ n, n ≤ Fintype.card (G n).V) ∧
      (∃ B : ℝ, 0 < B ∧ ∀ n, (G n).second ≤ B) ∧
      Tendsto (fun n => normalizedDominationDensity (G n).G n) atTop (𝓝 r) := by
  let a := (2-r)/r
  let c := -log (r/2)
  have ha₀ : 1 ≤ a := by unfold a; rw [le_div_iff₀ hr]; linarith
  have ha := zero_lt_one.trans_le ha₀
  have hc : 0 < c := neg_pos.mpr (log_neg (by positivity) (by linarith))
  have hval : exp (-c) + (1-exp (-c)) * min 1 (1/a) = r := by
    have he : exp (-c) = r/2 := by rw [show -c = log (r/2) by simp [c], exp_log (by positivity)]
    rw [he,min_eq_right ((div_le_one ha).mpr ha₀)]
    unfold a
    have ht : 0 < 2-r := by linarith
    field_simp
    ring
  let m : ℕ → ℕ := fun n => ⌈2*a*n⌉₊
  let N : ℕ → ℕ := fun n => ⌈n * (m n:ℝ) / c⌉₊
  have hm : Tendsto (fun n => (m n:ℝ) / n) atTop (𝓝 (2*a)) :=
    ceil_multiple_limit (by positivity)
  have ht : Tendsto (fun n => (m n:ℝ)) atTop atTop :=
    grows_of_ratio nat_top (by positivity) hm
  have hN : Tendsto (fun n => (N n:ℝ) / (n * (m n:ℝ))) atTop (𝓝 (1/c)) :=
    ceil_div_limit (nat_top.atTop_mul_atTop₀ ht) hc
  obtain ⟨htr,_,hb,hl⟩ := varying_trees ha hc m N hm hN
  rw [hval] at hl
  refine ⟨fun n => Broom.tree (m n) (N n), htr, ?_, hb, hl⟩
  intro n
  have hn : (n:ℝ) ≤ m n := (le_mul_of_one_le_left (Nat.cast_nonneg n)
    (show 1 ≤ 2*a by linarith)).trans (Nat.le_ceil _)
  have hnm : n ≤ m n := by exact_mod_cast hn
  change n ≤ Fintype.card (Broom.base (m n-1) (N n-m n)).V
  rw [Broom.order]
  omega

private theorem grid_point {r ε : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1)
    {k : ℕ} (hk : 0 < k) (he : 1 < ε*k) :
    ∃ i ∈ Icc 1 k, dist ((i:ℝ)/k) r < ε := by
  have hp : (0:ℝ) < k := by exact_mod_cast hk
  let i := max 1 ⌈r*k⌉₊
  have hlo : r*(k:ℝ) ≤ i :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
  have hhi : (i:ℝ) ≤ r*k + 1 := by
    rw [show (i:ℝ) = max 1 (⌈r*k⌉₊:ℝ) by simp [i]]
    exact max_le (le_add_of_nonneg_left (by positivity))
      (Nat.ceil_lt_add_one (by positivity)).le
  refine ⟨i, mem_Icc.mpr ⟨le_max_left _ _, max_le hk
    (Nat.ceil_le.mpr (mul_le_of_le_one_left hp.le hr'))⟩,?_⟩
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ((le_div_iff₀ hp).mpr hlo)),
    sub_lt_iff_lt_add, div_lt_iff₀ hp]
  linarith only [he,hhi]

theorem uniform_tree_approximation {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ r : ℝ, 0 ≤ r → r ≤ 1 →
      ∃ A : Factor, A.G.IsTree ∧ n ≤ Fintype.card A.V ∧
        |normalizedDominationDensity A.G n - r| < ε := by
  obtain ⟨k,hk⟩ := exists_nat_gt (1/(ε/2))
  have hp : (0:ℝ)<k := (by positivity : 0 < 1/(ε/2)).trans hk
  have hn : 0 < k := by exact_mod_cast hp
  have ht : ∀ᶠ n in atTop, ∀ i ∈ Icc 1 k,
      ∃ A : Factor, A.G.IsTree ∧ n ≤ Fintype.card A.V ∧
        dist (normalizedDominationDensity A.G n) ((i:ℝ)/k) < ε/2 := by
    apply (eventually_all_finset _).mpr
    intro i hi
    obtain ⟨hi₀,hi₁⟩ := mem_Icc.mp hi
    have hip : 0 < i := hi₀
    obtain ⟨G,hG,hc,_,hl⟩ := tree_limit (show (0:ℝ) < i/k by positivity)
      ((div_le_one hp).mpr (Nat.cast_le.mpr hi₁))
    filter_upwards [Metric.tendsto_nhds.mp hl (ε/2) (by positivity)] with n h
    exact ⟨G n,hG n,hc n,h⟩
  filter_upwards [ht] with n h r hr hr'
  obtain ⟨i,hi,hclose⟩ := grid_point hr hr' hn
    (show 1 < ε/2*k by rw [mul_comm]; exact (div_lt_iff₀ (by positivity)).mp hk)
  obtain ⟨A,htree,hsize,hd⟩ := h i hi
  refine ⟨A,htree,hsize,?_⟩
  rw [← Real.dist_eq]
  exact lt_of_le_of_lt (dist_triangle _ ((i:ℝ)/k) _) (by linarith only [hd,hclose])

end ADCP.Mixed
