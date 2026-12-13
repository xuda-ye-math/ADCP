import Supplement.Trees.Broom
import Supplement.Hubs.Limit
import Supplement.Hubs.Rates

/-!
# Trees with growing hubs (Section 8.2, Proposition 10)

Joining the center of a star on `m ~ 2 a n` vertices by a single edge to an
endpoint of a disjoint path on `N - m` vertices (`N ~ n m / c`) gives a sequence
of trees `T_n` of uniformly bounded degree second moment with
`D(T_n^{□ n}) → e^{-c} + (1 - e^{-c}) min(1, 1/a)`.
-/

noncomputable section
namespace ADCP.Mixed
open Finset Factor Filter Real Hubs
open scoped Classical BigOperators Topology

namespace Broom

variable {m N : ℕ → ℕ} {a c : ℝ}

theorem mean_limit (h : ∀ᶠ n in atTop, 2 ≤ m n ∧ m n < N n)
    (hN : Tendsto (fun n => (N n:ℝ)) atTop atTop) :
    Tendsto (fun n => (tree (m n) (N n)).mean) atTop (𝓝 2) := by
  have ht := (tendsto_const_nhds (x := (2:ℝ))).sub
    ((tendsto_const_nhds (x := (2:ℝ))).div_atTop hN)
  rw [sub_zero] at ht
  refine ht.congr' ?_
  filter_upwards [h] with n hn
  exact (mean_tree (by omega) hn.2).symm

private theorem size_assumptions (ha : 0 < a) (hc : 0 < c)
    (hm : Tendsto (fun n => (m n:ℝ) / n) atTop (𝓝 (2*a)))
    (hN : Tendsto (fun n => (N n:ℝ) / (n * (m n:ℝ))) atTop (𝓝 (1/c))) :
    (∀ᶠ n in atTop, 2 ≤ m n ∧ m n < N n) ∧
    Tendsto (fun n => (N n:ℝ)) atTop atTop ∧
    Tendsto (fun n => n * ((m n:ℝ) / N n)) atTop (𝓝 c) := by
  have hm' : Tendsto (fun n => (m n:ℝ)) atTop atTop :=
    grows_of_ratio nat_top (by positivity) hm
  have hN' : Tendsto (fun n => (N n:ℝ)) atTop atTop :=
    grows_of_ratio (nat_top.atTop_mul_atTop₀ hm') (by positivity) hN
  have hc' : Tendsto (fun n => n * ((m n:ℝ) / N n)) atTop (𝓝 c) := by
    simpa only [inv_div, inv_one, div_one, mul_div_assoc, one_div, inv_inv] using
      hN.inv₀ (by positivity)
  refine ⟨?_, hN', hc'⟩
  filter_upwards [hm'.eventually (eventually_ge_atTop 2), hN'.eventually (eventually_gt_atTop 0),
    (vanishing_mass hc').eventually_lt_const zero_lt_one] with n hn hn' ht
  have hs := (div_lt_one hn').mp ht
  exact ⟨by exact_mod_cast hn, by exact_mod_cast hs⟩

private theorem bounded_second (ha : 0 < a) (hc : 0 < c)
    (h : ∀ᶠ n in atTop, 2 ≤ m n ∧ m n < N n)
    (hm : Tendsto (fun n => (m n:ℝ) / n) atTop (𝓝 (2*a)))
    (hs : Tendsto (fun n => n * ((m n:ℝ) / N n)) atTop (𝓝 c)) :
    ∃ B : ℝ, 0 < B ∧ ∀ n, (tree (m n) (N n)).second ≤ B := by
  apply uniform_second (show 0 < 5+2*a*c by positivity)
  filter_upwards [h, (hm.mul hs).eventually_le_const
    (show 2*a*c < 1+2*a*c by linarith), eventually_gt_atTop 0] with n hn hu hn'
  refine (second_tree (by omega) hn.2).trans ?_
  have he : (m n:ℝ) / n * (n * ((m n:ℝ)/N n)) = (m n:ℝ)^2 / N n := by
    rw [← mul_assoc, div_mul_cancel₀ _ (by positivity), ← mul_div_assoc, sq]
  rw [he] at hu
  linarith only [hu]

end Broom

open Broom

/-- The center of a star on `m` vertices joined by one edge to an endpoint of a
disjoint path of order `N - m`. The second moment bound is uniform over all indices. -/
theorem varying_trees {a c : ℝ} (ha : 0 < a) (hc : 0 < c) (m N : ℕ → ℕ)
    (hm : Tendsto (fun n => (m n:ℝ) / n) atTop (𝓝 (2*a)))
    (hN : Tendsto (fun n => (N n:ℝ) / (n * (m n:ℝ))) atTop (𝓝 (1/c))) :
    (∀ n, (tree (m n) (N n)).G.IsTree) ∧
    (∀ᶠ n in atTop, Fintype.card (tree (m n) (N n)).V = N n ∧
      (tree (m n) (N n)).deg (center (m n) (N n)) = m n) ∧
    (∃ B : ℝ, 0 < B ∧ ∀ n, (tree (m n) (N n)).second ≤ B) ∧
    Tendsto (fun n => normalizedDominationDensity (tree (m n) (N n)).G n)
      atTop (𝓝 (exp (-c) + (1-exp (-c)) * min 1 (1/a))) := by
  obtain ⟨h,hN',hs⟩ := size_assumptions ha hc hm hN
  obtain ⟨B,hB,he⟩ := bounded_second ha hc h hm hs
  refine ⟨fun n => Broom.isTree _ _, ?_, ⟨B,hB,he⟩, ?_⟩
  · filter_upwards [h] with n hn
    exact ⟨card_tree (by omega) hn.2, center_tree (by omega) hn.2⟩
  let A := fun n => tree (m n) (N n)
  let S := fun n => ({center (m n) (N n)} : Finset (A n).V)
  let T := fun n => (A n).openSet (S n)
  have ht : Tendsto (fun n => n * (A n).mass (T n)) atTop (𝓝 c) := by
    refine hs.congr' ?_
    filter_upwards [h] with n hn
    exact congrArg (fun z : ℝ => n*z) (mass_neighbors (by omega) hn.2).symm
  refine power_limit (A := A) (b := fun n => m n) ha hB (mean_limit h hN')
    (Eventually.of_forall he) hm T S ht ?_ ?_ ht ?_
  · filter_upwards [h] with n hn x
    exact (max_tree hn.1 hn.2 x).trans (le_add_of_nonneg_right zero_le_one)
  · filter_upwards [cut_top.eventually (eventually_ge_atTop 2)] with n hn x y hxy hy
    have hy' : y = center (m n) (N n) := by
      by_contra hne
      exact hy.not_ge ((small_tree y hne).trans hn)
    exact mem_openSet.mpr ⟨y, mem_singleton.mpr hy', hxy⟩
  · filter_upwards [h] with n hn
    dsimp only [A, S]
    rw [mass_center (by omega) hn.2, mass_neighbors (by omega) hn.2, mul_one_div]

/-- Rounding both sizes gives witnesses for every pair of positive parameters. -/
theorem exists_varying_trees {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    ∃ G : ℕ → Factor, (∀ n, (G n).G.IsTree) ∧
      (∃ B : ℝ, 0 < B ∧ ∀ n, (G n).second ≤ B) ∧
      Tendsto (fun n => normalizedDominationDensity (G n).G n)
        atTop (𝓝 (exp (-c) + (1-exp (-c)) * min 1 (1/a))) := by
  let m : ℕ → ℕ := fun n => ⌈2*a*n⌉₊
  let N : ℕ → ℕ := fun n => ⌈n * (m n:ℝ) / c⌉₊
  have hm : Tendsto (fun n => (m n:ℝ) / n) atTop (𝓝 (2*a)) :=
    ceil_multiple_limit (by positivity)
  have ht : Tendsto (fun n => (m n:ℝ)) atTop atTop :=
    grows_of_ratio nat_top (by positivity) hm
  obtain ⟨htree, _, hbound, hlim⟩ := varying_trees ha hc m N hm
    (ceil_div_limit (nat_top.atTop_mul_atTop₀ ht) hc)
  exact ⟨fun n => tree (m n) (N n), htree, hbound, hlim⟩

end ADCP.Mixed
