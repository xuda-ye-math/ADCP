import Supplement.Bridge.Positions
import Mixed.Examples.HammingBound

/-!
# Upper bound on the contribution of the clique positions

Uniform covering of homogeneous Hamming spaces applies once there are
enough clique positions. For shorter nonempty blocks one complete
factor suffices.
-/

noncomputable section
namespace ACPD.Mixed.Bridge
open Factor

private theorem clique_large {ε : ℝ} (he : 0 < ε) :
    ∃ J : ℕ, ∀ (m : ℕ) [NeZero m], 2 ≤ m → ∀ j : ℕ, J ≤ j →
      (copies (clique m) j).frac ≤ (1+ε)^2 / (m-1:ℝ) * (1/(j+1:ℝ)) := by
  obtain ⟨K,hK,hu⟩ := Hamming.uniform_complete ε he
  obtain ⟨J,hJ⟩ := exists_nat_gt (max K (1/ε))
  refine ⟨J, ?_⟩
  intro m _ hm j hj
  have hmax : max K (1/ε) < (j:ℝ) := hJ.trans_le (Nat.cast_le.mpr hj)
  have hKj := (le_max_left _ _).trans hmax.le
  have hje := (div_lt_iff₀ he).mp ((le_max_right _ _).trans_lt hmax)
  have hj' : (0:ℝ) < j := by linarith
  have hm' : (1:ℝ) < m := by exact_mod_cast hm
  let L := List.replicate j (clique m)
  have hc : ∀ A ∈ L, A = clique m := fun _ h => (List.mem_replicate.mp h).2
  have hreg : ∀ A ∈ L, A.G = ⊤ := fun A h => by rw [hc A h]
  have hdeg : ∀ A ∈ L, K*A.mean ≤ (chain L).mean := by
    intro A hA
    rw [hc A hA, mean_replicate]
    exact mul_le_mul_of_nonneg_right hKj (mean_nonneg _)
  have h := (abs_lt.mp (hu L hreg hdeg)).2
  rw [density, mean_replicate, mean_complete (A := clique m) rfl, clique_order] at h
  change (chain L).frac ≤ _
  calc
    _ ≤ (1+ε)/((j:ℝ)*(m-1:ℝ)) := by
      rw [le_div_iff₀ (by positivity)]
      linarith only [h, frac_nonneg (chain L)]
    _ ≤ _ := by
      field_simp
      apply div_le_div_of_nonneg_right _ (by linarith)
      linarith

private theorem one_clique (m : ℕ) [NeZero m] (j : ℕ) (hj : 0 < j) :
    (copies (clique m) j).frac ≤ 1 / (m:ℝ) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  rw [copies_succ]
  apply (frac_box_le_left _ _).trans
  rw [frac_complete (A := clique m) rfl, mean_complete (A := clique m) rfl,
    clique_order, add_sub_cancel]

theorem clique_cost {ε : ℝ} (he : 0 < ε) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (m : ℕ) [NeZero m], 2 ≤ m → ∀ n : ℕ,
      (words (letterGraph m) n).frac ≤
        (1+ε)^2/(m-1:ℝ) * (2/(n+1:ℝ)) + B/m * (3/4:ℝ)^n +
          (words (path m) n).frac / 2^n := by
  obtain ⟨J,hJ⟩ := clique_large he
  refine ⟨2^J,by positivity,?_⟩
  intro m _ hm n
  have hm' : (1:ℝ) < m := by exact_mod_cast hm
  let a := (1+ε)^2 / (m-1:ℝ)
  let b := 2^J/(m:ℝ)
  let f (i : ℕ) := a*(1/(i+1:ℝ)) + b*(1/2:ℝ)^i
  have ha : 0 ≤ a := by unfold a; positivity
  have hb : 0 ≤ b := by unfold b; positivity
  have hs (j : ℕ) (hj : 0 < j) : (copies (clique m) j).frac ≤ f j := by
    rcases le_total J j with h|h
    · exact (hJ m hm j h).trans (le_add_of_nonneg_right (by positivity))
    · apply (one_clique m j hj).trans
      apply le_add_of_nonneg_of_le (by positivity)
      dsimp only [b]
      rw [div_pow, one_pow]
      field_simp
      exact pow_le_pow_right₀ (by norm_num) h
  apply (positions m f (by unfold f; positivity) hs n).trans
  apply add_le_add_left
  dsimp only [f]
  rw [avg_linear n a b (fun i => 1/(i+1:ℝ)) (fun i => (1/2:ℝ)^i), avg_half]
  exact add_le_add_left (mul_le_mul_of_nonneg_left (avg_reciprocal n) ha) _

end ACPD.Mixed.Bridge
