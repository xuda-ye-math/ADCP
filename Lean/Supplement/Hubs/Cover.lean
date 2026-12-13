import Supplement.Hubs.Budget
import Mixed.Surplus.Residual

/-!
# Cover at the first successful coordinate

Repeatedly restrict the alphabet to the complement of an open
neighborhood. The one-factor residual construction works for every
prefix, so its iterated cost is a geometric sum with the exact remaining
mass. The residual graph need not be regular or connected.
-/

noncomputable section
namespace ADCP.Mixed.Hubs
open Finset Factor Filter Real
open scoped Classical BigOperators Topology

private structure Restrict (A B : Factor) (p s : ℝ) : Prop where
  second : B.second ≤ 2 * A.second
  mean : A.mean ≤ B.mean + 4 * √(p * A.second)
  cover : ∀ P Q : Factor, (P.box (A.box Q)).frac ≤ s + (1-p) * (P.box (B.box Q)).frac

private theorem choose_residual (A : Factor) (S : Finset A.V) :
    ∃ B : Factor, A.mass (A.openSet S) < 1 →
      Restrict A B (A.mass (A.openSet S)) (A.mass S) := by
  by_cases h : A.mass (A.openSet S) < 1
  · obtain ⟨B, hb, hm, hc⟩ := A.residual S (ρ := 1/2) (by norm_num) le_rfl h
    refine ⟨B, fun _ => ⟨by norm_num at hb; linarith only [hb], by norm_num at hm; exact hm, ?_⟩⟩
    intro P Q
    simpa only [reserve_cost_univ, (box_unit _).frac] using hc P Q unit univ
  · exact ⟨A, fun h' => (h h').elim⟩

private theorem Restrict.iterate {A B : Factor} {p s b : ℝ}
    (h : Restrict A B p s) (hp : p < 1) (hb : 0 < b) (hs : b*s ≤ p)
    (n : ℕ) (P : Factor) :
    (P.box (chain (row A n))).frac ≤
      (1 - (1-p)^n)/b + (1-p)^n * (P.box (chain (row B n))).frac := by
  induction n generalizing P with
  | zero => simp [row]
  | succ n ih =>
    have hi := ih (P.box A)
    rw [(box_assoc _ _ _).frac, (box_assoc _ _ _).frac] at hi
    have ht := mul_le_mul_of_nonneg_left (h.cover P (chain (row B n)))
      (pow_nonneg (sub_nonneg.mpr hp.le) n)
    change (P.box (A.box (chain (row A n)))).frac ≤
      (1 - (1-p)^(n+1))/b + (1-p)^(n+1) * (P.box (B.box (chain (row B n)))).frac
    refine hi.trans ((add_le_add le_rfl ht).trans ?_)
    have hs' := mul_le_mul_of_nonneg_left ((le_div_iff₀' hb).mpr hs)
      (pow_nonneg (sub_nonneg.mpr hp.le) n)
    rw [pow_succ]
    simp only [div_eq_mul_inv] at hs' ⊢
    linarith only [hs']

private theorem Restrict.fraction {A B : Factor} {p s b : ℝ}
    (h : Restrict A B p s) (hp : p < 1) (hb : 0 < b) (hs : b*s ≤ p)
    (n : ℕ) :
    (chain (row A n)).frac ≤ (1 - (1-p)^n)/b + (1-p)^n * (chain (row B n)).frac := by
  simpa only [(unit_box _).frac] using h.iterate hp hb hs n unit

variable {A B : ℕ → Factor} {C : ℝ} {p s : ℕ → ℝ}

private theorem loss_small (he : ∀ᶠ n in atTop, (A n).second ≤ C)
    (hp : Tendsto p atTop (𝓝 0)) (hn : ∀ n, 0 ≤ p n) :
    Tendsto (fun n => 4 * √(p n * (A n).second)) atTop (𝓝 0) := by
  have h : Tendsto (fun n => p n * (A n).second) atTop (𝓝 0) := by
    refine tendsto_const_nhds.squeeze' (by simpa using hp.mul_const C)
      (Eventually.of_forall fun n => mul_nonneg (hn n) (A n).second_nonneg) ?_
    filter_upwards [he] with n hh
    exact mul_le_mul_of_nonneg_left hh (hn n)
  simpa using h.sqrt.const_mul 4

/-- One may normalize the residual cover by the original product mean.
The individual loss in the mean is small compared with the residual mean. -/
private theorem residual_cost (hC : 0 < C)
    (hm : Tendsto (fun n => (A n).mean) atTop (𝓝 2))
    (he : ∀ᶠ n in atTop, (A n).second ≤ C)
    (hp : Tendsto p atTop (𝓝 0)) (hn : ∀ n, 0 ≤ p n)
    (hr : ∀ᶠ n in atTop, Restrict (A n) (B n) (p n) (s n))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, width (A n) n * (chain (row (B n) n)).frac ≤ 1 + ε := by
  have hl := loss_small he hp hn
  have hm' : ∀ᶠ n in atTop, 1 ≤ (B n).mean := by
    filter_upwards [hr, hm.eventually_const_le (by norm_num : (3:ℝ)/2 < 2),
      hl.eventually_le_const (by norm_num : (0:ℝ) < 1/2)] with n h hm₀ hl₀
    linarith only [h.mean, hm₀, hl₀]
  have he' : ∀ᶠ n in atTop, (B n).second ≤ 2*C := by
    filter_upwards [he, hr] with n h h'
    linarith only [h'.second, h]
  let δ := min 1 (ε/3)
  have hd : 0 < δ := by unfold δ; positivity
  have hd' : (1+δ)*(1+δ) ≤ 1+ε := by
    have h₁ : δ ≤ 1 := min_le_left _ _
    have h₂ : δ ≤ ε/3 := min_le_right _ _
    nlinarith only [h₂, mul_le_mul_of_nonneg_left h₁ hd.le]
  filter_upwards [hr, hm', hl.eventually_le_const hd,
    upper_eventually (by positivity) hm' he' hd] with n h h₁ h₂ h₃
  have hw : width (A n) n ≤ (1+δ) * width (B n) n := by
    have hb : (n:ℝ) ≤ width (B n) n :=
      (le_mul_of_one_le_right (Nat.cast_nonneg _) h₁).trans
        (le_add_of_nonneg_left zero_le_one)
    have hu : (A n).mean ≤ (B n).mean + δ := h.mean.trans (by gcongr)
    have hv := mul_le_mul_of_nonneg_left hb hd.le
    unfold width at hv ⊢
    linarith only [hv, mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  rw [density_eq] at h₃
  refine le_trans (mul_le_mul_of_nonneg_right hw (show 0 ≤ (chain (row (B n) n)).frac by
    unfold frac; positivity)) ?_
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left h₃ (by positivity)).trans hd'

/-- Use a set of letters with at least $b$ neighbors per selected letter
on average. Only the size of the union is counted. -/
theorem first_hit_upper (hC : 0 < C)
    (hm : Tendsto (fun n => (A n).mean) atTop (𝓝 2))
    (he : ∀ᶠ n in atTop, (A n).second ≤ C)
    (S : ∀ n, Finset (A n).V) {b : ℕ → ℝ}
    (hp : Tendsto (fun n => (A n).mass ((A n).openSet (S n))) atTop (𝓝 0))
    (hb : ∀ᶠ n in atTop, 0 < b n)
    (hs : ∀ᶠ n in atTop, b n * (A n).mass (S n) ≤ (A n).mass ((A n).openSet (S n)))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, let q := (1 - (A n).mass ((A n).openSet (S n)))^n
      normalizedDominationDensity (A n).G n ≤ (1-q) * (width (A n) n / b n) + q + ε := by
  choose B hB using fun n => choose_residual (A n) (S n)
  let p := fun n => (A n).mass ((A n).openSet (S n))
  have hn (n) : 0 ≤ p n := (A n).mass_nonneg _
  have hr : ∀ᶠ n in atTop, Restrict (A n) (B n) (p n) ((A n).mass (S n)) := by
    filter_upwards [hp.eventually_lt_const zero_lt_one] with n h
    exact hB n h
  filter_upwards [hr, hb, hs, hp.eventually_lt_const zero_lt_one,
    residual_cost hC hm he hp hn hr hε] with n h hb' hs' hp' hc
  intro q
  have hq : 0 ≤ q := pow_nonneg (sub_nonneg.mpr hp'.le) n
  have hq' : q ≤ 1 := pow_le_one₀ (sub_nonneg.mpr hp'.le)
    (sub_le_self _ (hn n))
  rw [density_eq]
  refine (mul_le_mul_of_nonneg_left (h.fraction hp' hb' hs' n) (width_pos _ _).le).trans ?_
  change width (A n) n * ((1-q)/b n + q * (chain (row (B n) n)).frac) ≤ _
  rw [mul_add, ← mul_div_assoc, mul_comm _ (1-q), mul_div_assoc,
    mul_left_comm _ q]
  linarith only [mul_le_mul_of_nonneg_left hc hq,
    mul_le_mul_of_nonneg_right hq' hε.le]

end ADCP.Mixed.Hubs
