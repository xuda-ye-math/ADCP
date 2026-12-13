import Mixed.Surplus.Residual

/-!
# Peeling one coordinate at a time (Section 7.2, Lemma 24)

We process a suffix first, keeping a single reserve for every prefix.
The auxiliary accumulator `m` tracks the sum of selected hit fractions
`p_i = |N_i(S_i)| / |V(G_i)|` during ordinary steps (`Bound.step`), and is set
to `M` (with `ϱ := 0`) in the `full` branch when a single coordinate covers
everything (`p_i = 1`). Meanwhile `ϱ` tracks the first-hit survival probability
`∏_i (1 - p_i)` left after all selected coordinates.
-/

noncomputable section
namespace ADCP.Mixed
open Finset
open scoped Classical BigOperators
open Factor Real

namespace Peel

variable {a ρ r M m ϱ : ℝ} {T L : List Factor}

structure Bound (r ρ a M : ℝ) (L T : List Factor) (m ϱ : ℝ) : Prop where
  reached : min M (totalSurplus L r) ≤ m
  stopped : m ≤ M+1
  nonneg : 0 ≤ ϱ
  small : ϱ ≤ exp (-m)
  second : energy T ≤ energy L / (1-ρ)
  lost : (chain L).mean ≤ (chain T).mean + a * energy L + m / (a*ρ^2)
  cover : ∀ (P Z : Factor) (V : Finset Z.V),
    r * (reserve Z V).cost (P.box (chain L)) ≤
      1-ϱ+ϱ*r*(reserve Z V).cost (P.box (chain T))

theorem keep_second (hρ : 0 < ρ) (hρ' : ρ ≤ 1/2) {e : ℝ} (he : 0 ≤ e) :
    e ≤ e / (1-ρ) :=
  (le_div_iff₀ (by linarith : 0 < 1-ρ)).mpr
    (mul_le_of_le_one_right he (by linarith))

theorem loss {p e : ℝ} (ha : 0 < a) (hρ : 0 < ρ) (hp : 0 ≤ p) (he : 0 ≤ e) :
    2/ρ*√(p*e) ≤ a*e + p/(a*ρ^2) := by
  rw [sqrt_mul hp]
  have h := sq_nonneg (a*ρ*√e - √p)
  rw [sub_sq, mul_pow, sq_sqrt he, sq_sqrt hp] at h
  field_simp
  linarith only [h]

theorem Bound.skip (h : Bound r ρ a M L T m ϱ)
    (hρ : 0 < ρ) (hρ' : ρ ≤ 1/2) (ha : 0 < a) (hm : M ≤ m) (A : Factor) :
    Bound r ρ a M (A::L) (A::T) m ϱ := by
  refine ⟨(min_le_left _ _).trans hm,h.stopped,h.nonneg,h.small,?_,?_,?_⟩
  · change A.second + energy T ≤ (A.second + energy L)/(1-ρ)
    rw [add_div]
    exact add_le_add (keep_second hρ hρ' A.second_nonneg) h.second
  · rw [chain,chain,mean_box,mean_box]
    change A.mean + (chain L).mean ≤ A.mean + (chain T).mean +
      a * (A.second + energy L) + _
    linarith only [h.lost,mul_nonneg ha.le A.second_nonneg]
  · intro P Z V
    rw [chain,chain,← (reserve Z V).similar (box_assoc P A _),← (reserve Z V).similar (box_assoc P A _)]
    exact h.cover _ _ _

theorem full (hr : 0 < r) (hρ : 0 < ρ) (hρ' : ρ ≤ 1/2) (ha : 0 < a)
    (hM : 0 ≤ M) (A : Factor) (S : Finset A.V) (hc : r * A.mass S ≤ 1)
    (hp : A.mass (A.openSet S) = 1) :
    Bound r ρ a M (A::L) (A::L) M 0 := by
  refine ⟨min_le_left _ _,by linarith,le_rfl,(exp_pos _).le,
    keep_second hρ hρ' (energy_nonneg _),?_,?_⟩
  · have := energy_nonneg (A::L)
    exact (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity))
  · intro P Z V
    rw [sub_zero,zero_mul,zero_mul,add_zero,chain]
    exact (mul_le_mul_of_nonneg_left (A.frac_open_full S hp P _ Z V) hr.le).trans hc

theorem Bound.step (h : Bound r ρ a M L T m ϱ)
    (hr : 0 < r) (hρ : 0 < ρ) (hρ' : ρ ≤ 1/2) (ha : 0 < a) (hm : m < M)
    (A : Factor) (S : Finset A.V) (hs : A.mass (A.openSet S) - r*A.mass S = A.surplus r)
    (hp : A.mass (A.openSet S) < 1) :
    ∃ B : Factor, Bound r ρ a M (A::L) (B::T)
      (m + A.mass (A.openSet S)) (ϱ*(1-A.mass (A.openSet S))) := by
  obtain ⟨B,hb,hl,hc⟩ := A.residual S hρ hρ' hp
  let p := A.mass (A.openSet S)
  have hp₀ : 0 ≤ p := A.mass_nonneg _
  have h₀ : 0 ≤ 1-p := sub_nonneg.mpr hp.le
  have hϱ := h.nonneg
  change A.mean ≤ B.mean + 2/ρ*√(p*A.second) at hl
  have hv := h.reached
  rw [min_le_iff] at hv
  have ha' := hv.resolve_left hm.not_ge
  have h₁ : A.surplus r ≤ p := hs.symm.le.trans (sub_le_self _ (mul_nonneg hr.le (A.mass_nonneg _)))
  have h₂ : r*A.mass S ≤ p := sub_nonneg.mp (hs.symm ▸ A.surplus_nonneg r)
  refine ⟨B,?_,by linarith only [hm,hp],mul_nonneg hϱ h₀,?_,?_,?_,?_⟩
  · rw [totalSurplus_cons]
    exact (min_le_right _ _).trans ((add_le_add h₁ ha').trans_eq (add_comm _ _))
  · rw [neg_add,exp_add]
    exact mul_le_mul h.small (one_sub_le_exp_neg p) h₀ (exp_pos _).le
  · change B.second + energy T ≤ (A.second + energy L)/(1-ρ)
    rw [add_div]
    exact add_le_add hb h.second
  · rw [chain,chain,mean_box,mean_box]
    change A.mean + (chain L).mean ≤ B.mean + (chain T).mean +
      a * (A.second + energy L) + (m+p)/(a*ρ^2)
    rw [add_div]
    linarith only [hl,h.lost,loss ha hρ hp₀ A.second_nonneg]
  · intro P Z V
    have hi := h.cover (P.box A) Z V
    rw [(reserve Z V).similar (box_assoc _ _ _),(reserve Z V).similar (box_assoc _ _ _)] at hi
    have h₃ := mul_le_mul_of_nonneg_left (hc P (chain T) Z V) (mul_nonneg hϱ hr.le)
    rw [chain,chain]
    unfold p at h₂
    linarith only [hi,h₃,mul_le_mul_of_nonneg_left h₂ hϱ]

theorem build (hr : 0 < r) (hρ : 0 < ρ) (hρ' : ρ ≤ 1/2) (ha : 0 < a)
    (hM : 0 ≤ M) (L : List Factor) :
    ∃ T : List Factor, ∃ m ϱ : ℝ, Bound r ρ a M L T m ϱ := by
  induction L with
  | nil =>
    refine ⟨[],0,1,?_,by linarith,zero_le_one,by simp,?_,?_,?_⟩
    · simp [totalSurplus]
    · simp [energy]
    · simp [energy]
    · intro P Z V
      simp
  | cons A L ih =>
    obtain ⟨T,m,ϱ,h⟩ := ih
    rcases le_or_gt M m with hm|hm
    · exact ⟨_,_,_,h.skip hρ hρ' ha hm A⟩
    obtain ⟨S,hs⟩ := A.surplus_mass_spec r
    rcases (A.mass_le_one (A.openSet S)).eq_or_lt with hp|hp
    · have hc : r*A.mass S ≤ 1 := by linarith only [hp,hs,A.surplus_nonneg r]
      exact ⟨_,_,_,full hr hρ hρ' ha hM A S hc hp⟩
    obtain ⟨B,hB⟩ := h.step hr hρ hρ' ha hm A S hs hp
    exact ⟨_,_,_,hB⟩

end Peel

/-- First-coordinate peeling yielding survival probability `ϱ ≤ exp(-min(M, S_A(r)))`
and a residual product `A'` (`T`) of controlled mean and second moment (Section 7.2, Lemma 24). -/
theorem residual_product (L : List Factor) {a ρ r M : ℝ}
    (hr : 0 < r) (hρ : 0 < ρ) (hρ' : ρ ≤ 1/2) (ha : 0 < a) (hM : 0 ≤ M) :
    ∃ (T : List Factor) (ϱ : ℝ), 0 ≤ ϱ ∧ ϱ ≤ exp (-min M (totalSurplus L r)) ∧
      energy T ≤ energy L / (1-ρ) ∧
      (chain L).mean ≤ (chain T).mean + a * energy L + (M+1) / (a*ρ^2) ∧
      ∀ (Z : Factor) (V : Finset Z.V),
        r * (reserve Z V).cost (chain L) ≤ 1-ϱ + ϱ*r*(reserve Z V).cost (chain T) := by
  obtain ⟨T,m,ϱ,h⟩ := Peel.build hr hρ hρ' ha hM L
  refine ⟨T,ϱ,h.nonneg,h.small.trans (exp_le_exp.mpr (neg_le_neg h.reached)),
    h.second,h.lost.trans (add_le_add le_rfl ?_),?_⟩
  · exact div_le_div_of_nonneg_right h.stopped (by positivity)
  · intro Z V
    simpa only [(reserve Z V).similar (unit_box _)] using h.cover unit Z V

end ADCP.Mixed
