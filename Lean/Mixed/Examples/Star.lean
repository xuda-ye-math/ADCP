import Mixed.Examples.StarCover
import Mixed.Extremal.Range

/-!
# Attaining the lower envelope under a second-moment budget

At total mean `μ` the extra budget is `sμ`. For `s ≤ 2` put stars
with about `2μ` leaves on a fraction close to `s/2` of the letters.
For `s > 2` use stars with about `sμ` leaves on all letters. In both
regimes the same threshold on the total mean suffices for the matching factors.
-/

noncomputable section
namespace ADCP.Mixed
open Factor

namespace Star

/-- A uniform bound on matching products after the normalization is
changed from the remaining mean to the full mean, at most two larger. -/
theorem matching_cost {η : ℝ} (hη : 0 < η) :
    ∃ T : ℝ, 2 ≤ T ∧ ∀ μ : ℝ, T ≤ μ → 1 ≤ η * μ ∧
      ∀ L : List Factor, (∀ B ∈ L, ∀ x, B.deg x ≤ 1) → μ - 2 ≤ (chain L).mean →
        (1 + μ) * (chain L).frac ≤ 1 + 2 * η := by
  obtain ⟨M,hM,hcost⟩ := uniform_chain_density 1 η le_rfl hη
  refine ⟨M + 2 * (1 + η) / η + 2, le_add_of_nonneg_left (by positivity), ?_⟩
  intro μ hμ
  have hsize : 2 * (1 + η) ≤ η * (μ - 2) := by
    apply (div_le_iff₀' hη).mp
    linarith only [hμ,hM]
  have hμ2 : 2 ≤ μ := le_trans (le_add_of_nonneg_left (by positivity)) hμ
  refine ⟨by linarith only [hsize,hη],?_⟩
  intro L hd hL
  have hm : M ≤ (chain L).mean := by
    have h := show 0 ≤ 2 * (1 + η) / η by positivity
    linarith only [h,hμ,hL]
  have hb : (chain L).density ≤ 1 + η := by
    linarith only [(abs_lt.mp (hcost L hd hm)).2]
  have hp : 0 < 1 + (chain L).mean := by linarith only [hm,hM]
  apply le_of_mul_le_mul_left _ hp
  calc
    _ = (1 + μ) * (chain L).density := by rw [Factor.density]; ring
    _ ≤ (1 + μ) * (1 + η) := mul_le_mul_of_nonneg_left hb (by linarith only [hμ2])
    _ ≤ _ := by linarith only [hsize,hη,hL,mul_le_mul_of_nonneg_left hL hη.le]

private theorem active_fraction {s η : ℝ} (hs : 0 ≤ s) (hη : 0 < η) :
    ∃ u : ℝ, RationalRate u ∧ u ≤ s/2 ∧ s/2 - η ≤ u := by
  rcases hs.eq_or_lt with rfl | hs'
  · exact ⟨0,⟨0,1,by decide,by norm_num⟩,by norm_num,by linarith⟩
  obtain ⟨u,hu,_,hhi,hlo⟩ := lower_rational (show 0 < s/2 by positivity) hη
  exact ⟨u,hu,hhi,hlo⟩

/-- Choose the rational fraction `u` of active rows and the integer
number `d` of leaves. The factor `1+2η` pays for the matching covers. -/
theorem parameters {η μ s : ℝ} (hη : 0 < η) (hμ : 0 < μ) (hsize : 1 ≤ η * μ)
    (hs : 0 ≤ s) :
    ∃ u : ℝ, RationalRate u ∧ u ≤ 1 ∧ ∃ d : ℕ, u * d ≤ s * μ ∧
      u * ((1 + μ) / (d+1)) + (1-u) * (1 + 2*η) ≤ (1 + 8*η) * lowerModel s := by
  by_cases hs2 : s ≤ 2
  · obtain ⟨u,hu,hhi,hlo⟩ := active_fraction hs hη
    let d := ⌊2 * μ⌋₊
    have hd : (d : ℝ) ≤ 2 * μ := Nat.floor_le (by positivity)
    have hd' : 2 * μ ≤ (d : ℝ) + 1 := (Nat.lt_floor_add_one _).le
    refine ⟨u,hu,by linarith only [hhi,hs2],d,?_,?_⟩
    · refine (mul_le_mul hhi hd (Nat.cast_nonneg _) (by positivity)).trans_eq ?_
      ring
    · have ha : (1 + μ) / (d+1) ≤ 1/2 + η := by
        rw [div_le_iff₀ (by positivity)]
        exact le_trans (by linarith only [hsize]) (mul_le_mul_of_nonneg_left hd' (by positivity))
      rw [lowerModel, ite_eq_left hs2]
      refine (add_le_add (mul_le_mul_of_nonneg_left ha hu.nonneg) le_rfl).trans ?_
      linarith only [hlo,hη,mul_nonneg hu.nonneg hη.le,mul_le_mul_of_nonneg_left hs2 hη.le]
  · let d := ⌊s * μ⌋₊
    have hsp : 0 < s := by linarith
    have hd : (d : ℝ) ≤ s * μ := Nat.floor_le (by positivity)
    have hd' : s * μ ≤ (d : ℝ) + 1 := (Nat.lt_floor_add_one _).le
    refine ⟨1,⟨1,1,by decide,by norm_num⟩,le_rfl,d,by rwa [one_mul],?_⟩
    rw [one_mul, sub_self, zero_mul, add_zero, lowerModel, ite_eq_right hs2,
      mul_one_div, div_le_div_iff₀ (by positivity) hsp]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hd' (by positivity))
    linarith only [hs,mul_le_mul_of_nonneg_right hsize hs]

end Star

/-- For every sufficiently large rational mean, products of one star
factor and matching factors attain the lower envelope up to any prescribed
relative error, uniformly over the entire range of excess budgets. -/
theorem star_extremal (ε : ℝ) (he : 0 < ε) :
    ∃ T : ℝ, 1 ≤ T ∧ ∀ μ : ℝ, T ≤ μ → RationalRate μ → ∀ s : ℝ, 0 ≤ s →
      ∃ d ∈ momentRange μ (1+s), d ≤ (1+ε) * lowerModel s := by
  let η := ε / 8
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨T,hT,hmatch⟩ := Star.matching_cost hη
  refine ⟨T,by linarith only [hT],?_⟩
  intro μ hμ hr s hs
  have h2 := hT.trans hμ
  have hp : 0 < μ := by linarith only [h2]
  obtain ⟨hsize,hrest⟩ := hmatch μ hμ
  obtain ⟨u,hu,hu1,d,hbudget,hcost⟩ := Star.parameters hη hp hsize hs
  obtain ⟨A,L,hm,hE,hL,hd,hc⟩ := Star.product hr h2 hu hu1 d
  refine ⟨(chain (A :: L)).density, ⟨A :: L,hm,?_,rfl⟩,?_⟩
  · exact hE.trans (by linarith only [hbudget])
  · have hb := hrest L hd hL
    rw [Factor.density, hm]
    calc
      _ ≤ (1 + μ) * (u / (d+1) + (1-u) * (chain L).frac) :=
        mul_le_mul_of_nonneg_left hc (by positivity)
      _ = u * ((1 + μ) / (d+1)) + (1-u) * ((1 + μ) * (chain L).frac) := by ring
      _ ≤ u * ((1 + μ) / (d+1)) + (1-u) * (1 + 2*η) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr hu1))
      _ ≤ (1 + 8*η) * lowerModel s := hcost
      _ = _ := by unfold η; ring

end ADCP.Mixed
