import Mixed.Examples.CliqueRows
import Mixed.Extremal.Range
import Supplement.Supremum.Split

/-!
# Nonattainment of the upper extremal envelopes (Section 9.1, Proposition 8)

For every positive rational `μ`, `sup_{H ∈ C(μ, D)} D(H)` is unattained whenever
`D ≥ 8 μ`, and `sup_{H ∈ M(μ, R)} D(H)` is unattained whenever `⌊R⌋ ≥ 8 μ`.
-/

noncomputable section
namespace ADCP.Mixed
open Factor
open scoped Classical

namespace Factor

/-- Split a positive-mean factor, retaining all other factors with multiplicity. -/
theorem improve_chain (L : List Factor) (hm : 0 < (chain L).mean)
    (ht : 7 / 8 < (chain L).frac) :
    ∃ K : List Factor, (chain K).mean = (chain L).mean ∧ energy K = energy L ∧
      (∀ D : ℝ, 0 ≤ D → (∀ A ∈ L, ∀ x, A.deg x ≤ D) → ∀ B ∈ K, ∀ y, B.deg y ≤ D) ∧
      (chain L).density < (chain K).density := by
  have hpos : ∃ A ∈ L, 0 < A.mean := by
    by_contra! hn
    have hz : (chain L).mean = 0 := by
      rw [mean_chain]
      refine List.sum_eq_zero ?_
      intro a ha
      obtain ⟨A,hA,rfl⟩ := List.mem_map.mp ha
      exact le_antisymm (hn A hA) A.mean_nonneg
    exact hm.ne' hz
  obtain ⟨A,hA,ha⟩ := hpos
  let M := L.erase A
  have hp : L.Perm (A :: M) := List.perm_cons_erase hA
  have hi : (chain L).Similar ((chain M).box A) :=
    (chain_perm hp).trans (box_comm A (chain M))
  obtain ⟨B,hb,hs,hd,hf⟩ := exists_improving_split (chain M) A ha (ht.trans_eq hi.frac)
  have hj : (chain (B :: B :: M)).Similar (((chain M).box B).box B) :=
    (box_comm B (B.box (chain M))).trans ((box_comm B (chain M)).box (Similar.refl B))
  have he : (chain (B :: B :: M)).mean = (chain L).mean := by
    rw [hi.mean, hj.mean, mean_box, mean_box, mean_box, hb]
    ring
  refine ⟨B :: B :: M, he, ?_, ?_, ?_⟩
  · rw [energy, energy, (hp.map second).sum_eq]
    simp only [List.map_cons, List.sum_cons, hs]
    ring
  · intro D hD h C hc
    have hB := hd D hD (h A hA)
    rcases List.mem_cons.mp hc with rfl | hc
    · exact hB
    rcases List.mem_cons.mp hc with rfl | hc
    · exact hB
    · exact h C (List.erase_subset hc)
  · rw [density, density, he, hi.frac, hj.frac]
    exact mul_lt_mul_of_pos_left hf (by positivity)

end Factor

private theorem sparse_cap_witness {μ : ℝ} {D : ℕ} (hq : RationalRate μ)
    (hm : 0 < μ) (hd : 8 * μ ≤ (D:ℝ)) :
    ∃ d ∈ capRange μ D, (1+μ)*(7/8) < d := by
  have hp : 0 < (D:ℝ) := (by positivity : 0 < 8 * μ).trans_le hd
  have hn : 0 < D := Nat.cast_pos.mp hp
  have hu : μ / D ≤ 1/8 := (div_le_iff₀ hp).mpr (by linarith)
  obtain ⟨A,ha,hD,hi,he⟩ :=
    Clique.sparse_clique (hq.div_nat hn) (hu.trans (by norm_num)) hn
  rw [div_mul_cancel₀ _ hp.ne'] at ha
  have hf : 7/8 < A.frac := by
    have hl := A.lower_with_isolated (le_refl (0:ℝ)) (fun x y h => by
      rw [he x y h, add_zero])
    rw [hi, ha, add_zero, sub_sub_cancel] at hl
    have ht : 0 < (μ / D)^2 / (1+μ) := by positivity
    linarith only [hl,hu,ht]
  have hc := chain_singleton A
  refine ⟨A.density, ⟨[A],hc.mean.trans ha,?_,hc.density⟩,?_⟩
  · intro B hB
    rwa [List.mem_singleton.mp hB]
  · rw [density, ha]
    exact mul_lt_mul_of_pos_left hf (by positivity)

/-- At every positive rational mean, an integer factor degree cap at
least eight times the mean precludes an attaining product. -/
theorem sSup_capRange_notMem {μ : ℝ} {D : ℕ} (hq : RationalRate μ)
    (hm : 0 < μ) (hd : 8 * μ ≤ (D:ℝ)) :
    sSup (capRange μ D) ∉ capRange μ D := by
  intro h
  obtain ⟨d,hmem,hlt⟩ := sparse_cap_witness hq hm hd
  obtain ⟨L,hL,hc,he⟩ := h
  have ht := hlt.trans_le (le_csSup (capRange_bddAbove _ _) hmem)
  rw [← he, density, hL] at ht
  obtain ⟨K,hK,_,hb,hf⟩ := improve_chain L (hm.trans_eq hL.symm)
    (lt_of_mul_lt_mul_left ht (by positivity))
  have hk : (chain K).density ∈ capRange μ D :=
    ⟨K,hK.trans hL,hb D (by positivity) hc,rfl⟩
  exact hf.not_ge ((le_csSup (capRange_bddAbove _ _) hk).trans_eq he.symm)

/-- The floor of the second-moment parameter suffices for the initial
witness. The improving split keeps the exact second-moment sum. -/
theorem sSup_momentRange_notMem {μ R : ℝ} (hq : RationalRate μ)
    (hm : 0 < μ) (hr : 8 * μ ≤ (⌊R⌋₊:ℝ)) :
    sSup (momentRange μ R) ∉ momentRange μ R := by
  intro h
  have hp : 0 < ⌊R⌋₊ := Nat.cast_pos.mp ((by positivity : 0 < 8 * μ).trans_le hr)
  have hR : 0 ≤ R := zero_le_one.trans (Nat.floor_pos.mp hp)
  obtain ⟨d,hmem,hlt⟩ := sparse_cap_witness hq hm hr
  have hd : d ∈ momentRange μ R := capRange_subset (Nat.floor_le hR) hmem
  obtain ⟨L,hL,hc,he⟩ := h
  have ht := hlt.trans_le (le_csSup (momentRange_bddAbove _ _) hd)
  rw [← he, density, hL] at ht
  obtain ⟨K,hK,hs,_,hf⟩ := improve_chain L (hm.trans_eq hL.symm)
    (lt_of_mul_lt_mul_left ht (by positivity))
  have hk : (chain K).density ∈ momentRange μ R :=
    ⟨K,hK.trans hL,hs.trans_le hc,rfl⟩
  exact hf.not_ge ((le_csSup (momentRange_bddAbove _ _) hk).trans_eq he.symm)

end ADCP.Mixed
