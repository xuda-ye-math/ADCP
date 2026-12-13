import Supplement.Infimum.Rigidity
import Supplement.Sum.Mix
import Mixed.Extremal.Range

/-!
# Replacing a factor under a strict moment bound

Permuting the input list preserves both the budget and the objective.
A small rational mixture at the first factor then proves the needed local
minimum property without changing the prescribed total mean.
-/

noncomputable section
namespace ACPD.Mixed.Factor.Min
open scoped Classical

structure SlackMinimum (L : List Factor) (μ R : ℝ) : Prop where
  mean_eq : (chain L).mean = μ
  slack : energy L < R * μ
  min_eq : (chain L).density = sInf (momentRange μ R)

variable {L M : List Factor} {μ R : ℝ} {A : Factor}

theorem SlackMinimum.perm (h : SlackMinimum L μ R) (p : L.Perm M) :
    SlackMinimum M μ R where
  mean_eq := (chain_perm p).mean.symm.trans h.mean_eq
  slack := ((p.map second).sum_eq.symm).trans_lt h.slack
  min_eq := (chain_perm p).density.symm.trans h.min_eq

theorem SlackMinimum.localMinimum (h : SlackMinimum (A :: L) μ R) :
    LocalMinimum (chain L) A := by
  intro Y hY
  obtain ⟨Z,b,hb,hZ,hs,hf⟩ :=
    exists_small_mix A Y hY (sub_pos.mpr h.slack)
  have hm := h.mean_eq
  rw [chain,mean_box] at hm
  have hzm : (chain (Z :: L)).mean = μ := by rw [chain,mean_box,hZ,hm]
  have hze : energy (Z :: L) ≤ R * μ := by
    change Z.second + energy L ≤ _
    change Z.second < A.second + (R * μ - (A.second + energy L)) at hs
    linarith only [hs]
  have hle : (chain (A :: L)).density ≤ (chain (Z :: L)).density := by
    rw [h.min_eq]
    exact csInf_le (momentRange_bddBelow _ _) ⟨Z :: L, hzm, hze, rfl⟩
  rw [density,density,h.mean_eq,hzm] at hle
  have hp : 0 < 1 + μ := by
    rw [← h.mean_eq]
    exact add_pos_of_pos_of_nonneg one_pos (mean_nonneg _)
  have hfc := le_of_mul_le_mul_left hle hp
  rw [chain,chain,(box_comm A _).frac,(box_comm Z _).frac,hf] at hfc
  apply le_of_mul_le_mul_left _ hb
  linarith only [hfc]

theorem SlackMinimum.matching (h : SlackMinimum L μ R) (hμ : 3 < μ) :
    ∀ A ∈ L, Matching A := by
  intro B hB
  have hp := h.perm (List.perm_cons_erase hB)
  have hm := hp.mean_eq
  rw [chain,mean_box] at hm
  exact hp.localMinimum.matching (by linarith only [hp.localMinimum.lt_two,hm,hμ])

theorem exists_mean_pos (h : 0 < (chain L).mean) :
    ∃ A ∈ L, 0 < A.mean := by
  induction L with
  | nil =>
    rw [chain,mean_unit] at h
    exact (lt_irrefl _ h).elim
  | cons A L ih =>
    by_cases ha : 0 < A.mean
    · exact ⟨A,List.mem_cons_self,ha⟩
    rw [chain,mean_box] at h
    obtain ⟨B,hB,hb⟩ := ih (by linarith only [h,ha])
    exact ⟨B,List.mem_cons_of_mem A hB,hb⟩

end ACPD.Mixed.Factor.Min
