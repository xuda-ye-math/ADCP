import Supplement.Infimum.Letters
import Supplement.Cubes.Strict

/-!
# From a product of matchings to a binary cube

Equality upon adding one binary coordinate descends to each component of
any chosen factor. Keeping one component per factor yields a cube of
dimension at least the total mean.
-/

noncomputable section
namespace ACPD.Mixed.Factor.Min
open ACPD.Mixed.Cube Finset
open scoped Classical BigOperators

/-- Adding a binary coordinate leaves the domination number unchanged. -/
def Unchanged (W : Factor) : Prop :=
  gamma (W.box edge) = gamma W

variable {W A : Factor}

theorem Unchanged.congr (h : Unchanged W) (e : W.Similar A) : Unchanged A :=
  (gamma_congr (e.box (Similar.refl edge))).symm.trans (h.trans (gamma_congr e))

private theorem swap_last (W A B : Factor) :
    ((W.box A).box B).Similar ((W.box B).box A) :=
  (box_assoc W A B).trans
    (((Similar.refl W).box (box_comm A B)).trans (box_assoc W B A).symm)

theorem Unchanged.component (h : Unchanged (W.box A)) (c : A.G.ConnectedComponent) :
    Unchanged (W.box (A.component c)) := by
  have he : gamma (W.box A) = gamma ((W.box edge).box A) :=
    h.symm.trans (gamma_congr (swap_last W A edge))
  rw [sum_gamma W A,sum_gamma (W.box edge) A] at he
  have hle (i : A.G.ConnectedComponent) (_ : i ∈ univ) :
      gamma (W.box (A.component i)) ≤ gamma ((W.box edge).box (A.component i)) :=
    (gamma_le_box _ edge).trans_eq (gamma_congr (swap_last _ _ _))
  have hec := (sum_eq_sum_iff_of_le hle).mp he c (mem_univ _)
  exact (gamma_congr (swap_last _ _ _)).trans hec.symm

private theorem unchanged_cube (L : List Factor) (hL : ∀ A ∈ L, Matching A)
    (n : ℕ) (h : Unchanged ((chain L).box (cube n))) :
    ∃ k : ℕ, (chain L).mean + n ≤ k ∧ Unchanged (cube k) := by
  induction L generalizing n with
  | nil =>
    refine ⟨n,?_,h.congr (unit_box (cube n))⟩
    rw [chain,mean_unit,zero_add]
  | cons A L ih =>
    obtain ⟨c,m,hm,hc⟩ := (hL A List.mem_cons_self).cubeComponent
    have h₁ : Unchanged (((chain L).box (cube n)).box A) :=
      h.congr ((box_assoc A _ _).trans (box_comm A _))
    have h₂ : Unchanged ((chain L).box (cube (n+m))) :=
      (h₁.component c).congr ((box_assoc _ _ _).trans
        ((Similar.refl _).box (((Similar.refl _).box hc).trans (cube_add _ _).symm)))
    obtain ⟨k,hk,he⟩ := ih (fun B hB => hL B (List.mem_cons_of_mem _ hB)) (n+m) h₂
    refine ⟨k,?_,he⟩
    rw [chain,mean_box]
    rw [Nat.cast_add] at hk
    linarith only [hm,hk]

private theorem changed_cube (k : ℕ) (hk : 3 ≤ k) : ¬ Unchanged (cube k) := by
  intro h
  have e : ((cube k).box edge).Similar (cube (k+1)) :=
    ((Similar.refl _).box ((chain_singleton edge).symm.trans (chain_cube 1))).trans
      (cube_add k 1).symm
  have he : gamma (cube k) = gamma (cube (k+1)) := h.symm.trans (gamma_congr e)
  unfold gamma at he
  rw [cube_gamma,cube_gamma] at he
  exact (strict_cube k hk).ne he

theorem changed_chain {L : List Factor} (hL : ∀ A ∈ L, Matching A)
    (hm : 2 < (chain L).mean) : ¬ Unchanged (chain L) := by
  intro h
  have he : (chain L).Similar ((chain L).box (cube 0)) :=
    (box_unit _).symm.trans ((Similar.refl _).box (chain_cube 0))
  obtain ⟨k,hk,hc⟩ := unchanged_cube L hL 0 (h.congr he)
  rw [Nat.cast_zero, add_zero] at hk
  have hk' : 2 < k := by exact_mod_cast hm.trans_le hk
  exact changed_cube k hk' hc

theorem LocalMinimum.unchanged (h : LocalMinimum W A) (ha : Matching A)
    (hp : 0 < A.mean) : Unchanged W := by
  obtain ⟨c,hc⟩ := ha.edgeComponent hp
  exact (gamma_congr ((Similar.refl W).box hc)).symm.trans (h.projection_eq c)

end ACPD.Mixed.Factor.Min
