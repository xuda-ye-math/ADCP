import Mathlib

/-!
# Covering codes in the Hamming metric

No graph definitions are used here. The feasible sets are all subsets
of the word space, without a linearity or algebraic assumption.
-/

noncomputable section
namespace ADCP.Codes
open Finset
open scoped Classical

variable {A B : Type*} [DecidableEq A] [DecidableEq B] {n R : ℕ}

/-- Every word lies at Hamming distance at most R from a codeword. -/
def Covers (C : Finset (Fin n → A)) (R : ℕ) : Prop :=
  ∀ x, ∃ y ∈ C, hammingDist x y ≤ R

/-- Minimum size for an arbitrary alphabet. -/
def minimum (A : Type*) [DecidableEq A] [Fintype A] (n R : ℕ) : ℕ :=
  sInf {k : ℕ | ∃ C : Finset (Fin n → A), Covers C R ∧ C.card = k}

/-- The classical covering number, written K_q(n,R). -/
def K (q n R : ℕ) := minimum (Fin q) n R

theorem minimum_le [Fintype A] {C : Finset (Fin n → A)} (h : Covers C R) :
    minimum A n R ≤ C.card :=
  Nat.sInf_le ⟨C,h,rfl⟩

theorem minimum_spec (A : Type*) [DecidableEq A] [Fintype A] (n R : ℕ) :
    ∃ C : Finset (Fin n → A), Covers C R ∧ C.card = minimum A n R := by
  apply Nat.sInf_mem (s := {k : ℕ | ∃ C : Finset (Fin n → A), Covers C R ∧ C.card = k})
  exact ⟨_,univ,fun x => ⟨x,mem_univ _,by simp⟩,rfl⟩

theorem K_spec (q n R : ℕ) : IsLeast
    {k : ℕ | ∃ C : Finset (Fin n → Fin q), (∀ x, ∃ y ∈ C, hammingDist x y ≤ R) ∧
      C.card = k} (K q n R) := by
  refine ⟨minimum_spec _ _ _,?_⟩
  rintro _ ⟨C,h,rfl⟩
  exact minimum_le h

theorem Covers.relabel {C : Finset (Fin n → A)} (h : Covers C R) (e : A ≃ B) :
    Covers (C.map ((Equiv.refl (Fin n)).arrowCongr e).toEmbedding) R := by
  intro x
  let f := (Equiv.refl (Fin n)).arrowCongr e
  obtain ⟨u,rfl⟩ := f.surjective x
  obtain ⟨y,hy,hd⟩ := h u
  refine ⟨f y,mem_map.mpr ⟨y,hy,rfl⟩,?_⟩
  exact (hammingDist_comp (β := fun _ : Fin n => B) (γ := fun _ : Fin n => A)
    (x := u) (y := y) (fun _ => e) (fun _ => e.injective)).le.trans hd

theorem minimum_eq_of_equiv [Fintype A] [Fintype B] (e : A ≃ B) (n R : ℕ) :
    minimum A n R = minimum B n R := by
  obtain ⟨C,hC,hc⟩ := minimum_spec A n R
  obtain ⟨D,hD,hd⟩ := minimum_spec B n R
  apply le_antisymm
  · simpa only [card_map,hd] using minimum_le (hD.relabel e.symm)
  · simpa only [card_map,hc] using minimum_le (hC.relabel e)

theorem minimum_eq_K [Fintype A] (n R : ℕ) :
    minimum A n R = K (Fintype.card A) n R :=
  minimum_eq_of_equiv (Fintype.equivFin A) n R

end ADCP.Codes
