import Mixed.Product.Isomorphism

/-!
# Finite families and lists of factors

We enumerate the index type, retaining repeated factors. Splitting this
enumeration into successive batches and flattening them recovers the
original list exactly. Both constructions include empty products.
-/

noncomputable section
namespace ADCP.Mixed.Factor
open scoped Classical BigOperators

variable {I J : Type} [Fintype I] [Fintype J]

/-- Reindex a product of possibly different vertex types. -/
theorem bundle_reindex [DecidableEq I] [DecidableEq J] (e : J ≃ I) (A : I → Factor) :
    (bundle A).Similar (bundle fun j => A (e j)) := by
  refine ⟨⟨(Equiv.piCongrLeft (fun i => (A i).V) e).symm, ?_⟩⟩
  intro x y
  constructor
  · rintro ⟨j, hj, he⟩
    refine ⟨e j, hj, ?_⟩
    intro i hi
    obtain ⟨k, rfl⟩ := e.surjective i
    exact he k (mt (congrArg e) hi)
  · rintro ⟨i, hi, he⟩
    obtain ⟨j, rfl⟩ := e.surjective i
    exact ⟨j, hi, fun k hk => he (e k) (fun h => hk (e.injective h))⟩

theorem bundle_fin_succ {n : ℕ} (A : Fin (n+1) → Factor) :
    (bundle A).Similar ((A 0).box (bundle fun i : Fin n => A i.succ)) := by
  refine ⟨⟨(Fin.consEquiv fun i => (A i).V).symm, ?_⟩⟩
  intro x y
  constructor
  · rintro (⟨h, he⟩ | ⟨⟨i, hi, he⟩, h⟩)
    · refine ⟨0, h, ?_⟩
      exact Fin.forall_fin_succ.mpr ⟨fun hn => (hn rfl).elim, fun j _ => congrFun he j⟩
    · refine ⟨i.succ, hi, ?_⟩
      exact Fin.forall_fin_succ.mpr ⟨fun _ => h, fun j hj => he j (mt Fin.succ_inj.mpr hj)⟩
  · rintro ⟨i, hi, he⟩
    cases i using Fin.cases with
    | zero => exact Or.inl ⟨hi, funext fun j => he _ j.succ_ne_zero⟩
    | succ i =>
      exact Or.inr ⟨⟨i, hi, fun j hj => he _ (mt Fin.succ_inj.mp hj)⟩,
        he 0 i.succ_ne_zero.symm⟩

theorem bundle_fin {n : ℕ} (A : Fin n → Factor) :
    (bundle A).Similar (chain (List.ofFn A)) := by
  induction n with
  | zero =>
    refine ⟨⟨Equiv.ofUnique (∀ i, (A i).V) Unit, ?_⟩⟩
    intro x y
    exact ⟨fun h => False.elim h, fun ⟨i, _⟩ => Fin.elim0 i⟩
  | succ n ih =>
    rw [List.ofFn_succ]
    exact (bundle_fin_succ A).trans ((Similar.refl (A 0)).box (ih fun i => A i.succ))

/-- List all factors with multiplicity, in an enumeration of the indices. -/
def familyList (A : I → Factor) : List Factor :=
  List.ofFn fun i => A ((Fintype.equivFin I).symm i)

theorem length_familyList (A : I → Factor) : (familyList A).length = Fintype.card I :=
  List.length_ofFn

theorem mem_familyList {A : I → Factor} {B : Factor} :
    B ∈ familyList A ↔ ∃ i, A i = B := by
  rw [familyList, List.mem_ofFn]
  exact ((Fintype.equivFin I).symm.surjective.exists (p := fun i => A i = B)).symm

theorem sum_familyList {M : Type*} [AddCommMonoid M] (A : I → Factor) (f : Factor → M) :
    ((familyList A).map f).sum = ∑ i, f (A i) := by
  rw [familyList, List.map_ofFn, List.sum_ofFn]
  exact Fintype.sum_equiv (Fintype.equivFin I).symm _ _ fun _ => rfl

theorem prod_familyList {M : Type*} [CommMonoid M] (A : I → Factor) (f : Factor → M) :
    ((familyList A).map f).prod = ∏ i, f (A i) := by
  rw [familyList, List.map_ofFn, List.prod_ofFn]
  exact Fintype.prod_equiv (Fintype.equivFin I).symm _ _ fun _ => rfl

theorem bundle_familyList [DecidableEq I] (A : I → Factor) :
    (bundle A).Similar (chain (familyList A)) :=
  (bundle_reindex (Fintype.equivFin I).symm A).trans (bundle_fin _)

theorem chain_flatten (L : List (List Factor)) :
    (chain L.flatten).Similar (chain (L.map chain)) := by
  induction L with
  | nil => exact Similar.refl _
  | cons U L ih =>
    exact (chain_append U L.flatten).trans ((Similar.refl (chain U)).box ih)

/-- Divide a list of length `|J| * n` into `|J|` batches of `n` consecutive factors. -/
theorem batches (J : Type) [Fintype J] [DecidableEq J] {L : List Factor} {n : ℕ}
    (h : L.length = Fintype.card J * n) :
    ∃ B : J → List Factor, (∀ j, (B j).length = n) ∧ (∀ j, ∀ A ∈ B j, A ∈ L) ∧
      (chain L).Similar (bundle (fun j => chain (B j))) := by
  obtain ⟨B, hB, hlen⟩ : ∃ B : Fin (Fintype.card J) → List Factor,
      L = (List.ofFn B).flatten ∧ ∀ i, (B i).length = n := by
    have hL := (List.ofFn_get L).symm.trans ((List.ofFn_congr h L.get).trans (List.ofFn_mul _))
    exact ⟨_, hL, fun _ => List.length_ofFn⟩
  let e := Fintype.equivFin J
  refine ⟨fun j => B (e j), fun j => hlen (e j), ?_, ?_⟩
  · intro j A hA
    rw [hB]
    exact List.mem_flatten.mpr ⟨B (e j), List.mem_ofFn.mpr ⟨e j, rfl⟩, hA⟩
  · rw [hB]
    refine (chain_flatten _).trans ?_
    rw [List.map_ofFn]
    exact (bundle_fin (chain ∘ B)).symm.trans (bundle_reindex e _)

end ADCP.Mixed.Factor
