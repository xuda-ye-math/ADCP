import Mixed.Product.Basic

/-!
# Invariance and regrouping for binary products

Graph isomorphisms preserve the two degree moments and transport any
labeling with its full sets of visible colors. The product identities below
let us combine adjacent groups of factors without identifying vertex types.
-/

noncomputable section
namespace ACPD.Mixed.Factor
open Finset
open scoped Classical BigOperators

variable {A B C D : Factor}

@[refl] theorem Similar.refl (A : Factor) : A.Similar A :=
  ⟨SimpleGraph.Iso.refl⟩

@[symm] theorem Similar.symm (h : A.Similar B) : B.Similar A := by
  obtain ⟨e⟩ := h
  exact ⟨e.symm⟩

theorem Similar.trans (h : A.Similar B) (h' : B.Similar C) : A.Similar C := by
  obtain ⟨e⟩ := h
  obtain ⟨f⟩ := h'
  exact ⟨e.trans f⟩

theorem Similar.box (h : A.Similar B) (h' : C.Similar D) :
    (A.box C).Similar (B.box D) := by
  obtain ⟨e⟩ := h
  obtain ⟨f⟩ := h'
  refine ⟨⟨Equiv.prodCongr e.toEquiv f.toEquiv, ?_⟩⟩
  rintro ⟨a,c⟩ ⟨a',c'⟩
  change (B.G □ D.G).Adj (e a, f c) (e a', f c') ↔ (A.G □ C.G).Adj (a,c) (a',c')
  simp only [SimpleGraph.boxProd_adj, e.map_adj_iff, f.map_adj_iff, e.injective.eq_iff,
    f.injective.eq_iff]

theorem Similar.card (h : A.Similar B) : Fintype.card A.V = Fintype.card B.V := by
  obtain ⟨e⟩ := h
  exact Fintype.card_congr e.toEquiv

theorem Similar.frac (h : A.Similar B) : A.frac = B.frac := by
  obtain ⟨e⟩ := h
  unfold Factor.frac
  rw [dominationNumber_eq_of_iso e, Fintype.card_congr e.toEquiv]

theorem deg_iso (e : A.G ≃g B.G) (x : A.V) : A.deg x = B.deg (e x) := by
  unfold deg
  congr 1
  exact card_equiv e.toEquiv fun y => by
    change y ∈ A.neighbors x ↔ e y ∈ B.neighbors (e x)
    simp [neighbors, e.map_adj_iff]

theorem Similar.mean (h : A.Similar B) : A.mean = B.mean := by
  obtain ⟨e⟩ := h
  exact Fintype.expect_equiv e.toEquiv _ _ (deg_iso e)

theorem Similar.density (h : A.Similar B) : A.density = B.density := by
  unfold Factor.density
  rw [h.mean, h.frac]

theorem Similar.second (h : A.Similar B) : A.second = B.second := by
  obtain ⟨e⟩ := h
  exact Fintype.expect_equiv e.toEquiv (fun x => A.deg x ^ 2) (fun y => B.deg y ^ 2)
    fun x => congrArg (· ^ 2) (deg_iso e x)

theorem seen_iso {Q : Type} [DecidableEq Q] (e : A.G ≃g B.G) (f : A.V → Q) (x : A.V) :
    A.seen f x = B.seen (f ∘ e.symm) (e x) := by
  ext c
  simp only [seen, neighbors, mem_image, mem_filter, mem_univ, true_and, Function.comp_apply]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨e y, e.map_adj_iff.mpr hy, congrArg f (e.symm_apply_apply y)⟩
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨y, rfl⟩ := e.surjective z
    exact ⟨y, e.map_adj_iff.mp hz, congrArg f (e.symm_apply_apply y).symm⟩

theorem Similar.transport (h : A.Similar B) {Q : Type} [DecidableEq Q] (f : A.V → Q) :
    ∃ g : B.V → Q, B.weight g = A.weight f := by
  obtain ⟨e⟩ := h
  refine ⟨f ∘ e.symm, ?_⟩
  symm
  unfold weight
  refine Fintype.expect_equiv e.toEquiv _ _ fun x => ?_
  rw [seen_iso e f x]
  rfl

theorem box_comm (A B : Factor) : (A.box B).Similar (B.box A) :=
  ⟨SimpleGraph.boxProdComm A.G B.G⟩

theorem box_assoc (A B C : Factor) : ((A.box B).box C).Similar (A.box (B.box C)) :=
  ⟨SimpleGraph.boxProdAssoc A.G B.G C.G⟩

theorem box_unit (A : Factor) : (A.box unit).Similar A := by
  refine ⟨⟨Equiv.prodUnique A.V Unit, ?_⟩⟩
  rintro ⟨x,⟨⟩⟩ ⟨y,⟨⟩⟩
  exact SimpleGraph.boxProd_adj_left.symm

theorem unit_box (A : Factor) : (unit.box A).Similar A :=
  (box_comm unit A).trans (box_unit A)

theorem chain_singleton (A : Factor) : (chain [A]).Similar A :=
  box_unit A

theorem chain_append (L M : List Factor) :
    (chain (L ++ M)).Similar ((chain L).box (chain M)) := by
  induction L with
  | nil => exact (unit_box (chain M)).symm
  | cons A L ih =>
    exact ((Similar.refl A).box ih).trans (box_assoc A (chain L) (chain M)).symm

/-- Permuting the factors gives an isomorphic graph. -/
theorem chain_perm {L M : List Factor} (h : L.Perm M) : (chain L).Similar (chain M) := by
  induction h with
  | nil => exact Similar.refl _
  | cons A _ ih => exact (Similar.refl A).box ih
  | swap A B L =>
    exact ((box_assoc B A (chain L)).symm.trans
      ((box_comm B A).box (Similar.refl _))).trans (box_assoc A B _)
  | trans _ _ ih ih' => exact ih.trans ih'

end ACPD.Mixed.Factor
