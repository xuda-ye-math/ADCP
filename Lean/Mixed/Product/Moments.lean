import Mixed.Product.Reindex

/-!
# Degree moments of mixed products

A vertex in a box product has degree equal to the sum of the degrees
of its two coordinates. Under the uniform law these summands are
independent, so their variances add.
-/

noncomputable section
namespace ACPD.Mixed.Factor
open Finset
open scoped Classical BigOperators

theorem card_box (A B : Factor) :
    Fintype.card (A.box B).V = Fintype.card A.V * Fintype.card B.V :=
  Fintype.card_prod A.V B.V

theorem card_chain (L : List Factor) :
    Fintype.card (chain L).V = (L.map (fun A => Fintype.card A.V)).prod := by
  induction L with
  | nil => exact Fintype.card_unit
  | cons A L ih => rw [chain, card_box, ih, List.map_cons, List.prod_cons]

theorem deg_eq_degree (A : Factor) (x : A.V) [Fintype (A.G.neighborSet x)] :
    A.deg x = (A.G.degree x : ℝ) := by
  have h : A.neighbors x = A.G.neighborFinset x := by
    ext y
    simp [neighbors]
  rw [deg, h, A.G.card_neighborFinset_eq_degree]

theorem mean_eq_average (A : Factor) : A.mean = ACPD.averageDegree A.G := by
  rw [averageDegree_eq_mean]
  exact expect_congr rfl fun x _ => A.deg_eq_degree x

theorem deg_nonneg (A : Factor) (x : A.V) : 0 ≤ A.deg x :=
  Nat.cast_nonneg _

theorem mean_nonneg (A : Factor) : 0 ≤ A.mean :=
  expect_nonneg fun x _ => A.deg_nonneg x

theorem second_nonneg (A : Factor) : 0 ≤ A.second :=
  expect_nonneg fun x _ => sq_nonneg (A.deg x)

theorem mean_sq_le_second (A : Factor) : A.mean ^ 2 ≤ A.second := by
  simpa only [mean, second, mul_one, one_pow, Fintype.expect_const] using
    expect_mul_sq_le_sq_mul_sq univ A.deg (fun _ => 1)

theorem mean_le_of_deg_le {A : Factor} {D : ℝ} (h : ∀ x, A.deg x ≤ D) : A.mean ≤ D :=
  expect_le univ_nonempty fun x _ => h x

theorem second_le_of_deg_le {A : Factor} {D : ℝ} (h : ∀ x, A.deg x ≤ D) :
    A.second ≤ D * A.mean := by
  rw [mean, mul_expect]
  refine expect_le_expect fun x _ => ?_
  rw [sq]
  exact mul_le_mul_of_nonneg_right (h x) (A.deg_nonneg x)

theorem deg_unit (x : unit.V) : unit.deg x = 0 := by
  have h : unit.neighbors x = ∅ := by
    ext y
    simp [neighbors]
    exact fun h => h
  simp [deg, h]

theorem mean_unit : unit.mean = 0 := by
  simp [mean, deg_unit]

theorem second_unit : unit.second = 0 := by
  simp [second, deg_unit]

theorem deg_box (A B : Factor) (x : A.V × B.V) :
    (A.box B).deg x = A.deg x.1 + B.deg x.2 := by
  let : Fintype ((A.box B).G.neighborSet x) :=
    SimpleGraph.boxProdFintypeNeighborSet (G := A.G) (H := B.G) x
  calc
    _ = ((A.box B).G.degree x : ℝ) := deg_eq_degree (A.box B) x
    _ = ((A.G.degree x.1 + B.G.degree x.2 : ℕ) : ℝ) :=
      congrArg Nat.cast (SimpleGraph.degree_boxProd (G := A.G) (H := B.G) x)
    _ = _ := by rw [Nat.cast_add, deg_eq_degree A, deg_eq_degree B]

theorem mean_box (A B : Factor) : (A.box B).mean = A.mean + B.mean := by
  calc
    _ = (𝔼 x : A.V × B.V, (A.deg x.1 + B.deg x.2)) :=
      expect_congr rfl fun x _ => deg_box A B x
    _ = _ := by
      rw [← univ_product_univ, expect_product]
      simp_rw [expect_add_distrib, Fintype.expect_const]
      rfl

theorem second_box (A B : Factor) :
    (A.box B).second = A.second + B.second + 2 * A.mean * B.mean := by
  change (𝔼 x : A.V × B.V, (A.box B).deg x ^ 2) = _
  rw [← univ_product_univ, expect_product]
  simp_rw [deg_box, add_sq, expect_add_distrib, Fintype.expect_const, ← mul_expect,
    ← expect_mul, ← mul_expect]
  unfold mean second
  ring

theorem mean_chain (L : List Factor) : (chain L).mean = (L.map mean).sum := by
  induction L with
  | nil => exact mean_unit
  | cons A L ih => rw [chain, mean_box, ih, List.map_cons, List.sum_cons]

theorem mean_append (L M : List Factor) :
    (chain (L ++ M)).mean = (chain L).mean + (chain M).mean :=
  (chain_append L M).mean.trans (mean_box _ _)

theorem variance_chain (L : List Factor) :
    (chain L).second - (chain L).mean ^ 2 =
      (L.map fun A => A.second - A.mean ^ 2).sum := by
  induction L with
  | nil => simp [chain, mean_unit, second_unit]
  | cons A L ih =>
    rw [chain, second_box, mean_box, List.map_cons, List.sum_cons, ← ih]
    ring

/-- Sum of second moments before taking the product. -/
def energy (L : List Factor) : ℝ := (L.map second).sum

theorem energy_nonneg (L : List Factor) : 0 ≤ energy L := by
  refine List.sum_nonneg ?_
  intro a ha
  obtain ⟨A, _, rfl⟩ := List.mem_map.mp ha
  exact A.second_nonneg

theorem energy_sublist {L M : List Factor} (h : L.Sublist M) : energy L ≤ energy M := by
  refine (h.map second).sum_le_sum ?_
  intro a ha
  obtain ⟨A, _, rfl⟩ := List.mem_map.mp ha
  exact A.second_nonneg

theorem second_le_energy {A : Factor} {L : List Factor} (h : A ∈ L) : A.second ≤ energy L := by
  simpa [energy] using energy_sublist (List.singleton_sublist.mpr h)

theorem second_chain_le (L : List Factor) :
    (chain L).second ≤ (chain L).mean ^ 2 + (L.map second).sum := by
  rw [add_comm, ← sub_le_iff_le_add, variance_chain]
  exact List.sum_le_sum fun A _ => sub_le_self _ (sq_nonneg A.mean)

theorem energy_le_of_deg_le {L : List Factor} {D : ℝ}
    (h : ∀ A ∈ L, ∀ x, A.deg x ≤ D) :
    energy L ≤ D * (chain L).mean := by
  rw [mean_chain, ← List.sum_map_mul_left]
  exact List.sum_le_sum fun A hA => second_le_of_deg_le (h A hA)

variable {I : Type} [Fintype I] [DecidableEq I]

theorem card_bundle (A : I → Factor) :
    Fintype.card (bundle A).V = ∏ i, Fintype.card (A i).V := by
  rw [(bundle_familyList A).card, card_chain, prod_familyList]

theorem mean_bundle (A : I → Factor) : (bundle A).mean = ∑ i, (A i).mean := by
  rw [(bundle_familyList A).mean, mean_chain, sum_familyList]

theorem second_bundle_le (A : I → Factor) :
    (bundle A).second ≤ (bundle A).mean ^ 2 + ∑ i, (A i).second := by
  rw [(bundle_familyList A).second, (bundle_familyList A).mean, ← sum_familyList A second]
  exact second_chain_le _

end ACPD.Mixed.Factor
