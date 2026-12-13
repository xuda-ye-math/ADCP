import Power.Foundation.Update
import General.Powers.LiftLaw

/-!
# Realizing a finite policy on a Cartesian power

The combined phase is the sum of the recolored phases. A move in a single
block changes that sum by its nonzero phase increment. At the destination,
the old table gives the correct label unless that block is queried there.
Averaging over a uniform shift pays exactly the query penalty in the supply.
-/

noncomputable section
namespace ACPD.General.Labels
open Finset Filter Blocks
open Power (Vec)
open scoped Classical BigOperators

variable {V F J X : Type} {b L r : ℕ} [Field F] [DecidableEq F] [Fintype F]
  [Fintype J] [DecidableEq J]

section Realization

variable (D : Labels V F b L) (G : SimpleGraph V) (m : Moves F J X L)
  (pol : Policy F J X L r) (π : J → Code F L) (ξ : X) (z : J → Vec V b)

def state : X :=
  m.shift (fun j => (D.recolor (π j)).phase (z j))
    (fun j => (D.recolor (π j)).label (z j)) ξ

def table : Mask J F L := fun j => D.offers G (π j) (z j)

def expand : Labels V F (Fintype.card J * b) r where
  phase x := ∑ j, (D.recolor (π j)).phase (split J b x j)
  label x := pol.color (D.state m π ξ (split J b x)) (D.table G π (split J b x))

omit [Fintype F] [DecidableEq F] in
lemma change_block {j : J} {c : Token F L} {y : Vec V b}
    (hp : (D.recolor (π j)).phase y = (D.recolor (π j)).phase (z j) + (c.1 : F))
    (hl : (D.recolor (π j)).label y - (D.recolor (π j)).label (z j) = c.2) :
    (∑ i, (D.recolor (π i)).phase (Function.update z j y i)) =
        (∑ i, (D.recolor (π i)).phase (z i)) + (c.1 : F) ∧
      D.state m π ξ (Function.update z j y) = m.act j c (D.state m π ξ z) := by
  have h₁ : (fun k => (D.recolor (π k)).phase (Function.update z j y k)) =
      Function.update (fun k => (D.recolor (π k)).phase (z k)) j
        ((D.recolor (π j)).phase (z j) + (c.1 : F)) := by
    funext k
    by_cases hk : k = j <;> simp [hk, hp]
  have h₂ : (fun k => (D.recolor (π k)).label (Function.update z j y k)) =
      Function.update (fun k => (D.recolor (π k)).label (z k)) j
        ((D.recolor (π j)).label y) := by
    funext k
    by_cases hk : k = j <;> simp [hk]
  constructor
  · rw [h₁, sum_update_of_mem (mem_univ j),
      ← univ.sum_erase_add (fun k => (D.recolor (π k)).phase (z k)) (mem_univ j),
      sdiff_singleton_eq_erase]
    abel
  · unfold state
    rw [h₁, h₂, m.spec, hl]

lemma mem_expand (j : J) (c : Token F L) (hc : c ∈ D.table G π z j)
    (hj : j ∉ pol.query (m.act j c (D.state m π ξ z))) :
    (c.1, pol.color (m.act j c (D.state m π ξ z)) (D.table G π z)) ∈
      (D.expand G m pol π ξ).seen G ((split J b).symm z) := by
  obtain ⟨y, hy, hp, hl⟩ := D.realize_offer G (π j) (z j) hc
  obtain ⟨hphase, hstate⟩ := D.change_block m π ξ z (c := c) hp hl
  refine (mem_seen _ _).mpr ⟨_, Power.Lift.adj_update z hy, ?_, ?_⟩
  · simpa only [expand, Equiv.apply_symm_apply] using hphase
  · simp only [expand, Equiv.apply_symm_apply, hstate]
    refine pol.localize _ _ _ fun k hk => ?_
    have hkj : k ≠ j := fun h => hj (h ▸ hk)
    simp [table, hkj]

omit [Fintype F] [DecidableEq F] in
private lemma mem_outcomes {x : X} {B : Mask J F L} {a : Token F r}
    (ha : a ∈ outcomes m pol x B) :
    ∃ j c, c ∈ B j ∧ (c.1, pol.color (m.act j c x) B) = a := by
  obtain ⟨j, _, hv⟩ := mem_biUnion.mp ha
  exact ⟨j, mem_image.mp hv⟩

/-- A lost outcome is charged to an action whose destination reads the moving block. -/
theorem outcomes_le :
    (outcomes m pol (D.state m π ξ z) (D.table G π z)).card ≤
      ((D.expand G m pol π ξ).seen G ((split J b).symm z)).card +
        exceptions m pol (D.state m π ξ z) := by
  let s := D.state m π ξ z
  let bad := univ.filter fun a : J × Token F L => a.1 ∈ pol.query (m.act a.1 a.2 s)
  let out := fun a : J × Token F L => (a.2.1, pol.color (m.act a.1 a.2 s) (D.table G π z))
  have hbad : bad.card = exceptions m pol s := by
    simp only [bad, card_filter, Fintype.sum_prod_type, exceptions]
  have hsub : outcomes m pol s (D.table G π z) ⊆
      (D.expand G m pol π ξ).seen G ((split J b).symm z) ∪ bad.image out := by
    intro a ha
    obtain ⟨j, c, hc, rfl⟩ := mem_outcomes m pol ha
    by_cases hj : j ∈ pol.query (m.act j c s)
    · have ha : (j, c) ∈ bad := mem_filter.mpr ⟨mem_univ _, hj⟩
      exact mem_union_right _ (mem_image_of_mem out ha)
    · exact mem_union_left _ (D.mem_expand G m pol π ξ z j c hc hj)
  exact (card_le_card hsub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left (card_image_le.trans hbad.le) _))

end Realization

section Averaging

variable [Fintype X] (m : Moves F J X L) (pol : Policy F J X L r)

variable [Fintype V] (D : Labels V F b L) (G : SimpleGraph V)

/-- The independent block inputs and codes determine the table. Conditional on them
the shifted state is uniform. -/
theorem expect_state_table (g : X → Mask J F L → ℝ) :
    (𝔼 a : (J → Code F L) × X, 𝔼 z : J → Vec V b,
      g (D.state m a.1 a.2 z) (D.table G a.1 z)) =
    𝔼 s : J → Vec V b × Code F L, 𝔼 x : X, g x (fun j => D.block G (s j)) := by
  rw [expect_comm]
  calc
    _ = 𝔼 z : J → Vec V b, 𝔼 π : J → Code F L, 𝔼 x : X, g x (D.table G π z) := by
      refine expect_congr rfl fun z _ => ?_
      rw [← univ_product_univ, expect_product]
      refine expect_congr rfl fun π _ => ?_
      exact Fintype.expect_equiv
        (m.shift (fun j => (D.recolor (π j)).phase (z j))
          (fun j => (D.recolor (π j)).label (z j))) _ _ (fun _ => rfl)
    _ = _ := by
      rw [← expect_product', univ_product_univ]
      exact Fintype.expect_equiv
        (Equiv.arrowProdEquivProdArrow J (fun _ => Vec V b) (fun _ => Code F L)).symm _ _
        (fun _ => rfl)

/-- Choose a single deterministic code and shift for all vertices of the new power. -/
theorem pick_seed [Nonempty V] [Nonempty X] :
    ∃ (π : J → Code F L) (ξ : X),
      expected m pol (D.block G) - capacity F L * queryCost pol ≤
        (D.expand G m pol π ξ).weight G := by
  let g := fun (x : X) (T : Mask J F L) => ((outcomes m pol x T).card : ℝ) - exceptions m pol x
  have havg : expected m pol (D.block G) - capacity F L * queryCost pol ≤
      𝔼 a : (J → Code F L) × X, (D.expand G m pol a.1 a.2).weight G := by
    calc
      _ = 𝔼 a : (J → Code F L) × X, 𝔼 z : J → Vec V b,
          g (D.state m a.1 a.2 z) (D.table G a.1 z) := by
        rw [expect_state_table]
        simp only [g, expect_sub_distrib, exceptions_mean, Fintype.expect_const, expected]
      _ ≤ _ := by
        refine expect_le_expect fun a _ => ?_
        let E := D.expand G m pol a.1 a.2
        have hsplit : E.weight G =
            𝔼 z : J → Vec V b, ((E.seen G ((split J b).symm z)).card : ℝ) :=
          (Fintype.expect_equiv (split J b).symm _ _ (fun _ => rfl)).symm
        rw [hsplit]
        refine expect_le_expect fun z _ => ?_
        apply sub_le_iff_le_add.mpr
        exact_mod_cast D.outcomes_le G m pol a.1 a.2 z
  obtain ⟨⟨π, ξ⟩, _, h⟩ := exists_le_of_le_expect univ_nonempty havg
  exact ⟨π, ξ, h⟩

end Averaging

variable [Fintype V]

/-- The two estimates on an expanded labeling. Only the last expansion needs
to work for all sufficiently large exponents. -/
def Step (F : Type) [Field F] [Fintype F] [DecidableEq F] (G : SimpleGraph V) (C : ℝ) : Prop :=
  ∀ m : ℕ, 3 ≤ m → (∃ l : ℕ, m = Fintype.card F ^ l) →
    ∀ {b L : ℕ}, 0 < L → ∀ D : Labels V F b L,
    0 < D.weight G → D.weight G < capacity F L →
    ∀ᶠ k : ℕ in atTop, ∃ r : ℕ, 0 < r ∧ ∃ E : Labels V F (b * Fintype.card F ^ k) r,
      (r : ℝ) ≤ 1 / (1 + (1 - D.weight G / capacity F L) / ((m : ℝ) - 1)) *
        ((Fintype.card F ^ k : ℕ) * (L : ℝ)) ∧
      ((Fintype.card F ^ k : ℕ) : ℝ) * (D.weight G - C / ((m : ℝ) - 1)^2 * capacity F L) ≤
        E.weight G

theorem step_of_supply [Nonempty V] (G : SimpleGraph V) (hs : Supply F) :
    ∃ C : ℝ, 0 < C ∧ Step F G C := by
  obtain ⟨C, hC, hs⟩ := hs
  refine ⟨C, hC, fun m hm hp b L hq D hu ht => ?_⟩
  let _ : NeZero L := ⟨hq.ne'⟩
  have hcap := capacity_pos F hq
  filter_upwards [hs m hm hp L hq _ (D.block G) _ (div_pos hu hcap)
    ((div_lt_one hcap).mpr ht) (D.block_law G)] with k hk
  obtain ⟨J, X, iJ, dJ, iX, nX, hJ, a, r, hr, pol, hr', hcost⟩ := hk
  obtain ⟨π, ξ, hseed⟩ := D.pick_seed a pol G
  rw [← hJ, Nat.mul_comm b]
  refine ⟨r, hr, D.expand G a pol π ξ, hr', ?_⟩
  have he : D.weight G / capacity F L * (Fintype.card J * capacity F L) =
      Fintype.card J * D.weight G := by
    rw [mul_comm (Fintype.card J : ℝ), ← mul_assoc, div_mul_cancel₀ _ hcap.ne', mul_comm]
  unfold capacity at he hseed hcost ⊢
  linarith only [he, hcost, hseed]

end ACPD.General.Labels
