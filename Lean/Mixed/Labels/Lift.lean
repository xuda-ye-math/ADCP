import Mixed.Labels.LabelLaw
import General.Actions.Cost

/-!
# Applying one finite policy to different graph factors

A row sample splits into a vertex and an auxiliary seed. The resulting
table depends on each vertex only through its own row. Thus when moving
in one coordinate, the rule can reuse the source table unless the destination
queries that row. Averaging over the independent shift pays the query penalty.
-/

noncomputable section
namespace ACPD.Mixed
open Finset General
open General.Labels (capacity exceptions exceptions_mean)
open scoped Classical BigOperators

namespace RowLaw

variable {F J A X : Type} [Field F] [Fintype J] [DecidableEq J] {L L' : ℕ}
    {B : J → Factor}

variable (M : RowLaw B F L A) (m : Moves F J X L) (π : Policy F J X L L')

section Realization

variable (s : ∀ j, M.Seed j) (ω : X) (z : ∀ j, (B j).V)

def state : X :=
  m.shift (fun j => (M.lab j (s j)).phase (z j)) (fun j => (M.lab j (s j)).label (z j)) ω

def table : Mask J F L := fun j => M.allowed j ((M.decode j).symm (z j, s j))

def expand : Label (Factor.bundle B) F L' where
  phase x := ∑ j, (M.lab j (s j)).phase (x j)
  label x := π.color (M.state m s ω x) (M.table s x)

/-- A permitted action changes one coordinate, so its effect on the state
is exactly the prescribed move. -/
lemma change_block {j : J} {c : Token F L} {y : (B j).V}
    (hp : (M.lab j (s j)).phase y = (M.lab j (s j)).phase (z j) + (c.1 : F))
    (hl : (M.lab j (s j)).label y - (M.lab j (s j)).label (z j) = c.2) :
    (∑ i, (M.lab i (s i)).phase (Function.update z j y i)) =
        (∑ i, (M.lab i (s i)).phase (z i)) + (c.1 : F) ∧
      M.state m s ω (Function.update z j y) = m.act j c (M.state m s ω z) := by
  have h₁ := funext (Function.apply_update (β := fun _ => F)
    (fun k => (M.lab k (s k)).phase) z j y)
  have h₂ := funext (Function.apply_update (β := fun _ => Fin L)
    (fun k => (M.lab k (s k)).label) z j y)
  rw [hp] at h₁
  constructor
  · rw [h₁, sum_update_of_mem (mem_univ j),
      ← univ.sum_erase_add (fun k => (M.lab k (s k)).phase (z k)) (mem_univ j),
      sdiff_singleton_eq_erase]
    abel
  · unfold state
    rw [h₁, h₂, m.spec, hl]

private lemma mem_outcomes {x : X} {T : Mask J F L} {a : Token F L'}
    (ha : a ∈ outcomes m π x T) :
    ∃ j c, c ∈ T j ∧ (c.1, π.color (m.act j c x) T) = a := by
  obtain ⟨j, _, hj⟩ := mem_biUnion.mp ha
  exact ⟨j, mem_image.mp hj⟩

variable [Fintype F] [DecidableEq F]

lemma mem_expand (j : J) (c : Token F L) (hc : c ∈ M.table s z j)
    (hj : j ∉ π.query (m.act j c (M.state m s ω z))) :
    (c.1, π.color (m.act j c (M.state m s ω z)) (M.table s z)) ∈
      (M.expand m π s ω).seen z := by
  have h := M.realizes j ((M.decode j).symm (z j, s j)) c hc
  rw [Equiv.apply_symm_apply] at h
  obtain ⟨y, hy, hp, hl⟩ := h
  obtain ⟨hphase, hstate⟩ := M.change_block m s ω z (c := c) hp hl
  refine (Label.mem_seen _).mpr ⟨Function.update z j y, ?_, hphase, ?_⟩
  · refine ⟨j, ?_, fun i hi => (Function.update_of_ne hi _ _).symm⟩
    simpa only [Function.update_self] using hy
  · simp only [expand, hstate]
    refine π.localize _ _ _ fun k hk => ?_
    have hkj : k ≠ j := fun h => hj (h ▸ hk)
    simp [table, hkj]

/-- Charge every lost outcome to a query at the translated state (Section 4.5, Lemma 13). -/
theorem outcomes_le :
    (outcomes m π (M.state m s ω z) (M.table s z)).card ≤
      ((M.expand m π s ω).seen z).card + exceptions m π (M.state m s ω z) := by
  let x := M.state m s ω z
  let bad := univ.filter fun a : J × Token F L => a.1 ∈ π.query (m.act a.1 a.2 x)
  let out := fun a : J × Token F L => (a.2.1, π.color (m.act a.1 a.2 x) (M.table s z))
  have hbad : bad.card = exceptions m π x := by
    simp only [bad, card_filter, Fintype.sum_prod_type, exceptions]
  have hsub : outcomes m π x (M.table s z) ⊆ (M.expand m π s ω).seen z ∪ bad.image out := by
    intro a ha
    obtain ⟨j, c, hc, rfl⟩ := mem_outcomes m π ha
    by_cases h : j ∈ π.query (m.act j c x)
    · have ha : (j, c) ∈ bad := mem_filter.mpr ⟨mem_univ _, h⟩
      exact mem_union_right _ (mem_image_of_mem out ha)
    · exact mem_union_left _ (M.mem_expand m π s ω z j c hc h)
  exact (card_le_card hsub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left (card_image_le.trans hbad.le) _))

end Realization

section Averaging

variable [Fintype A] [Fintype X]

/-- Averaging over vertices and separate row seeds restores the independent
sample in every row. Conditional on these data the shift gives a uniform state. -/
theorem expect_state_table (g : X → Mask J F L → ℝ) :
    (𝔼 a : (∀ j, M.Seed j) × X, 𝔼 z : ∀ j, (B j).V,
      g (M.state m a.1 a.2 z) (M.table a.1 z)) =
    𝔼 t : J → A, 𝔼 x : X, g x (fun j => M.allowed j (t j)) := by
  rw [expect_comm]
  calc
    _ = 𝔼 z : ∀ j, (B j).V, 𝔼 s : ∀ j, M.Seed j, 𝔼 x : X, g x (M.table s z) := by
      refine expect_congr rfl fun z _ => ?_
      rw [← univ_product_univ, expect_product]
      refine expect_congr rfl fun s _ => ?_
      exact Fintype.expect_equiv
        (m.shift (fun j => (M.lab j (s j)).phase (z j)) (fun j => (M.lab j (s j)).label (z j)))
        _ _ (fun _ => rfl)
    _ = _ := by
      rw [← expect_product', univ_product_univ]
      exact Fintype.expect_equiv
        ((Equiv.arrowProdEquivProdArrow J (fun j => (B j).V) M.Seed).symm.trans
          (Equiv.piCongrRight fun j => (M.decode j).symm)) _ _ (fun _ => rfl)

variable [Nonempty A] [Nonempty X] [Fintype F] [DecidableEq F]

/-- Fix all auxiliary choices once for every vertex of the product. -/
theorem pick_seed : HasLabel (Factor.bundle B) F L'
    (envMean m π M.allowed - capacity F L * queryCost π) := by
  let g := fun (x : X) (T : Mask J F L) => ((outcomes m π x T).card : ℝ) - exceptions m π x
  have havg : envMean m π M.allowed - capacity F L * queryCost π ≤
      𝔼 a : (∀ j, M.Seed j) × X, (M.expand m π a.1 a.2).weight := by
    calc
      _ = 𝔼 a : (∀ j, M.Seed j) × X, 𝔼 z : ∀ j, (B j).V,
          g (M.state m a.1 a.2 z) (M.table a.1 z) := by
        rw [expect_state_table]
        simp only [g, expect_sub_distrib, exceptions_mean, Fintype.expect_const, envMean]
      _ ≤ _ := by
        refine expect_le_expect fun a _ => expect_le_expect fun z _ => ?_
        apply sub_le_iff_le_add.mpr
        exact_mod_cast M.outcomes_le m π a.1 a.2 z
  obtain ⟨a, _, h⟩ := exists_le_of_le_expect univ_nonempty havg
  exact ⟨M.expand m π a.1 a.2, h⟩

end Averaging
end RowLaw

/-- A finite policy for a common rational rate lifts to the Cartesian
product of arbitrary factors attaining at least that rate (Section 4.5, Lemma 14). -/
theorem lift_ready {J : Type} [Fintype J] [DecidableEq J]
    {F : Type} [Field F] [Fintype F] [DecidableEq F] {L J' : ℕ} [NeZero L] {τ c : ℝ}
    (hs : Ready F J J' τ c) (ht : RationalRate τ) (B : J → Factor)
    (hB : ∀ j, HasLabel (B j) F L (τ * (Fintype.card Fˣ * (L : ℝ)))) :
    HasLabel (Factor.bundle B) F (J'*L)
      ((τ-c) * (Fintype.card J * (Fintype.card Fˣ * (L : ℝ)))) := by
  obtain ⟨A, iA, nA, M, hM⟩ := exists_row_law ht B hB
  obtain ⟨X, iX, nX, m, π, hcost⟩ := hs M.allowed hM
  apply (M.pick_seed m π).mono
  unfold capacity
  linarith only [hcost]

end ACPD.Mixed
