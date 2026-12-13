import ADCP.Foundation.Independence
import ADCP.Binary.Palette

/-!
# Counts of simultaneous block tests

An allowed action uses one entry of one block. Its complement has probability
`1 - τ`. We count successes in families of tests where all the blocks in a
single test are distinct, and tests with different group coordinates read
disjoint sets of blocks.
-/

noncomputable section
open Cone Finset
open scoped BigOperators Classical

namespace ADCP.Palette

variable {K H A : Type} {q : ℕ} {τ : ℝ}

/-- The random entry read by an action, before choosing a cyclic label. -/
def blockKey (e : Act K (H × Fin q)) : K × K × H := (e.row, e.u, e.v.1)

/-- The labels passing all the specified tests in a fixed table. -/
def passing (T : Finset (H × Fin q)) (D : Finset K)
    (p : H × Fin q → K → Act K (H × Fin q)) (B : Act K (H × Fin q) → Bool) :=
  T.filter fun w => ∀ i ∈ D, B (p w i) = true

variable [Fintype K] [DecidableEq K] [Fintype H] [DecidableEq H]
  [Fintype A] [Nonempty A]

omit [Fintype K] [DecidableEq K] [Fintype H] [DecidableEq H] in
theorem expect_forbidden (P : A → Finset (Fin q))
    (hP : ∀ c : Fin q, (𝔼 a : A, if c ∈ P a then (1 : ℝ) else 0) = τ)
    (c : Fin q) :
    (𝔼 a : A, if c ∉ P a then (1 : ℝ) else 0) = 1 - τ := by
  have h (a : A) : (if c ∉ P a then (1 : ℝ) else 0) =
      1 - if c ∈ P a then (1 : ℝ) else 0 := by
    by_cases hc : c ∈ P a <;> simp [hc]
  simp_rw [h]
  rw [expect_sub_distrib, Fintype.expect_const, hP]

theorem expect_all_blocked (P : A → Finset (Fin q))
    (hP : ∀ c : Fin q, (𝔼 a : A, if c ∈ P a then (1 : ℝ) else 0) = τ)
    (D : Finset K) (p : K → Act K (H × Fin q))
    (hinj : Set.InjOn (fun i => blockKey (p i)) D) :
    (𝔼 s, if ∀ i ∈ D, sampled K H P s (p i) = true then (1 : ℝ) else 0) =
      (1 - τ) ^ D.card := by
  let g (i : K) (a : A) : ℝ := if (p i).v.2 ∉ P a then 1 else 0
  calc
    _ = 𝔼 s : K × K × H → A, ∏ i ∈ D, g i (s (blockKey (p i))) := by
      apply expect_congr rfl
      intro s _
      simp only [g, prod_boole, sampled, blocked, blockKey, decide_eq_true_eq]
      congr 1
    _ = _ := by
      rw [expect_prod_blocks D _ g hinj]
      simp only [g, expect_forbidden P hP, prod_const]

omit [Fintype K] [DecidableEq K] [Fintype H] [Fintype A] [Nonempty A] in
theorem card_fst_group_le (T : Finset (H × Fin q)) (w : H × Fin q) :
    (T.filter fun v => v.1 = w.1).card ≤ q := by
  refine le_trans (b := (univ : Finset (Fin q)).card) ?_ (by simp)
  apply card_le_card_of_injOn Prod.snd (by intro _ _; exact mem_univ _)
  intro a ha b hb he
  exact Prod.ext ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm) he

/-- Second moment of the number of labels passing all their probes. -/
theorem expect_passing_sq_le (P : A → Finset (Fin q))
    (hP : ∀ c : Fin q, (𝔼 a : A, if c ∈ P a then (1 : ℝ) else 0) = τ)
    (T : Finset (H × Fin q)) (D : Finset K)
    (p : H × Fin q → K → Act K (H × Fin q))
    (hinj : ∀ w, Set.InjOn (fun i => blockKey (p w i)) D)
    (hsep : ∀ w v, w.1 ≠ v.1 → ∀ i ∈ D, ∀ j ∈ D,
      blockKey (p w i) ≠ blockKey (p v j)) (d : ℝ) :
    (𝔼 s, (((passing T D p (sampled K H P s)).card : ℝ) - d) ^ 2) ≤
      T.card * (q : ℝ) + ((T.card : ℝ) * (1 - τ) ^ D.card - d) ^ 2 := by
  let keys := fun w => D.image fun i => blockKey (p w i)
  let E (w : H × Fin q) (s : K × K × H → A) := ∀ i ∈ D, sampled K H P s (p w i) = true
  have he (s) : passing T D p (sampled K H P s) = T.filter fun w => E w s := by
    ext w
    simp only [passing, mem_filter, E]
  simp_rw [he]
  refine expect_count_sq_le T E Prod.fst keys q ((1 - τ) ^ D.card) d ?_ ?_ ?_
    (fun w _ => card_fst_group_le T w)
  · intro w _
    simpa only [E] using expect_all_blocked P hP D (p w) (hinj w)
  · intro w _ s t h
    have he (i : K) (hi : i ∈ D) : sampled K H P s (p w i) = sampled K H P t (p w i) := by
      have hi' := h _ (mem_image_of_mem (fun a => blockKey (p w a)) hi)
      change s ((p w i).row, (p w i).u, (p w i).v.1) = t _ at hi'
      simp only [sampled, blocked, hi', blockKey]
    exact ⟨fun hs i hi => (he i hi).symm.trans (hs i hi),
      fun ht i hi => (he i hi).trans (ht i hi)⟩
  · intro w _ v _ h
    rw [disjoint_left]
    intro a ha hb
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    obtain ⟨j,hj,he⟩ := mem_image.mp hb
    exact hsep w v h i hi j hj he.symm

/-- A row contains `mL` actions and has variance at most `mLq`. -/
theorem expect_row_sq_le (P : A → Finset (Fin q))
    (hP : ∀ c : Fin q, (𝔼 a : A, if c ∈ P a then (1 : ℝ) else 0) = τ)
    (i : K) :
    let n := (Fintype.card K : ℝ) * Fintype.card (H × Fin q)
    (𝔼 s, (((Cone.available (sampled K H P s) i).card : ℝ) - τ * n) ^ 2) ≤ n * q := by
  let key (x : K × H × Fin q) := (i, x.1, x.2.1)
  let E (x : K × H × Fin q) (s : K × K × H → A) := x.2.2 ∈ P (s (key x))
  let group (x : K × H × Fin q) := (x.1, x.2.1)
  let n := (Fintype.card K : ℝ) * Fintype.card (H × Fin q)
  have he (s : K × K × H → A) :
      Cone.available (sampled K H P s) i = univ.filter fun x => E x s := by
    ext x
    simp [Cone.available, sampled, blocked, E, key]
  have hc : ((univ : Finset (K × H × Fin q)).card : ℝ) = n := by
    rw [card_univ, Fintype.card_prod, Nat.cast_mul]
  dsimp only
  simp_rw [he]
  refine (expect_count_sq_le univ E group (fun x => {key x}) q τ (τ * n)
    ?_ ?_ ?_ ?_).trans ?_
  · intro x _
    exact (Blocks.expect_eval _ (key x) (fun a => if x.2.2 ∈ P a then (1 : ℝ) else 0)).trans
      (hP x.2.2)
  · intro x _ s t h
    unfold E
    rw [h _ (mem_singleton_self _)]
  · intro x _ y _ h
    simpa [key, group] using h
  · intro x _
    refine le_trans (b := (univ : Finset (Fin q)).card) ?_ (by simp)
    apply card_le_card_of_injOn (fun y => y.2.2) (by intro _ _; exact mem_univ _)
    intro y hy z hz he'
    have h : group y = group z := (mem_filter.mp hy).2.trans (mem_filter.mp hz).2.symm
    exact Prod.ext (congrArg (fun a : K × H => a.1) h)
      (Prod.ext (congrArg (fun a : K × H => a.2) h) he')
  · rw [hc, mul_comm n τ, sub_self, zero_pow (by decide : 2 ≠ 0), add_zero]

end ADCP.Palette
