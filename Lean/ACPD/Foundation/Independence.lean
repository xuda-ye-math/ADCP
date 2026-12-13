import ACPD.Foundation.Blocks

/-!
# Finite second moments for tests of independent blocks

Two tests of a uniform array are independent if they read disjoint
coordinates. For a sum of indicator variables we allow arbitrary dependence
inside groups of size at most `q`. The variance is at most `q` times the
number of summands.
-/

noncomputable section
open Finset
open scoped Classical BigOperators

namespace ACPD.Palette

variable {J A I G : Type} [Fintype J] [DecidableEq J] [Fintype A] [Nonempty A]

/-- A statistic is determined by the entries in the specified coordinates. -/
def reads (D : Finset J) (f : (J → A) → ℝ) : Prop :=
  ∀ s t, (∀ j ∈ D, s j = t j) → f s = f t

/-- Exchange all coordinates outside D between two independent arrays. -/
private def exchange (D : Finset J) : Equiv.Perm ((J → A) × (J → A)) where
  toFun p := (fun j => if j ∈ D then p.1 j else p.2 j,
              fun j => if j ∈ D then p.2 j else p.1 j)
  invFun p := (fun j => if j ∈ D then p.1 j else p.2 j,
               fun j => if j ∈ D then p.2 j else p.1 j)
  left_inv p := by
    apply Prod.ext <;> funext j <;> by_cases h : j ∈ D <;> simp [h]
  right_inv p := by
    apply Prod.ext <;> funext j <;> by_cases h : j ∈ D <;> simp [h]

theorem expect_mul_of_disjoint {D E : Finset J} {f g : (J → A) → ℝ}
    (hf : reads D f) (hg : reads E g) (hd : Disjoint D E) :
    (𝔼 s, f s * g s) = (𝔼 s, f s) * (𝔼 s, g s) := by
  calc
    _ = 𝔼 p : (J → A) × (J → A), f p.1 * g p.1 := by
      rw [← univ_product_univ, expect_product]
      simp
    _ = 𝔼 p : (J → A) × (J → A), f p.1 * g p.2 := by
      refine Fintype.expect_equiv (exchange D) _ _ fun p => ?_
      have h1 := hf p.1 (exchange D p).1 (by
        intro j hj
        simp [exchange, hj])
      have h2 := hg p.1 (exchange D p).2 (by
        intro j hj
        have hnj : j ∉ D := disjoint_right.mp hd hj
        simp [exchange, hnj])
      exact congrArg₂ (· * ·) h1 h2
    _ = _ := by
      rw [← univ_product_univ, expect_product, expect_mul]
      simp_rw [mul_expect]

/-- The product rule also applies when only a subset of the blocks is used. -/
theorem expect_prod_blocks (D : Finset I) (key : I → J) (g : I → A → ℝ)
    (hinj : Set.InjOn key D) :
    (𝔼 s : J → A, ∏ i ∈ D, g i (s (key i))) = ∏ i ∈ D, 𝔼 a : A, g i a := by
  induction D using Finset.induction_on with
  | empty => simp
  | @insert i D hi ih =>
    have hd : Disjoint ({key i} : Finset J) (D.image key) := by
      rw [disjoint_singleton_left]
      intro h
      obtain ⟨j,hj,he⟩ := mem_image.mp h
      have hji := hinj (mem_insert_of_mem hj) (mem_insert_self _ _) he
      exact hi (hji ▸ hj)
    have h1 : reads {key i} (fun s : J → A => g i (s (key i))) :=
      fun _ _ h => congrArg _ (h _ (mem_singleton_self _))
    have h2 : reads (D.image key) (fun s : J → A => ∏ j ∈ D, g j (s (key j))) := by
      intro s t h
      exact prod_congr rfl fun j hj => congrArg _ (h _ (mem_image_of_mem _ hj))
    simp_rw [prod_insert hi]
    rw [expect_mul_of_disjoint h1 h2 hd, Blocks.expect_eval J (key i) (g i),
      ih (hinj.mono (by intro j hj; exact mem_insert_of_mem hj))]

/-- Number of successful tests grouped by their possibly shared random
coordinates. The second term is the squared distance from the target to the
mean, which allows a rounded target. -/
theorem expect_count_sq_le [DecidableEq G]
    (T : Finset I) (event : I → (J → A) → Prop) [∀ i s, Decidable (event i s)]
    (group : I → G) (keys : I → Finset J) (q : ℕ) (μ D : ℝ)
    (hmean : ∀ i ∈ T, (𝔼 s, if event i s then (1 : ℝ) else 0) = μ)
    (hreads : ∀ i ∈ T, ∀ s t, (∀ j ∈ keys i, s j = t j) → (event i s ↔ event i t))
    (hsep : ∀ i ∈ T, ∀ j ∈ T, group i ≠ group j → Disjoint (keys i) (keys j))
    (hsize : ∀ i ∈ T, (T.filter fun j => group j = group i).card ≤ q) :
    (𝔼 s, (((T.filter fun i => event i s).card : ℝ) - D) ^ 2) ≤
      T.card * (q : ℝ) + ((T.card : ℝ) * μ - D) ^ 2 := by
  let f (s : J → A) (i : I) : ℝ := if event i s then 1 else 0
  have he (i : I) (hi : i ∈ T) : (𝔼 s, f s i) = μ := hmean i hi
  have hr (i : I) (hi : i ∈ T) : reads (keys i) (fun s => f s i) := by
    intro s t h
    simp only [f, hreads i hi s t h]
  have hp (i : I) (hi : i ∈ T) (j : I) (hj : j ∈ T) :
      (𝔼 s, f s i * f s j) ≤ μ ^ 2 + if group j = group i then 1 else 0 := by
    by_cases h : group j = group i
    · rw [ite_eq_left h]
      refine expect_le univ_nonempty fun s _ => ?_
      by_cases h1 : event i s <;> by_cases h2 : event j s <;>
        simp [f, h1, h2] <;> nlinarith [sq_nonneg μ]
    · rw [ite_eq_right h, expect_mul_of_disjoint (hr i hi) (hr j hj) (hsep i hi j hj (Ne.symm h)),
        he i hi, he j hj, sq, add_zero]
  let X (s : J → A) := ∑ i ∈ T, f s i
  have hX : (𝔼 s, X s) = T.card * μ := by
    unfold X
    rw [expect_sum_comm, sum_congr rfl he, sum_const, nsmul_eq_mul]
  have hX2 : (𝔼 s, X s ^ 2) ≤ T.card * ((T.card : ℝ) * μ ^ 2 + q) := by
    calc
      _ = ∑ i ∈ T, ∑ j ∈ T, 𝔼 s, f s i * f s j := by
        simp_rw [X, sq, sum_mul_sum, expect_sum_comm]
      _ ≤ ∑ i ∈ T, ((T.card : ℝ) * μ ^ 2 + q) := by
        refine sum_le_sum fun i hi => (sum_le_sum (hp i hi)).trans ?_
        rw [sum_add_distrib, sum_const, nsmul_eq_mul, sum_boole]
        exact add_le_add_right (Nat.cast_le.mpr (hsize i hi)) _
      _ = _ := by rw [sum_const, nsmul_eq_mul]
  have hex (s : J → A) :
      (((T.filter fun i => event i s).card : ℝ) - D) ^ 2 =
        X s ^ 2 - X s * (2 * D) + D ^ 2 := by
    simp only [X, f, sum_boole]
    ring
  simp_rw [hex]
  rw [expect_add_distrib, expect_sub_distrib, ← expect_mul, hX, Fintype.expect_const]
  linarith

end ACPD.Palette
