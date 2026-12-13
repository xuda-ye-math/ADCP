import General.Probability.Spread

/-! # Conditional degree estimates from tests with bounded overlap -/

noncomputable section
namespace ADCP.General.Tests
open Finset
open scoped Classical BigOperators

variable {I J X U A B C : Type}
variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype A] [Nonempty A]
  [Fintype B] [Nonempty B] [Fintype C] [Nonempty C]
  {a : A → Prop} {b : B → Prop} {c : J → U → C → Prop}

theorem expect_count_sq (T : Finset X) (e : X → Tests I J U) (μ D : ℝ) {d : ℕ}
    (hmean : ∀ i ∈ T, (𝔼 s, ind ((e i).holds a b c s)) = μ)
    (hs : sparse T e d) :
    (𝔼 s, (((T.filter fun i => (e i).holds a b c s).card : ℝ) - D) ^ 2) ≤
      T.card * (↑(d*d+d*d+d*d) : ℝ) + ((T.card : ℝ) * μ - D) ^ 2 := by
  let q := d*d+d*d+d*d
  have hsize := fun i (hi : i ∈ T) => sparse_bound hs hi
  let f (s : Sample I J A B C) (i : X) : ℝ := ind ((e i).holds a b c s)
  have he (i : X) (hi : i ∈ T) : (𝔼 s, f s i) = μ := hmean i hi
  have hp (i : X) (hi : i ∈ T) (j : X) (hj : j ∈ T) :
      (𝔼 s, f s i * f s j) ≤ μ ^ 2 + if ¬(e i).separate (e j) then 1 else 0 := by
    by_cases h : ¬(e i).separate (e j)
    · rw [ite_eq_left h]
      refine expect_le univ_nonempty fun s _ => ?_
      have hm := mul_le_mul (ind_le ((e i).holds a b c s)) (ind_le ((e j).holds a b c s))
        (ind_nonneg _) zero_le_one
      exact hm.trans (by nlinarith [sq_nonneg μ])
    · rw [ite_eq_right h]
      exact le_of_eq ((independent (not_not.mp h) a b c).trans (by rw [hmean i hi, hmean j hj, sq, add_zero]))
  let X (s : Sample I J A B C) := ∑ i ∈ T, f s i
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
  have hex (s : Sample I J A B C) :
      (((T.filter fun i => (e i).holds a b c s).card : ℝ) - D) ^ 2 =
        X s ^ 2 - X s * (2 * D) + D ^ 2 := by
    simp only [X, f, ind, sum_boole]
    ring
  simp_rw [hex]
  rw [expect_add_distrib, expect_sub_distrib, ← expect_mul, hX, Fintype.expect_const]
  linarith

def costFactor (m d : ℕ) : ℝ :=
  2 * ((m:ℝ) * (↑(d*d+d*d+d*d) : ℝ) + (2*(d:ℝ))^2) + 2 * (d:ℝ)^2

theorem costBound [Fintype X] [DecidableEq X]
    (gate : Sample I J A B C → Prop) (obs : Sample I J A B C → X → Prop)
    [∀ s, Decidable (gate s)] [∀ s i, Decidable (obs s i)]
    (S T : Finset X) (e : X → Tests I J U) (a : A → Prop) (b : B → Prop) (c : J → U → C → Prop)
    (m M d : ℕ) (μ D : ℝ) (hM : 0 < M)
    (hμ : 0 ≤ μ) (hμ' : μ ≤ 1)
    (hS : S.card ≤ m*M) (ht : T ⊆ S) (herr : S.card ≤ T.card + d)
    (hD : |(S.card:ℝ) * μ - D| ≤ d)
    (hmem : ∀ s, gate s → ∀ i, obs s i → i ∈ S)
    (hgood : ∀ s, gate s → ∀ i ∈ T, obs s i ↔ (e i).holds a b c s)
    (hmean : ∀ i ∈ T, (𝔼 s, ind ((e i).holds a b c s)) = μ)
    (hs : sparse T e d) :
    (𝔼 s, if gate s then (((univ.filter (obs s)).card : ℝ) - D)^2 else 0) ≤
      costFactor m d * M := by
  let U s := T.filter fun i => (e i).holds a b c s
  have he (s : Sample I J A B C) :
      (if gate s then (((univ.filter (obs s)).card : ℝ) - D)^2 else 0) ≤
        2 * (((U s).card : ℝ) - D)^2 + 2 * (d:ℝ)^2 := by
    split_ifs with h
    · let V := univ.filter (obs s)
      have h₁ : U s ⊆ V := by
        intro i hi
        obtain ⟨ht', hi⟩ := mem_filter.mp hi
        exact mem_filter.mpr ⟨mem_univ _, (hgood s h i ht').mpr hi⟩
      have h₂ : V ⊆ U s ∪ (S \ T) := by
        intro i hi
        have hobs := (mem_filter.mp hi).2
        refine mem_union.mpr ?_
        by_cases hi' : i ∈ T
        · exact Or.inl (mem_filter.mpr ⟨hi', (hgood s h i hi').mp hobs⟩)
        exact Or.inr (mem_sdiff.mpr ⟨hmem s h i hobs, hi'⟩)
      have h₃ : (U s).card ≤ V.card := card_le_card h₁
      have h₄ : V.card ≤ (U s).card + d := by
        refine (card_le_card h₂).trans ((card_union_le _ _).trans ?_)
        rw [card_sdiff_of_subset ht]
        omega
      have h₅ : ((U s).card : ℝ) ≤ V.card := by exact_mod_cast h₃
      have h₆ : (V.card : ℝ) ≤ (U s).card + (d:ℝ) := by exact_mod_cast h₄
      have hsq : ((V.card:ℝ) - (U s).card)^2 ≤ (d:ℝ)^2 :=
        pow_le_pow_left₀ (by linarith) (by linarith) 2
      change ((V.card:ℝ) - D)^2 ≤ _
      nlinarith only [hsq, sq_nonneg ((U s).card - D - ((V.card:ℝ) - (U s).card))]
    · positivity
  have hst : (T.card:ℝ) ≤ S.card := by exact_mod_cast card_le_card ht
  have hst' : (S.card:ℝ) ≤ T.card + (d:ℝ) := by exact_mod_cast herr
  have hdist : |(T.card:ℝ) * μ - D| ≤ 2*(d:ℝ) := by
    obtain ⟨h₁,h₂⟩ := abs_le.mp hD
    have hx := mul_le_mul_of_nonneg_right hst hμ
    have hy := mul_le_mul_of_nonneg_right hst' hμ
    have hz := mul_le_mul_of_nonneg_left hμ' (Nat.cast_nonneg (α := ℝ) d)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hsquare : ((T.card:ℝ) * μ - D)^2 ≤ (2*(d:ℝ))^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hdist 2
  have hM' : 1 ≤ (M:ℝ) := by exact_mod_cast hM
  have htm : (T.card:ℝ) ≤ m * (M:ℝ) := hst.trans (by exact_mod_cast hS)
  refine (expect_le_expect (s := univ) (fun s _ => he s)).trans ?_
  rw [expect_add_distrib, ← mul_expect, Fintype.expect_const]
  have hv := expect_count_sq T e μ D hmean hs
  let γ : ℝ := ↑(d*d+d*d+d*d)
  calc
    _ ≤ 2 * (T.card * γ + ((T.card : ℝ) * μ - D)^2) + 2 * (d:ℝ)^2 :=
      add_le_add_left (mul_le_mul_of_nonneg_left hv (by norm_num)) _
    _ ≤ 2 * ((m * (M:ℝ)) * γ + (2*(d:ℝ))^2) + 2 * (d:ℝ)^2 := by
      have hg : 0 ≤ γ := Nat.cast_nonneg _
      gcongr
    _ ≤ costFactor m d * M := by
      change _ ≤ (2 * (m * γ + (2*(d:ℝ))^2) + 2*(d:ℝ)^2) * M
      nlinarith only [mul_le_mul_of_nonneg_left hM' (sq_nonneg (d:ℝ))]

theorem costFactor_nonneg (m d : ℕ) : 0 ≤ costFactor m d := by
  unfold costFactor
  positivity

end ADCP.General.Tests
