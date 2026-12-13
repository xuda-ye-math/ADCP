import ADCP.Binary.Degree.Local

/-!
# Second moment of the initial degrees

The total squared error is summed over the vertices present in the random
initial system. For each potential vertex, an unconditional count agrees
with its degree whenever the vertex is present. Dropping the presence
condition gives an upper bound by the second moment of that count. This
avoids conditioning on an event whose probability may be small or zero.
-/

noncomputable section
open Cone Finset
open scoped BigOperators Classical

namespace ADCP.Palette
open ADCP.Geometry

private theorem scaled_rounding_sq_le {a ρ L β : ℝ}
    (hβ : 0 ≤ β) (hβ' : β ≤ 1) (ha : |a - ρ * L| ≤ 1) (n : ℕ) :
    (a * β ^ n - ρ * β ^ n * L) ^ 2 ≤ 1 := by
  rw [show a * β ^ n - ρ * β ^ n * L = (a - ρ * L) * β ^ n by ring,
    sq_le_one_iff_abs_le_one, abs_mul, abs_of_nonneg (pow_nonneg hβ n)]
  exact (mul_le_mul_of_nonneg_right ha (pow_nonneg hβ n)).trans
    (by rw [one_mul]; exact pow_le_one₀ hβ hβ')

variable {K H W A : Type} {q : ℕ} {τ ρ : ℝ}
  [Field K] [Fintype K] [DecidableEq K]

section General
variable [AddCommGroup W] [Fintype W]

/-- Only vertices present in the initial system contribute. -/
def vertexError (S : Finset W) (B : Act K W → Bool) (d : ℝ) (v : V K W) : ℝ :=
  if live S B v then ((startDegree S B v : ℝ) - d) ^ 2 else 0

theorem startError_eq_sum (S : Finset W) (B : Act K W → Bool) (d : ℝ) :
    startError S B d = ∑ v ∈ vertices, vertexError S B d v := by
  rw [startError, Packing.System.err, initial, sum_filter]
  rfl

theorem expect_startError_le_of_vertex [Fintype A]
    (S : Finset W) (B : A → Act K W → Bool) (d c : ℝ)
    (hv : ∀ v ∈ (vertices : Finset (V K W)), (𝔼 s, vertexError S (B s) d v) ≤ c) :
    (𝔼 s, startError S (B s) d) ≤ (vertices : Finset (V K W)).card * c := by
  simp_rw [startError_eq_sum]
  rw [expect_sum_comm]
  simpa only [sum_const, nsmul_eq_mul] using sum_le_sum hv

end General

variable [AddCommGroup H] [Fintype H] [DecidableEq H] [NeZero q]
  [Fintype A] [Nonempty A]

theorem expect_vertexError_le_of_passing (P : A → Finset (Fin q))
    (hP : ∀ c : Fin q, (𝔼 a : A, if c ∈ P a then (1 : ℝ) else 0) = τ)
    (S : Finset (H × Fin q)) (d : ℝ) (x : V K (H × Fin q))
    (T : Finset (H × Fin q)) (D : Finset K) (p : H × Fin q → K → Act K (H × Fin q))
    (hinj : ∀ w, Set.InjOn (fun i => blockKey (p w i)) D)
    (hsep : ∀ w v, w.1 ≠ v.1 → ∀ i ∈ D, ∀ j ∈ D,
      blockKey (p w i) ≠ blockKey (p v j))
    (hdeg : ∀ B, live S B x → startDegree S B x = (passing T D p B).card)
    (hbias : ((T.card : ℝ) * (1 - τ) ^ D.card - d) ^ 2 ≤ 1) :
    (𝔼 s, vertexError S (sampled K H P s) d x) ≤
      (Fintype.card (H × Fin q) : ℝ) * q + 1 := by
  calc
    _ ≤ 𝔼 s, (((passing T D p (sampled K H P s)).card : ℝ) - d) ^ 2 := by
      refine expect_le_expect fun s _ => ?_
      unfold vertexError
      split
      · next h => rw [hdeg _ h]
      · exact sq_nonneg _
    _ ≤ _ := (expect_passing_sq_le P hP T D p hinj hsep d).trans
      (add_le_add (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_univ T))
        (by positivity)) hbias)

theorem expect_vertexError_le (hm : 4 ≤ Fintype.card K)
    (P : A → Finset (Fin q)) (hτ : 0 ≤ τ) (hτ' : τ ≤ 1)
    (hP : ∀ c : Fin q, (𝔼 a : A, if c ∈ P a then (1 : ℝ) else 0) = τ)
    (hρ : 1 - ρ = ρ * (1 - τ)) (S : Finset (H × Fin q))
    (hS : |(S.card : ℝ) - ρ * Fintype.card (H × Fin q)| ≤ 1)
    (x : V K (H × Fin q)) (hx : x ∈ vertices) :
    (𝔼 s, vertexError S (sampled K H P s)
      (ρ * (1 - τ) ^ (Fintype.card K - 2) * Fintype.card (H × Fin q)) x) ≤
      (Fintype.card (H × Fin q) : ℝ) * q + 1 := by
  have hβ : 0 ≤ 1 - τ := by linarith
  have hβ' : 1 - τ ≤ 1 := by linarith
  cases x with
  | inl y =>
    have hy := inl_mem_vertices.mp hx
    refine expect_vertexError_le_of_passing P hP S _ _ S (directions y) (pointTest y)
      (fun w => (pointTest_inj y w).injOn)
      (fun _ _ h i _ j _ => pointTest_sep y h i j)
      (fun _ hl => deg_point_eq_passing hm hy hl) ?_
    rw [card_directions hy]
    exact scaled_rounding_sq_le hβ hβ' hS _
  | inr l =>
    obtain ⟨y,a,w,ha,rfl⟩ := mem_validLines.mp (inr_mem_vertices.mp hx)
    refine expect_vertexError_le_of_passing P hP S _ _ (reserveShifts S y a)
      ((directions y).erase a) (lineTest y a w)
      (fun v => (lineTest_inj y a w v).injOn)
      (fun _ _ h _ hi j _ => lineTest_sep y a w h (mem_erase.mp hi).1 j)
      (fun _ hl => deg_line_eq_passing hm ha hl) ?_
    have hc : ((reserveShifts S y a).card : ℝ) + S.card = Fintype.card (H × Fin q) := by
      exact_mod_cast card_reserveShifts S ha
    have hc' : |((reserveShifts S y a).card : ℝ) -
        (1 - ρ) * Fintype.card (H × Fin q)| ≤ 1 := by
      rw [show ((reserveShifts S y a).card : ℝ) - (1 - ρ) * Fintype.card (H × Fin q) =
        -((S.card : ℝ) - ρ * Fintype.card (H × Fin q)) by linarith, abs_neg]
      exact hS
    have he : ρ * (1 - τ) ^ (Fintype.card K - 2) =
        (1 - ρ) * (1 - τ) ^ (Fintype.card K - 3) := by
      rw [show Fintype.card K - 2 = Fintype.card K - 3 + 1 by omega, pow_succ, hρ]
      ring
    rw [card_other_directions ha, he]
    exact scaled_rounding_sq_le hβ hβ' hc' _

/-- The expected sum of squared degree errors over all initially present
vertices is at most `m(q+1)NL`. Only the one-label marginals of `P` are used. -/
theorem expect_startError_le (hm : 4 ≤ Fintype.card K)
    (P : A → Finset (Fin q)) (hτ : 0 < τ) (hτ' : τ < 1)
    (hP : ∀ c : Fin q, (𝔼 a : A, if c ∈ P a then (1 : ℝ) else 0) = τ)
    (S : Finset (H × Fin q))
    (hS : |(S.card : ℝ) - 1 / (1 + (1 - τ)) * Fintype.card (H × Fin q)| ≤ 1) :
    let m := Fintype.card K
    let L : ℝ := Fintype.card (H × Fin q)
    let N : ℝ := Fintype.card (Point K (H × Fin q))
    let β := 1 - τ
    let ρ := 1 / (1 + β)
    (𝔼 s, startError S (sampled K H P s) (ρ * β ^ (m - 2) * L)) ≤
      (m : ℝ) * ((q : ℝ) + 1) * N * L := by
  intro m L N β ρ
  have hβ : 0 < β := sub_pos.mpr hτ'
  have hρ : 1 - ρ = ρ * (1 - τ) := by
    change 1 - 1 / (1 + β) = 1 / (1 + β) * β
    field_simp
    ring
  have hcount : ((vertices : Finset (V K (H × Fin q))).card : ℝ) ≤ N * m := by
    unfold N m
    exact_mod_cast (card_vertices_le (K := K) (W := H × Fin q)).trans
      (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
  have hL : 1 ≤ L := by
    unfold L
    exact_mod_cast Fintype.card_pos (α := H × Fin q)
  calc
    _ ≤ (vertices : Finset (V K (H × Fin q))).card * (L * q + 1) :=
      expect_startError_le_of_vertex S (sampled K H P) _ _
        (expect_vertexError_le hm P hτ.le hτ'.le hP hρ S hS)
    _ ≤ (N * m) * (L * q + L) := by
      have hN : 0 ≤ N := Nat.cast_nonneg _
      have hL' : 0 ≤ L := zero_le_one.trans hL
      gcongr
    _ = _ := by ring

end ADCP.Palette
