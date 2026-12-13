import ADCP.Packing.Neighbors

/-!
# One-step drift of the quadratic potential `Z_j` (Section 3, eq. (3.4) (`eq:drift`))

For a surviving vertex `v`, the updated deviation is `x_v + u_j - Y_v`, where
`x_v = d_j(v) - D_j` and `Y_v` counts removed active neighbors in `Γ(v)`.
Retaining the nonnegative squares for removed vertices upper-bounds `Z_{j+1}`.
The diagonal drift term is nonpositive, and the cross terms are controlled via
symmetry of `Γ`.
-/

noncomputable section
namespace ADCP.Packing.System
open Finset
open scoped BigOperators

variable {V E : Type} {k B : ℕ} [DecidableEq V] [DecidableEq E]
variable (G : System V E k B)

/-- Keeping the nonnegative summands at removed vertices gives an upper bound. -/
private lemma err_step_le (s : Finset V) (D u : ℝ) (f : E) :
    G.err (G.step s f) (D - u) ≤
      ∑ v ∈ s, ((G.deg s v : ℝ) - D - G.hits s v f + u)^2 := by
  calc
    _ = ∑ v ∈ G.step s f, ((G.deg s v : ℝ) - D - G.hits s v f + u)^2 := by
      refine sum_congr rfl fun v hv => ?_
      rw [← G.deg_step_add_hits hv, Nat.cast_add]
      ring
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (G.step_subset s f) fun _ _ _ => sq_nonneg _

/-- Each ordered active-neighbor pair `(v, w)` with `w ∈ Γ(v)` charges `x_v^2 + x_w^2`. -/
private lemma pair_charge (s : Finset V) (D : ℝ) :
    (∑ v ∈ s, ∑ w ∈ G.neighbors s v,
      (((G.deg s v : ℝ) - D)^2 + ((G.deg s w : ℝ) - D)^2)) ≤
        2 * (k : ℝ) * B * G.err s D := by
  let g := fun v => ((G.deg s v : ℝ) - D)^2
  have h : (∑ v ∈ s, ((G.neighbors s v).card : ℝ) * g v) ≤
      (k : ℝ) * B * G.err s D := by
    unfold err
    rw [mul_sum]
    refine sum_le_sum fun v _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    exact_mod_cast G.card_neighbors_le s v
  change (∑ v ∈ s, ∑ w ∈ G.neighbors s v, (g v + g w)) ≤ _
  simp only [sum_add_distrib, sum_const, nsmul_eq_mul]
  rw [G.sum_neighbors s g]
  linarith only [h]

/-- The square of the target decrement, summed over all offered edges. -/
private lemma decrement_sq {M K T D : ℝ} (hM : 0 < M) (hK : 1 ≤ K)
    (hT : T^2 ≤ M) (h0 : 0 ≤ D) (h1 : D ≤ T) :
    M * ((K - 1) * D^2 / M)^2 ≤ K^2 * T^2 := by
  let u := (K - 1) * D^2 / M
  have hK0 : 0 ≤ K := by linarith
  have hu : 0 ≤ u := div_nonneg (mul_nonneg (sub_nonneg.mpr hK) (sq_nonneg _)) hM.le
  have hmu : M * u ≤ K * T^2 := by
    unfold u
    rw [mul_div_cancel₀ _ hM.ne']
    exact mul_le_mul (sub_le_self _ zero_le_one) (pow_le_pow_left₀ h0 h1 2) (sq_nonneg _) hK0
  have huk : u ≤ K := by
    apply le_of_mul_le_mul_left _ hM
    rw [mul_comm M K]
    exact hmu.trans (mul_le_mul_of_nonneg_left hT hK0)
  calc
    M * u^2 = M * u * u := by ring
    _ ≤ K * T^2 * K := mul_le_mul hmu huk hu (mul_nonneg hK0 (sq_nonneg _))
    _ = _ := by ring

variable [Fintype E]

private lemma sum_hits_sq_le (s : Finset V) (v : V) :
    (∑ f, (G.hits s v f : ℝ)^2) ≤ (k : ℝ)^2 * B^2 := by
  have h : (∑ f, (G.hits s v f : ℝ)) ≤ (k : ℝ) * B^2 := by
    exact_mod_cast G.sum_hits_le s v
  calc
    _ ≤ ∑ f, (k : ℝ) * G.hits s v f := by
      refine sum_le_sum fun f _ => ?_
      rw [sq]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast G.hits_le s v f) (by positivity)
    _ = (k : ℝ) * ∑ f, (G.hits s v f : ℝ) := (mul_sum _ _ _).symm
    _ ≤ (k : ℝ) * (k * B^2) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by ring

/-- The mean hit count has a diagonal term with favorable sign. The remaining
cross terms are bounded by the squares at the two ends of each neighbor pair. -/
private lemma linear_term (s : Finset V) (D : ℝ) (v : V) (hk : 1 ≤ k) (h0 : 0 ≤ D) :
    2 * ((G.deg s v : ℝ) - D) *
        (((k : ℝ) - 1) * D^2 - ∑ f, (G.hits s v f : ℝ)) ≤
      ∑ w ∈ G.neighbors s v, (((G.deg s v : ℝ) - D)^2 + ((G.deg s w : ℝ) - D)^2) := by
  have hcount : (∑ f, (G.hits s v f : ℝ)) =
      ∑ w ∈ G.neighbors s v, (G.deg s w : ℝ) := by
    exact_mod_cast G.sum_hits s v
  let x := fun w => (G.deg s w : ℝ) - D
  have hcenter : ((k : ℝ) - 1) * D^2 - (∑ f, (G.hits s v f : ℝ)) =
      -((k : ℝ) - 1) * D * x v - ∑ w ∈ G.neighbors s v, x w := by
    unfold x
    rw [hcount, sum_sub_distrib, sum_const, nsmul_eq_mul, G.card_neighbors, Nat.cast_mul,
      Nat.cast_sub hk, Nat.cast_one]
    ring
  rw [hcenter]
  have hk' : 0 ≤ (k : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast hk)
  have hdiag := mul_nonneg (mul_nonneg hk' h0) (sq_nonneg (x v))
  change 2 * x v * _ ≤ ∑ w ∈ G.neighbors s v, ((x v)^2 + (x w)^2)
  calc
    _ ≤ ∑ w ∈ G.neighbors s v, (-2 * x v) * x w := by
      rw [← mul_sum]
      linarith only [hdiag]
    _ ≤ _ := sum_le_sum fun w _ => by linarith only [sq_nonneg (x v + x w)]

omit [DecidableEq E] in
private lemma sum_square (x u : ℝ) (a : E → ℝ) :
    (∑ f, (x - a f + u)^2) ≤
      (Fintype.card E : ℝ) * x^2 + 2*x*((Fintype.card E : ℝ)*u - ∑ f, a f) +
        2*(∑ f, (a f)^2) + 2*((Fintype.card E : ℝ)*u^2) := by
  calc
    _ ≤ ∑ f, (x^2 + 2*x*(u - a f) + 2*(a f)^2 + 2*u^2) := by
      refine sum_le_sum fun f _ => ?_
      linarith only [sq_nonneg (a f + u)]
    _ = _ := by
      simp only [sum_add_distrib, ← mul_sum, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]

private lemma vertex_step (s : Finset V) (D : ℝ) (v : V)
    (hk : 1 ≤ k) (hP : (B : ℝ)^2 ≤ Fintype.card E) (hpos : 0 < (Fintype.card E : ℝ))
    (h0 : 0 ≤ D) (h1 : D ≤ B) :
    (∑ f, ((G.deg s v : ℝ) - D - G.hits s v f +
        ((k : ℝ) - 1)*D^2 / Fintype.card E)^2) ≤
      (Fintype.card E : ℝ) * ((G.deg s v : ℝ) - D)^2 +
      (∑ w ∈ G.neighbors s v, (((G.deg s v : ℝ) - D)^2 + ((G.deg s w : ℝ) - D)^2)) +
      4 * (k : ℝ)^2 * B^2 := by
  apply (sum_square _ _ (fun f => (G.hits s v f : ℝ))).trans
  rw [mul_div_cancel₀ _ hpos.ne']
  have hd := decrement_sq hpos (show 1 ≤ (k : ℝ) by exact_mod_cast hk) hP h0 h1
  linarith only [G.linear_term s D v hk h0, G.sum_hits_sq_le s v, hd]

/-- One uniform offer controls the quadratic potential `Z_{j+1}` about the next
trajectory value `D_{j+1} = D_j - u_j`, simultaneously at all surviving vertices. -/
theorem err_step [Nonempty E] (G : System V E k B) (s : Finset V) (D : ℝ)
    (hk : 1 ≤ k) (hB : 0 < B)
    (hP : B^2 ≤ Fintype.card E) (h0 : 0 ≤ D) (h1 : D ≤ B) :
    (𝔼 f : E, G.err (G.step s f) (D - ((k:ℝ)-1)*D^2/Fintype.card E)) ≤
      (1 + 2*(k:ℝ)*B/Fintype.card E)*G.err s D +
        4*(k:ℝ)^2*B^2*s.card/Fintype.card E := by
  have hP' : (B : ℝ)^2 ≤ Fintype.card E := by exact_mod_cast hP
  have hpos : 0 < (Fintype.card E : ℝ) := lt_of_lt_of_le (by positivity) hP'
  let u := ((k : ℝ) - 1)*D^2 / Fintype.card E
  rw [Fintype.expect_eq_sum_div_card, div_le_iff₀ hpos]
  calc
    _ ≤ ∑ f, ∑ v ∈ s, ((G.deg s v : ℝ) - D - G.hits s v f + u)^2 :=
      sum_le_sum fun f _ => G.err_step_le s D u f
    _ = ∑ v ∈ s, ∑ f, ((G.deg s v : ℝ) - D - G.hits s v f + u)^2 := sum_comm
    _ ≤ ∑ v ∈ s, ((Fintype.card E : ℝ) * ((G.deg s v : ℝ) - D)^2 +
          (∑ w ∈ G.neighbors s v, (((G.deg s v : ℝ) - D)^2 + ((G.deg s w : ℝ) - D)^2)) +
          4 * (k : ℝ)^2 * B^2) :=
      sum_le_sum fun v _ => G.vertex_step s D v hk hP' hpos h0 h1
    _ ≤ (Fintype.card E : ℝ) * G.err s D + 2 * (k : ℝ) * B * G.err s D +
        s.card * (4 * (k : ℝ)^2 * B^2) := by
      rw [sum_add_distrib, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
      exact add_le_add_left (add_le_add_right (G.pair_charge s D) _) _
    _ = _ := by field_simp

end ADCP.Packing.System
