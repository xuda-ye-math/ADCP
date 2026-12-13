import Mixed.Reserve.RepairCore

/-!
# Lower bounds from local degree variation

Give a target vertex of degree d weight 1/(1+d+D). If every neighbor has
degree at most d+D, the total weight covered by any one center is at most
one. Cauchy–Schwarz gives a lower bound even for a partial target set.
-/

noncomputable section
namespace ADCP.Mixed.Factor
open Finset
open scoped Classical BigOperators

variable {A : Factor} {T : Finset A.V} {D : ℝ}

private def closed (A : Factor) (y : A.V) : Finset A.V := insert y (A.neighbors y)

private lemma mem_closed {x y : A.V} : x ∈ closed A y ↔ x = y ∨ A.G.Adj x y := by
  simp [closed, neighbors, SimpleGraph.adj_comm]

private lemma card_closed (A : Factor) (y : A.V) : ((closed A y).card : ℝ) = 1 + A.deg y := by
  have hy : y ∉ A.neighbors y := by simp [neighbors]
  rw [closed, card_insert_of_notMem hy, Nat.cast_add, Nat.cast_one, add_comm, deg]

private lemma closed_weight_le {d : A.V → ℝ}
    (h : ∀ x ∈ T, ∀ y, x = y ∨ A.G.Adj x y → 1 + A.deg y ≤ d x) (y : A.V) :
    (∑ x ∈ T ∩ closed A y, 1 / d x) ≤ 1 := by
  have hp : 0 < 1 + A.deg y := add_pos_of_pos_of_nonneg one_pos (A.deg_nonneg y)
  calc
    _ ≤ ∑ _x ∈ T ∩ closed A y, 1 / (1 + A.deg y) := by
      refine sum_le_sum fun x hx => one_div_le_one_div_of_le hp ?_
      obtain ⟨hx, hxy⟩ := mem_inter.mp hx
      exact h x hx y (mem_closed.mp hxy)
    _ ≤ ∑ _x ∈ closed A y, 1 / (1 + A.deg y) :=
      sum_le_sum_of_subset_of_nonneg inter_subset_right fun _ _ _ => one_div_nonneg.mpr hp.le
    _ = 1 := by
      rw [sum_const, nsmul_eq_mul, card_closed, mul_one_div, div_self hp.ne']

private lemma cover_weight_le {d : A.V → ℝ} (hd : ∀ x ∈ T, 0 < d x)
    (h : ∀ x ∈ T, ∀ y, x = y ∨ A.G.Adj x y → 1 + A.deg y ≤ d x) :
    (∑ x ∈ T, 1 / d x) ≤ A.coverNumber T := by
  obtain ⟨S, hS, hs⟩ := A.coverNumber_spec T
  calc
    _ ≤ ∑ x ∈ T, ∑ y ∈ S, if x ∈ closed A y then 1 / d x else 0 := by
      refine sum_le_sum fun x hx => ?_
      obtain ⟨y, hy, hxy⟩ := hS x hx
      have hn (z : A.V) (_ : z ∈ S) : 0 ≤ if x ∈ closed A z then 1 / d x else 0 :=
        ite_nonneg (one_div_nonneg.mpr (hd x hx).le) le_rfl
      simpa only [ite_eq_left (mem_closed.mpr hxy)] using single_le_sum hn hy
    _ = ∑ y ∈ S, ∑ x ∈ T ∩ closed A y, 1 / d x := by
      rw [sum_comm]
      simp only [← sum_filter, filter_mem_eq_inter]
    _ ≤ ∑ _y ∈ S, (1 : ℝ) := sum_le_sum fun y _ => closed_weight_le h y
    _ = _ := by simp [hs]

/-- A denominator at each target only needs to bound the size of every
closed neighborhood that can cover that target. -/
theorem lower_weighted (A : Factor) (T : Finset A.V) (d : A.V → ℝ)
    (h : ∀ x ∈ T, ∀ y, x = y ∨ A.G.Adj x y → 1 + A.deg y ≤ d x) :
    (T.card : ℝ)^2 ≤ (∑ x ∈ T, d x) * A.coverNumber T := by
  have hd (x : A.V) (hx : x ∈ T) : 0 < d x :=
    (add_pos_of_pos_of_nonneg one_pos (A.deg_nonneg x)).trans_le (h x hx x (Or.inl rfl))
  have hcs := sum_sq_le_sum_mul_sum_of_sq_le_mul T (r := fun _ => (1 : ℝ))
    (f := d) (g := fun x => 1 / d x) (fun x hx => (hd x hx).le)
    (fun x hx => one_div_nonneg.mpr (hd x hx).le)
    (fun x hx => by rw [one_pow, mul_one_div, div_self (hd x hx).ne'])
  simp only [sum_const, nsmul_eq_mul, mul_one] at hcs
  exact hcs.trans (mul_le_mul_of_nonneg_left (cover_weight_le hd h)
    (sum_nonneg fun x hx => (hd x hx).le))

/-- The lower bound applies already to the cost of covering the target set. -/
theorem lower_partial (A : Factor) (T : Finset A.V) {D : ℝ} (hD : 0 ≤ D)
    (h : ∀ x ∈ T, ∀ y, x = y ∨ A.G.Adj x y → A.deg y ≤ A.deg x + D) :
    ((T.card : ℝ) / Fintype.card A.V)^2 ≤ (1 + A.mean + D) * A.coverFraction T := by
  let d := fun x => 1 + A.deg x + D
  have hd (x : A.V) : 0 < d x := by
    have := A.deg_nonneg x
    unfold d
    positivity
  have hm : (𝔼 x, d x) = 1 + A.mean + D := by
    unfold d mean
    rw [expect_add_distrib, expect_add_distrib, Fintype.expect_const, Fintype.expect_const]
  rw [Fintype.expect_eq_sum_div_card, div_eq_iff (by positivity)] at hm
  have hc : (T.card : ℝ)^2 ≤ (∑ x, d x) * A.coverNumber T := by
    refine (lower_weighted A T d ?_).trans (mul_le_mul_of_nonneg_right
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ _ => (hd x).le) (by positivity))
    intro x hx y hxy
    unfold d
    rw [add_assoc]
    exact add_le_add_right (h x hx y hxy) _
  rw [hm] at hc
  unfold coverFraction
  field_simp
  linarith only [hc]

theorem lower_subset (A : Factor) (T : Finset A.V) {D : ℝ} (hD : 0 ≤ D)
    (h : ∀ x ∈ T, ∀ y, x = y ∨ A.G.Adj x y → A.deg y ≤ A.deg x + D) :
    ((T.card : ℝ) / Fintype.card A.V)^2 / (1 + A.mean + D) ≤ A.frac := by
  have hm := A.mean_nonneg
  rw [div_le_iff₀ (by positivity), mul_comm, ← coverFraction_univ]
  exact (lower_partial A T hD h).trans
    (mul_le_mul_of_nonneg_left (coverFraction_mono (subset_univ _)) (by positivity))

/-- The degree increase along an edge is inherited from the unique factor
whose coordinate changes. -/
theorem deg_chain_le_add_of_adj (L : List Factor) {D : ℝ}
    (h : ∀ A ∈ L, ∀ x y, A.G.Adj x y → A.deg y ≤ A.deg x + D)
    {x y : (chain L).V} (hxy : (chain L).G.Adj x y) :
    (chain L).deg y ≤ (chain L).deg x + D := by
  induction L with
  | nil => exact False.elim hxy
  | cons A L ih =>
    obtain ⟨x,z⟩ := x
    obtain ⟨y,t⟩ := y
    change (A.G □ (chain L).G).Adj (x,z) (y,t) at hxy
    change (A.box (chain L)).deg (y,t) ≤ (A.box (chain L)).deg (x,z) + D
    rw [deg_box, deg_box]
    rcases SimpleGraph.boxProd_adj.mp hxy with ⟨hx, rfl⟩ | ⟨hz, rfl⟩
    · rw [add_right_comm]
      exact add_le_add_left (h A List.mem_cons_self x y hx) _
    · rw [add_assoc]
      exact add_le_add_right (ih (fun C hC => h C (List.mem_cons_of_mem A hC)) hz) _

theorem lower_chain_of_adj (L : List Factor) {D : ℝ} (hD : 0 ≤ D)
    (h : ∀ A ∈ L, ∀ x y, A.G.Adj x y → A.deg y ≤ A.deg x + D) :
    1 ≤ (1 + (chain L).mean + D) * (chain L).frac := by
  have hc : ∀ x ∈ (univ : Finset (chain L).V), ∀ y, x = y ∨ (chain L).G.Adj x y →
      (chain L).deg y ≤ (chain L).deg x + D := by
    rintro x _ y (rfl | hxy)
    · exact le_add_of_nonneg_right hD
    · exact deg_chain_le_add_of_adj L h hxy
  have hl := lower_partial (chain L) univ hD hc
  rwa [card_univ, div_self (by positivity), one_pow, coverFraction_univ] at hl

theorem lower_chain (L : List Factor) {D : ℝ} (hD : 0 ≤ D)
    (h : ∀ A ∈ L, ∀ x, A.deg x ≤ D) :
    1 ≤ (1 + (chain L).mean + D) * (chain L).frac :=
  lower_chain_of_adj L hD fun A hA x y _ =>
    (h A hA y).trans (le_add_of_nonneg_left (A.deg_nonneg x))

theorem lower_chain_regular (L : List Factor) (h : ∀ A ∈ L, ∀ x, A.deg x = A.mean) :
    1 ≤ (chain L).density := by
  have hc := lower_chain_of_adj L (le_refl (0 : ℝ)) fun A hA x y _ => by
    rw [h A hA x, h A hA y, add_zero]
  rwa [add_zero] at hc

/-- If the target restriction concerns only the suffix, its relative size
enters linearly. Bounding the prefix degree variation and the suffix degree
separately makes the denominator independent of the suffix vertex. -/
theorem lower_box_partial (A B : Factor) (T : Finset B.V) {D U : ℝ} (hD : 0 ≤ D)
    (hA : ∀ x y, A.G.Adj x y → A.deg y ≤ A.deg x + D) (hB : ∀ z, B.deg z ≤ U) :
    (T.card : ℝ) / Fintype.card B.V ≤
      (1 + A.mean + D + U) * (A.box B).coverFraction (univ ×ˢ T) := by
  have hU : 0 ≤ U := B.mean_nonneg.trans (mean_le_of_deg_le hB)
  by_cases ht : T.card = 0
  · rw [ht, Nat.cast_zero, zero_div]
    have := A.mean_nonneg
    exact mul_nonneg (by positivity) (coverFraction_nonneg _ _)
  have ht' : 0 < (T.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero ht)
  let d := fun x => 1 + A.deg x + D + U
  have hm : (𝔼 x, d x) = 1 + A.mean + D + U := by
    unfold d mean
    simp_rw [expect_add_distrib, Fintype.expect_const]
  rw [Fintype.expect_eq_sum_div_card, div_eq_iff (by positivity)] at hm
  let S := (univ : Finset A.V) ×ˢ T
  have hs : (∑ z ∈ S, d z.1) = (1 + A.mean + D + U) * S.card := by
    unfold S
    rw [sum_product, card_product, card_univ, Nat.cast_mul]
    simp_rw [sum_const, nsmul_eq_mul, ← mul_sum, hm]
    ring
  have hc : (S.card : ℝ)^2 ≤ (∑ z ∈ S, d z.1) * (A.box B).coverNumber S := by
    refine lower_weighted (A.box B) S (fun z : A.V × B.V => d z.1) ?_
    rintro ⟨x,z⟩ _ ⟨y,t⟩ hxy
    have hp : A.deg y ≤ A.deg x + D := by
      change (x,z) = (y,t) ∨ (A.G □ B.G).Adj (x,z) (y,t) at hxy
      rw [SimpleGraph.boxProd_adj] at hxy
      rcases hxy with heq | ⟨ha, _⟩ | ⟨_, heq⟩
      · rw [(Prod.mk.inj heq).1]
        exact le_add_of_nonneg_right hD
      · exact hA x y ha
      · change x = y at heq
        rw [heq]
        exact le_add_of_nonneg_right hD
    change 1 + (A.box B).deg (y,t) ≤ d x
    rw [deg_box]
    unfold d
    linarith only [hp, hB t]
  rw [hs, sq, mul_right_comm] at hc
  have hpos : 0 < (S.card : ℝ) := by
    rw [show S.card = Fintype.card A.V * T.card by simp [S], Nat.cast_mul]
    positivity
  have h := le_of_mul_le_mul_right hc hpos
  rw [show S.card = Fintype.card A.V * T.card by simp [S], Nat.cast_mul] at h
  unfold coverFraction
  rw [card_box, Nat.cast_mul]
  field_simp
  rw [mul_comm (T.card : ℝ)]
  exact h

end ADCP.Mixed.Factor
