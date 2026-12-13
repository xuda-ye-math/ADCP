import Power.Foundation.Basic

/-!
# A lower bound for domination in finite Cartesian powers

The degree of a word is the sum of the degrees of its letters. Changing one
letter alters this sum by at most the size of the alphabet. Thus reciprocal
weights with this much slack give each closed neighborhood mass at most one.
Cauchy–Schwarz bounds their total mass from below in terms of the mean degree.
-/

noncomputable section
namespace ADCP.Power

open Filter Finset
open scoped BigOperators Classical

variable {V : Type} [Fintype V] {n : ℕ}

/-- Each neighbor corresponds to a choice of position and a neighbor of its letter. -/
theorem card_neighbors (G : SimpleGraph V) (x : Vec V n) :
    (univ.filter (Adj G x)).card = ∑ i, G.degree (x i) := by
  let moves : Finset ((_: Fin n) × V) := univ.sigma fun i => G.neighborFinset (x i)
  have hm (i : Fin n) (a : V) : (⟨i, a⟩ : (_: Fin n) × V) ∈ moves ↔ G.Adj (x i) a := by
    simp [moves]
  have hc : moves.card = ∑ i, G.degree (x i) := by simp [moves, card_sigma]
  rw [← hc]
  symm
  refine card_bij (fun p _ => Function.update x p.1 p.2) ?_ ?_ ?_
  · rintro ⟨i, a⟩ ha
    refine mem_filter.mpr ⟨mem_univ _, i, ?_, ?_⟩
    · simpa using (hm i a).mp ha
    · intro j hj
      exact (Function.update_of_ne hj a x).symm
  · rintro ⟨i, a⟩ ha ⟨j, b⟩ _ he
    have hi := congrFun he i
    by_cases hij : i = j
    · subst j
      have hab : a = b := by simpa using hi
      rw [hab]
    · exact ((hm i a).mp ha).ne.elim (by simpa [Function.update_of_ne hij] using hi.symm)
  · intro y hy
    obtain ⟨i, hi, hxy⟩ := (mem_filter.mp hy).2
    refine ⟨⟨i, y i⟩, (hm i _).mpr hi, ?_⟩
    funext j
    by_cases hj : j = i
    · subst j
      exact Function.update_self _ _ _
    · exact (Function.update_of_ne hj _ _).trans (hxy j hj)

variable [Nonempty V]

/-- A uniform word has uniform letters, and its degree is additive over positions. -/
theorem mean_neighbors (G : SimpleGraph V) (b : ℕ) :
    (𝔼 x : Vec V b, ((univ.filter (Adj G x)).card : ℝ)) = (b : ℝ) * averageDegree G := by
  simp_rw [card_neighbors, Nat.cast_sum]
  rw [expect_sum_comm, averageDegree_eq_mean]
  simp_rw [Blocks.expect_eval (Fin b) _ (fun a => (G.degree a : ℝ))]
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

theorem averageDegree_pos {G : SimpleGraph V} (hn : NoIsolates G) : 0 < averageDegree G := by
  rw [averageDegree_eq_mean]
  refine expect_pos (fun x _ => ?_) univ_nonempty
  exact_mod_cast (G.degree_pos_iff_exists_adj x).mpr (hn x)

section Weights
omit [Nonempty V]

private def ball (G : SimpleGraph V) (y : Vec V n) : Finset (Vec V n) :=
  univ.filter fun x => Touch G x y

private def denom (G : SimpleGraph V) (x : Vec V n) : ℝ :=
  1 + (Fintype.card V : ℝ) + (univ.filter (Adj G x)).card

private theorem denom_pos (G : SimpleGraph V) (x : Vec V n) : 0 < denom G x := by
  unfold denom
  positivity

/-- At most one summand of the degree changes within a closed neighborhood. -/
private theorem card_ball_le_denom {G : SimpleGraph V} {x y : Vec V n} (h : Touch G x y) :
    ((ball G y).card : ℝ) ≤ denom G x := by
  have hsub : ball G y ⊆ insert y (univ.filter (Adj G y)) := by
    intro z hz
    rcases (mem_filter.mp hz).2 with rfl | hz'
    · exact mem_insert_self _ _
    · exact mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _, (graph G n).adj_symm hz'⟩)
  have hc := (card_le_card hsub).trans (card_insert_le _ _)
  have hd : (univ.filter (Adj G y)).card ≤ (univ.filter (Adj G x)).card + Fintype.card V := by
    rcases h with rfl | ⟨i, _, heq⟩
    · exact Nat.le_add_right _ _
    rw [card_neighbors, card_neighbors,
      ← univ.sum_erase_add (fun j => G.degree (y j)) (mem_univ i),
      ← univ.sum_erase_add (fun j => G.degree (x j)) (mem_univ i)]
    have hs : (∑ j ∈ univ.erase i, G.degree (y j)) = ∑ j ∈ univ.erase i, G.degree (x j) := by
      exact sum_congr rfl fun j hj => by rw [heq j (mem_erase.mp hj).1]
    have hi := G.degree_lt_card_verts (y i)
    omega
  unfold denom
  exact_mod_cast (show (ball G y).card ≤ 1 + Fintype.card V + (univ.filter (Adj G x)).card by
    omega)

private theorem ball_weight_le (G : SimpleGraph V) (y : Vec V n) :
    (∑ x ∈ ball G y, 1 / denom G x) ≤ 1 := by
  have hp : 0 < ((ball G y).card : ℝ) := by
    exact_mod_cast card_pos.mpr ⟨y, mem_filter.mpr ⟨mem_univ _, Or.inl rfl⟩⟩
  calc
    _ ≤ ∑ _x ∈ ball G y, 1 / ((ball G y).card : ℝ) := by
      refine sum_le_sum fun x hx => one_div_le_one_div_of_le hp ?_
      exact card_ball_le_denom (mem_filter.mp hx).2
    _ = 1 := by rw [sum_const, nsmul_eq_mul, mul_one_div, div_self hp.ne']

private theorem cover_weight_le {G : SimpleGraph V} {S : Finset (Vec V n)}
    (hS : Dominates G S) : (∑ x : Vec V n, 1 / denom G x) ≤ S.card := by
  calc
    _ ≤ ∑ x : Vec V n, ∑ y ∈ S, if x ∈ ball G y then 1 / denom G x else 0 := by
      refine sum_le_sum fun x _ => ?_
      obtain ⟨y, hy, hxy⟩ := hS x
      have hnon (z : Vec V n) (_ : z ∈ S) : 0 ≤ if x ∈ ball G z then 1 / denom G x else 0 :=
        ite_nonneg (one_div_nonneg.mpr (denom_pos G x).le) le_rfl
      have hmem : x ∈ ball G y := mem_filter.mpr ⟨mem_univ _, hxy⟩
      simpa only [ite_eq_left hmem] using single_le_sum hnon hy
    _ = ∑ y ∈ S, ∑ x ∈ ball G y, 1 / denom G x := by
      rw [sum_comm]
      simp [← sum_filter, ball]
    _ ≤ ∑ _y ∈ S, (1 : ℝ) := sum_le_sum fun y _ => ball_weight_le G y
    _ = _ := by simp

end Weights

/-- A finite-dimensional lower bound, including dimension zero and edgeless graphs. -/
theorem gamma_lower (G : SimpleGraph V) (n : ℕ) :
    (Fintype.card V : ℝ)^n / (1 + Fintype.card V + n * averageDegree G) ≤ gamma G n := by
  obtain ⟨S, hS, hcard⟩ := gamma_spec G n
  have hv : (Fintype.card V : ℝ)^n ≠ 0 := by positivity
  have hm : (𝔼 x : Vec V n, denom G x) = 1 + Fintype.card V + n * averageDegree G := by
    unfold denom
    rw [expect_add_distrib, Fintype.expect_const, mean_neighbors]
  rw [Fintype.expect_eq_sum_div_card, card_vec, Nat.cast_pow, div_eq_iff hv, mul_comm] at hm
  have h := sq_sum_div_le_sum_sq_div univ (fun _ : Vec V n => (1 : ℝ))
    (g := denom G) (fun x _ => denom_pos G x)
  simp only [hm, sum_const, nsmul_eq_mul, mul_one, card_univ, card_vec, Nat.cast_pow, one_pow] at h
  rw [sq, mul_div_mul_left _ _ hv] at h
  rw [← hcard]
  exact h.trans (cover_weight_le hS)

/-- Dividing by the usual sphere-covering normalization gives an explicit error. -/
theorem density_lower_bound (G : SimpleGraph V) (n : ℕ) :
    1 - (Fintype.card V : ℝ) / (1 + Fintype.card V + n * averageDegree G) ≤ density G n := by
  have hμ : 0 ≤ averageDegree G := by unfold averageDegree; positivity
  unfold density
  calc
    _ = (1 + n * averageDegree G) *
        ((Fintype.card V : ℝ)^n / (1 + Fintype.card V + n * averageDegree G)) /
        (Fintype.card V : ℝ)^n := by
      field_simp
      ring
    _ ≤ _ := by gcongr; exact gamma_lower G n

/-- The lower half of the density limit only requires positive mean degree. -/
theorem density_lower {G : SimpleGraph V} (hμ : 0 < averageDegree G) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, 1 - ε ≤ density G n := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop ((Fintype.card V : ℝ) / ε / averageDegree G))] with n hn
  refine (sub_le_sub_left ?_ 1).trans (density_lower_bound G n)
  rw [div_le_iff₀ (by positivity), mul_comm, ← div_le_iff₀ hε]
  exact ((div_le_iff₀ hμ).mp hn).trans (le_add_of_nonneg_left (by positivity))

end ADCP.Power
