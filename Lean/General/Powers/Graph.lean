import Power.Foundation.Recursive
import General.Powers.Iteration

/-!
# From the finite supply to asymptotic domination of every fixed graph

The projection to ordinary colors spends one additional phase per label.
Choosing a sufficiently large field makes this loss as small as desired.
For a field of size 2^d, treating the d residue classes of the exponent
separately gives all sufficiently large dyadic prefix lengths.
-/

noncomputable section
namespace ADCP.General
open Filter Finset
open scoped Topology Asymptotics Classical

variable {V F : Type} [Fintype V] [Nonempty V] {G : SimpleGraph V}

namespace Labels

variable [Field F] [Fintype F] [DecidableEq F]

/-- The ordinary labeling `ψ = (P, χ)` has exactly `L` more colors than the
capacity `T L = |Fˣ| L`, and counts at least `u_*(P, χ)` in its open neighborhoods
(Section 5.1, eq. (5.3) (`eq:capacity`)). -/
theorem good_of_target {b : ℕ} {δ ε : ℝ} (hδ : 0 < δ) (hε : 3*δ ≤ ε)
    (hF : averageDegree G + δ ≤ δ * Fintype.card Fˣ)
    (h : Target F G b (averageDegree G - δ) (averageDegree G + δ)) :
    Power.GoodPrefix G b ε := by
  obtain ⟨L, hq, D, hu, hw⟩ := h
  have hq' : (L : ℝ) ≤ δ * b := by
    apply le_of_mul_le_mul_left _ (show 0 < (Fintype.card Fˣ : ℝ) by positivity)
    unfold capacity at hw
    linarith only [hw, mul_le_mul_of_nonneg_right hF (Nat.cast_nonneg (α := ℝ) b)]
  have hcard : (Fintype.card (F × Fin L) : ℝ) = capacity F L + L := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_eq_card_units_add_one F,
      Nat.cast_mul, Nat.cast_add, Nat.cast_one, add_mul, one_mul, capacity]
  have hpos : 0 < Fintype.card (F × Fin L) := by
    rw [Fintype.card_prod, Fintype.card_fin]
    positivity
  refine ⟨_, hpos, D.joint, ?_, ?_⟩
  · have hδε : δ ≤ ε := by linarith
    linarith only [mul_le_mul_of_nonneg_right hδε (Nat.cast_nonneg (α := ℝ) b),
      hu, D.weight_le_capacity G, hcard, Nat.cast_nonneg (α := ℝ) L]
  · rw [Power.missing_eq]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    linarith only [mul_le_mul_of_nonneg_right hε (Nat.cast_nonneg (α := ℝ) b),
      hq', hcard, hw, hu, D.weight_le_joint G]

end Labels

private theorem dyadic {P : ℕ → Prop} {B d : ℕ} (hd : 0 < d)
    (hs : ∀ i < d, ∀ᶠ k : ℕ in atTop, P (B * 2^i * (2^d)^k)) :
    ∀ᶠ j : ℕ in atTop, P (B * 2^j) := by
  have hall : ∀ᶠ k : ℕ in atTop, ∀ i ∈ range d, P (B * 2^i * (2^d)^k) :=
    (Finset.eventually_all _).mpr fun i hi => hs i (mem_range.mp hi)
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.mp hall
  filter_upwards [eventually_ge_atTop (k₀*d)] with j hj
  have h := hk₀ (j/d) ((Nat.le_div_iff_mul_le hd).mpr hj) (j%d) (mem_range.mpr (Nat.mod_lt j hd))
  rw [mul_assoc, ← pow_mul, ← pow_add, Nat.mod_add_div] at h
  exact h

/-- A common field suffices for all the starting lengths for fixed G and ε. -/
theorem prefix_of_supply
    (hs : ∀ F : Type, ∀ [Field F] [Fintype F] [DecidableEq F] [CharP F 2], Supply F)
    (hμ : 0 < averageDegree G) : Power.PrefixSupply G := by
  intro ε hε B hB
  let δ := min (ε/3) (averageDegree G)
  have hδ : 0 < δ := by unfold δ; positivity
  have hδ' : 3*δ ≤ ε := by linarith only [show δ ≤ ε/3 from min_le_left _ _]
  obtain ⟨n, hn⟩ := exists_nat_gt ((averageDegree G + δ) / δ)
  let d := n + Fintype.card V + 1
  have hd : 0 < d := Nat.succ_pos _
  let F := GaloisField 2 d
  let _ : Fintype F := Fintype.ofFinite F
  have hcard : Fintype.card F = 2^d := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card 2 d hd.ne'
  have hsize : d ≤ Fintype.card F := hcard.symm ▸ Nat.lt_two_pow_self.le
  obtain ⟨p⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card V ≤ Fintype.card F by unfold d at hsize; omega)
  have hF : averageDegree G + δ ≤ δ * Fintype.card Fˣ := by
    rw [mul_comm, ← div_le_iff₀ hδ]
    refine hn.le.trans (Nat.cast_le.mpr ?_)
    rw [Fintype.card_units]
    unfold d at hsize
    omega
  apply dyadic (P := fun b => Power.GoodPrefix G b ε) hd
  intro i _
  rw [← hcard]
  filter_upwards [Labels.targets (hs F) p hμ (show 0 < B * 2^i by positivity)
    hδ (min_le_right _ _)] with k hk
  exact Labels.good_of_target hδ hδ' hF hk

/-- The fixed-graph asymptotic domination limit (Corollary 2(a)) follows from the
finite-field label-compression supply in characteristic two. Isolated vertices
and edgeless graphs are allowed. -/
theorem adcp_of_supply
    (hs : ∀ F : Type, ∀ [Field F] [Fintype F] [DecidableEq F] [CharP F 2], Supply F)
    (G : SimpleGraph V) :
    Tendsto (normalizedDominationDensity G) atTop (𝓝 1) := by
  have hμ : 0 ≤ averageDegree G := by unfold averageDegree; positivity
  rcases hμ.eq_or_lt with h0 | hpos
  · rw [funext (Power.density_zero_average h0.symm)]
    exact tendsto_const_nhds
  exact Power.adcp_of_prefix hpos (prefix_of_supply hs hpos)

/-- Equivalent edge-count asymptotic when the graph has an edge. -/
theorem asymptotic_of_supply
    (hs : ∀ F : Type, ∀ [Field F] [Fintype F] [DecidableEq F] [CharP F 2], Supply F)
    (G : SimpleGraph V) (he : 0 < G.edgeSet.ncard) :
    (fun n : ℕ => (dominationNumber (boxPower G n) : ℝ)) ~[atTop]
      (fun n : ℕ => (Fintype.card V : ℝ)^(n+1) / (2 * (n : ℝ) * G.edgeSet.ncard)) :=
  Power.edge_asymptotic_of_density (by unfold averageDegree; positivity) (adcp_of_supply hs G)

end ADCP.General
