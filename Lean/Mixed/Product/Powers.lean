import Mixed.Product.Moments

/-!
# Complete factors and Cartesian powers

One center dominates any complete factor. The isomorphism for replicate
identifies list products with the actual iterated box powers.
-/

noncomputable section
namespace ACPD.Mixed.Factor
open Finset
open scoped Classical BigOperators

variable {A : Factor}

theorem deg_complete (h : A.G = ⊤) (x : A.V) :
    A.deg x = (Fintype.card A.V : ℝ) - 1 := by
  have hx : A.neighbors x = univ.erase x := by
    ext y
    simp [neighbors, h, SimpleGraph.top_adj, ne_comm]
  rw [deg, hx, card_erase_of_mem (mem_univ _), card_univ,
    Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr Fintype.card_ne_zero), Nat.cast_one]

theorem mean_complete (h : A.G = ⊤) : A.mean = (Fintype.card A.V : ℝ) - 1 := by
  simp_rw [mean, deg_complete h, Fintype.expect_const]

theorem regular_complete (h : A.G = ⊤) (x : A.V) : A.deg x = A.mean :=
  (deg_complete h x).trans (mean_complete h).symm

theorem dominationNumber_complete (h : A.G = ⊤) : dominationNumber A.G = 1 := by
  obtain ⟨y⟩ := A.nonempty
  have hdom : IsDominatingSet A.G {y} := by
    refine isDominatingSet_iff.mpr fun x => ⟨y, mem_singleton_self _, ?_⟩
    rw [h, SimpleGraph.top_adj]
    exact eq_or_ne x y
  apply le_antisymm
  · simpa only [card_singleton] using dominationNumber_le hdom
  · obtain ⟨S,hS,hcard⟩ := dominationNumber_spec A.G
    obtain ⟨x,hx,_⟩ := isDominatingSet_iff.mp hS y
    rw [← hcard]
    exact card_pos.mpr ⟨x,hx⟩

theorem frac_complete (h : A.G = ⊤) : A.frac = 1 / (1 + A.mean) := by
  rw [frac, dominationNumber_complete h, Nat.cast_one, mean_complete h, add_sub_cancel]

/-- Repeating a factor gives the actual iterated box power. -/
theorem chain_replicate (A : Factor) (n : ℕ) :
    Nonempty ((chain (List.replicate n A)).G ≃g boxPower A.G n) := by
  induction n with
  | zero => exact ⟨SimpleGraph.Iso.refl⟩
  | succ n ih =>
    obtain ⟨e⟩ := ih
    let : Fintype (BoxVertex A.V n) := Fintype.ofFinite _
    let : Nonempty (BoxVertex A.V n) := Nonempty.map e (chain (List.replicate n A)).nonempty
    have h : (chain (List.replicate n A)).Similar (ofGraph (boxPower A.G n)) := ⟨e⟩
    exact (Similar.refl A).box h

theorem mean_replicate (A : Factor) (n : ℕ) :
    (chain (List.replicate n A)).mean = (n : ℝ) * A.mean := by
  rw [mean_chain, List.map_replicate, List.sum_replicate, nsmul_eq_mul]

theorem density_replicate (A : Factor) (n : ℕ) :
    (chain (List.replicate n A)).density = normalizedDominationDensity A.G n := by
  obtain ⟨e⟩ := chain_replicate A n
  rw [density, mean_replicate, mean_eq_average, frac, dominationNumber_eq_of_iso e,
    card_chain, List.map_replicate, List.prod_replicate, Nat.cast_pow,
    normalizedDominationDensity, mul_div_assoc]

end ACPD.Mixed.Factor
