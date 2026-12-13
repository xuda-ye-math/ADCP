import Supplement.Bridge.Graph
import Mixed.Product.Lower
import Power.Foundation.Product

/-!
# Domination in blocks of repeated factors

Splitting a block uses the list product. We pass to words when testing
individual positions.
-/

noncomputable section
namespace ADCP.Mixed.Bridge
open Factor Finset
open scoped BigOperators Classical

abbrev words (A : Factor) (n : ℕ) : Factor :=
  ⟨Power.Vec A.V n, Power.graph A.G n⟩

def copies (A : Factor) (n : ℕ) : Factor := chain (List.replicate n A)

theorem words_copies (A : Factor) (n : ℕ) : (words A n).Similar (copies A n) := by
  obtain ⟨e⟩ := chain_replicate A n
  exact ⟨(Power.vecIsoBoxPower A.G n).trans e.symm⟩

theorem words_card (A : Factor) (n : ℕ) : Fintype.card (words A n).V = Fintype.card A.V ^ n :=
  Power.card_vec A.V n

theorem copies_zero (A : Factor) : copies A 0 = unit := rfl

theorem copies_succ (A : Factor) (n : ℕ) :
    copies A (n+1) = A.box (copies A n) := by
  rw [copies, List.replicate_succ]
  rfl

theorem words_mean (A : Factor) (n : ℕ) : (words A n).mean = n * A.mean :=
  (words_copies A n).mean.trans (mean_replicate A n)

theorem words_normalized (A : Factor) (n : ℕ) :
    normalizedDominationDensity A.G n = (1 + n*A.mean) * (words A n).frac := by
  rw [← density_replicate A, (words_copies A n).frac, density, mean_replicate]
  rfl

theorem frac_compare {V : Type} [Fintype V] [Nonempty V]
    {G H : SimpleGraph V} (h : G ≤ H) (n : ℕ) :
    (words (ofGraph H) n).frac ≤ (words (ofGraph G) n).frac := by
  have le : dominationNumber (Power.graph H n) ≤ dominationNumber (Power.graph G n) := by
    obtain ⟨S,hS,hs⟩ := dominationNumber_spec (Power.graph G n)
    rw [← hs]
    apply dominationNumber_le
    apply isDominatingSet_iff.mpr
    intro x
    obtain ⟨y,hy,he|⟨i,hi,hj⟩⟩ := isDominatingSet_iff.mp hS x
    · exact ⟨y,hy,.inl he⟩
    · exact ⟨y,hy,.inr ⟨i,h hi,hj⟩⟩
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr le) (Nat.cast_nonneg _)

theorem words_deg_diff {A : Factor} {D : ℝ} (hD : 0 ≤ D) (h : ∀ x, A.deg x ≤ D)
    {n : ℕ} (x y : (words A n).V) (hxy : x = y ∨ (words A n).G.Adj x y) :
    (words A n).deg y ≤ (words A n).deg x + D := by
  rcases hxy with rfl | hxy
  · exact le_add_of_nonneg_right hD
  obtain ⟨e⟩ := words_copies A n
  rw [deg_iso e x, deg_iso e y]
  apply deg_chain_le_add_of_adj (List.replicate n A) _ (e.map_adj_iff.mpr hxy)
  intro B hB
  rw [(List.mem_replicate.mp hB).2]
  exact fun u v _ => (h v).trans (le_add_of_nonneg_left (A.deg_nonneg u))

theorem copies_cap {A : Factor} {D : ℝ} (h : ∀ x, A.deg x ≤ D) (n : ℕ) :
    ∀ x, (copies A n).deg x ≤ n * D := by
  induction n with
  | zero =>
    rw [copies_zero, Nat.cast_zero, zero_mul]
    exact fun x => (deg_unit x).le
  | succ n ih =>
    rw [copies_succ, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm]
    intro x
    change A.V × (copies A n).V at x
    rw [deg_box]
    exact add_le_add (h x.1) (ih x.2)

theorem path_lower (m : ℕ) [NeZero m] (n : ℕ) :
    1 ≤ (2*(n:ℝ)+1) * (words (path m) n).frac := by
  let A := copies (path m) n
  have hp := lower_weighted A univ (fun _ => (2*(n:ℝ)+1)) (by
    intro x _ y _
    linarith [copies_cap (path_bound m) n y])
  rw [sum_const, card_univ, nsmul_eq_mul, coverNumber_univ] at hp
  rw [(words_copies _ _).frac]
  change 1 ≤ _ * A.frac
  rw [frac]
  have hs : 0 < (Fintype.card A.V : ℝ) := by positivity
  field_simp
  apply le_of_mul_le_mul_left _ hs
  linarith

end ADCP.Mixed.Bridge
