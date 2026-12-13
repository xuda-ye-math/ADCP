import Mixed.Product.Powers
import Mixed.Product.Lower
import Power.Foundation.Product

/-!
# Binary cubes

We use function spaces for words and the list model for splitting off
blocks. The two descriptions and the iterated box power give the same
domination number.
-/

noncomputable section
namespace ADCP.Mixed.Cube
open Factor
open scoped Classical

abbrev Bit := Fin 2

abbrev Word (n : ℕ) := Power.Vec Bit n

abbrev edge := Factor.ofGraph (⊤ : SimpleGraph Bit)

abbrev cube (n : ℕ) := Factor.ofGraph (Power.graph (⊤ : SimpleGraph Bit) n)

def g (n : ℕ) := (cube n).frac

theorem chain_cube (n : ℕ) :
    (chain (List.replicate n edge)).Similar (cube n) := by
  obtain ⟨h⟩ := chain_replicate edge n
  exact ⟨h.trans (Power.vecIsoBoxPower (⊤ : SimpleGraph Bit) n).symm⟩

theorem cube_add (n k : ℕ) : (cube (n + k)).Similar ((cube n).box (cube k)) := by
  apply (chain_cube (n+k)).symm.trans
  rw [List.replicate_add]
  exact (chain_append _ _).trans ((chain_cube n).box (chain_cube k))

theorem cube_card (n : ℕ) : Fintype.card (cube n).V = 2^n := by
  change Fintype.card (Power.Vec Bit n) = _
  rw [Power.card_vec, Fintype.card_fin]

theorem cube_gamma (n : ℕ) :
    dominationNumber (cube n).G = dominationNumber (boxPower (⊤ : SimpleGraph (Fin 2)) n) :=
  dominationNumber_eq_of_iso (Power.vecIsoBoxPower (⊤ : SimpleGraph Bit) n)

theorem g_formula (n : ℕ) :
    g n = (dominationNumber (boxPower (⊤ : SimpleGraph (Fin 2)) n) : ℝ) / 2^n := by
  rw [g, frac, cube_gamma, cube_card, Nat.cast_pow, Nat.cast_ofNat]

theorem decreasing : Antitone g := by
  intro m n h
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [g, (cube_add m k).frac]
  exact frac_box_le_left _ _

theorem g_nonneg (n : ℕ) : 0 ≤ g n := frac_nonneg _

theorem sphere_bound (n : ℕ) : 1 ≤ (n + 1 : ℝ) * g n := by
  have hs := lower_chain_regular (List.replicate n edge) (by
    intro A ha
    rw [(List.mem_replicate.mp ha).2]
    exact regular_complete (A := edge) rfl)
  have hmean : edge.mean = 1 := by
    rw [mean_complete (A := edge) rfl]
    change (Fintype.card (Fin 2) : ℝ) - 1 = 1
    norm_num
  rwa [density, mean_replicate, hmean, mul_one, add_comm, (chain_cube n).frac] at hs

end ADCP.Mixed.Cube
