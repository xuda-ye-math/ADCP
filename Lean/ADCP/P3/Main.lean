import ADCP.P3.Bridge
import ADCP.P3.Iteration
import ADCP.P3.Overlay
import ADCP.P3.Seed

/-!
# The path limit and its reduction to the masked coloring step

All limiting operations in this module are along the full sequence of positive
dimensions, expressed using the filter atTop on the natural numbers.
-/

noncomputable section
open Filter
open scoped Topology
namespace ADCP

theorem adcp_of_masked (h : MaskedSupply) :
    Tendsto density atTop (𝓝 1) :=
  adcp_of_prefix (prefix_of_masked h)

theorem adcp_of_step (h : BinaryStep) :
    Tendsto density atTop (𝓝 1) :=
  adcp_of_masked (masked_of_step h)

theorem adcp_of_rates (h : RateStep) :
    Tendsto density atTop (𝓝 1) :=
  adcp_of_step (binaryStep_of_rates h)

theorem adcp_of_frozen (h : FrozenSupply) :
    Tendsto density atTop (𝓝 1) :=
  adcp_of_rates (rates_of_frozen h)

/-- The same limit in the normalization 4 n γ / 3^(n+1). -/
theorem ratio_of_adcp (h : Tendsto density atTop (𝓝 1)) :
    Tendsto (fun n : ℕ => 4 * (n:ℝ) * gamma n / 3 ^ (n+1)) atTop (𝓝 1) := by
  have ht : Tendsto (fun n : ℕ => 1 + 4 * (n:ℝ) / 3) atTop atTop := by
    apply tendsto_atTop.2
    intro a
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop a)] with n hn
    change a ≤ (n : ℝ) at hn
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have h' := (tendsto_const_nhds (x := (1:ℝ))).sub (tendsto_inv_atTop_zero.comp ht)
  have hp := h'.mul h
  rw [sub_zero, one_mul] at hp
  apply hp.congr
  intro n
  change (1 - (1 + 4 * (n:ℝ) / 3)⁻¹) * density n = _
  unfold density
  rw [pow_succ]
  field_simp
  ring

end ADCP
