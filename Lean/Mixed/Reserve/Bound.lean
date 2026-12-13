import Mixed.Reserve.Cost
import Mixed.Product.Groups
import Mixed.Labels.Iteration
import Mixed.Reserve.Repair

/-!
# Suffix-repair bound with an arbitrary reserve (Section 6.1, Proposition 3)

No restriction is placed on the order of a factor. The constant `C_{ε,k}` is
chosen before the scale `D ≥ 1`, the factor list `A`, and the reserve graph `B`.
-/

noncomputable section
namespace ADCP.Mixed
open Finset
open scoped Classical BigOperators

open Factor

/-- The grouping condition (Section 6.1, eq. (6.5) (`eq:group-hyp`)) at scale `D ≥ 1`: every factor
mean is at most `D`, and every subproduct `H'` with `d̄(H') ≥ D` satisfies
`E₂(H') ≤ D d̄(H')`. A pointwise degree cap `D` or a global second-moment bound
`E₂(A) ≤ D^2` both suffice. -/
def Limited (L : List Factor) (D : ℝ) : Prop :=
  (∀ A ∈ L, A.mean ≤ D) ∧
  ∀ U : List Factor, U.Sublist L → D ≤ (chain U).mean → energy U ≤ D * (chain U).mean

variable {L S : List Factor} {D ε : ℝ} {k N₁ : ℕ}

theorem Limited.sublist (h : Limited L D) (hS : S.Sublist L) : Limited S D :=
  ⟨fun A hA => h.1 A (hS.subset hA), fun U hU => h.2 U (hU.trans hS)⟩

theorem limited_of_cap (h : ∀ A ∈ L, ∀ x, A.deg x ≤ D) : Limited L D :=
  ⟨fun A hA => mean_le_of_deg_le (h A hA), fun _ hS _ =>
    energy_le_of_deg_le (fun A hA => h A (hS.subset hA))⟩

theorem limited_of_energy (hD : 0 ≤ D) (h : energy L ≤ D^2) : Limited L D := by
  constructor
  · intro A hA
    have h₂ := A.mean_sq_le_second.trans ((second_le_energy hA).trans h)
    nlinarith only [h₂,hD]
  · intro U hu hn
    exact (energy_sublist hu).trans (h.trans (by rw [sq]; gcongr))

namespace Reserve.Parameters

theorem cost (p : Parameters ε k) (he : 0 < ε)
    (hn : 0 < N₁) (hp : Prefix p.η N₁) (hD : 1 ≤ D) (Dem : Demand) (hl : Limited L D) :
    Dem.cost (chain L) ≤ (1+ε)/(1+(chain L).mean)*Dem.mass +
      p.factor N₁ * (D/(1+(chain L).mean))^k * Dem.price := by
  induction L using WellFounded.induction (measure (fun L : List Factor => L.length)).wf with
  | h L ih =>
    let t := 1+(chain L).mean
    have ht : 0 < t := add_pos_of_pos_of_nonneg one_pos (mean_nonneg _)
    have hd := zero_le_one.trans hD
    rcases le_total (p.θ * t) (N₁*D) with hsmall | hlarge
    · refine (Dem.base _).trans (le_add_of_nonneg_of_le
        (mul_nonneg (div_nonneg (by positivity) ht.le) Dem.mass_nn) ?_)
      exact le_mul_of_one_le_left Dem.price_nn (p.tiny ht hsmall)
    obtain ⟨b,hb,hDb,hlo,hhi,hlim⟩ := p.sizes hn ht hD hlarge
    have hfit : (N₁:ℝ) * (b+D) ≤ (chain L).mean := by
      exact hhi.trans (hlim.trans (by unfold t; linarith))
    obtain ⟨T,S,hlen,ha,hiso,hshort,hsuf,_,hupper,hsum⟩ :=
      groups hd hn hb hDb hl.1 (fun U hU h => hl.2 U hU (hDb.trans h)) hfit
    have hu : p.θ*t ≤ 1+(chain S).mean := by
      have ht' : t = 1 + ((chain T).mean + (chain S).mean) := by rw [← hsum]
      linarith only [hupper,hhi,ht']
    obtain ⟨Q,iQ,nQ,dQ,ψ,hψ,hsize⟩ := hp hb T hlen ha
    have hrec := ih S hshort (hl.sublist hsuf.sublist)
    rw [Dem.similar hiso]
    exact p.repairStep he Dem _ _ ht hu hd (p.factor_pos hn).le hlo ψ hψ hsize
      (weight_le_card _ ψ) hrec

end Reserve.Parameters

/-- Suffix-repair estimate for an abstract demand (Section 6.1, Proposition 3).
The reserve price is multiplied by an arbitrarily high power of `D / (1 + d̄(A))`. -/
theorem demand_bound (ε : ℝ) (he : 0 < ε) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (D : ℝ), 1 ≤ D → ∀ (L : List Factor), Limited L D → ∀ Dem : Demand,
      Dem.cost (chain L) ≤ (1+ε)/(1+(chain L).mean)*Dem.mass +
        C*(D/(1+(chain L).mean))^k*Dem.price := by
  obtain ⟨p⟩ := Reserve.parameters he k
  obtain ⟨N₁,hn,hp⟩ := uniform_prefix p.η_pos (by linarith only [p.η_le,p.θ_lt])
  exact ⟨p.factor N₁,p.factor_pos hn, fun _ hD _ hL Dem => p.cost he hn hp hD Dem hL⟩

theorem reserve_limited (ε : ℝ) (he : 0 < ε) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (D : ℝ), 1 ≤ D → ∀ L : List Factor, Limited L D → ∀ B : Factor,
      ((chain L).box B).frac ≤ (1+ε)/(1+(chain L).mean) +
        C*(D/(1+(chain L).mean))^k * B.frac := by
  obtain ⟨C,hC,hh⟩ := demand_bound ε he k
  refine ⟨C,hC,fun D hD L hl B => ?_⟩
  simpa only [reserve_cost_univ, reserve_price_univ, reserve_mass_univ, mul_one]
    using hh D hD L hl (reserve B univ)

theorem reserve_cap (ε : ℝ) (he : 0 < ε) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (D : ℝ), 1 ≤ D → ∀ L : List Factor,
      (∀ A ∈ L, ∀ x, A.deg x ≤ D) → ∀ B : Factor,
      ((chain L).box B).frac ≤ (1+ε)/(1+(chain L).mean) +
        C*(D/(1+(chain L).mean))^k * B.frac := by
  obtain ⟨C,hC,hh⟩ := reserve_limited ε he k
  exact ⟨C,hC,fun D hD L hl => hh D hD L (limited_of_cap hl)⟩

end ADCP.Mixed
