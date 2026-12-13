import Mixed.Connected.Product
import Mixed.Results.Limit

/-!
# Connected domination in mixed products

With uniformly bounded degrees, two groups carrying a small fixed
fraction of the total mean suffice to connect an ordinary dominating
set on the remaining factors. The cost of the joining layer, after
normalization, tends to zero as the total mean tends to infinity.
-/

noncomputable section
namespace ADCP.Mixed
open Finset Factor Filter
open scoped Classical BigOperators Topology

/-- Transfer an ordinary density estimate to connected domination.
Every factor has mean at most an η fraction of the normalizing scale.
The new error is the cost of one layer in the two reserved groups. -/
theorem connected_density_sublist {L : List Factor} {η : ℝ}
    (hc : ∀ A ∈ L, A.G.Connected)
    (hη : 0 < η) (hη' : 8 * η ≤ 1)
    (hw : 1 ≤ η * (1 + (chain L).mean))
    (hm : ∀ A ∈ L, A.mean ≤ η * (1 + (chain L).mean)) :
    ∃ X : List Factor, X.Sublist L ∧ 1 + (chain L).mean ≤ 2 * (1 + (chain X).mean) ∧
      (chain L).connectedDensity ≤ (1 + 8 * η) * (chain X).density +
        1 / (η^2 * (1 + (chain L).mean)) := by
  let t := 1 + (chain L).mean
  have ht : 0 < t := add_pos_of_pos_of_nonneg zero_lt_one (mean_nonneg _)
  have hsmall : 8 * (η * t) ≤ t := by
    rw [← mul_assoc]
    exact mul_le_of_le_one_left ht.le hη'
  obtain ⟨X,hX,hm',hf⟩ := connectedFrac_sublist hc hm hw hsmall
  let v := 1 + (chain X).mean
  have htv : t ≤ v + 4 * (η * t) := by
    unfold v
    rw [add_assoc]
    exact add_le_add_right hm' _
  have hhalf : t ≤ 2 * v := by linarith only [htv,hsmall]
  have hratio : t ≤ (1 + 8 * η) * v := by
    linarith only [htv,mul_le_mul_of_nonneg_left hhalf hη.le]
  refine ⟨X,hX,hhalf,(mul_le_mul_of_nonneg_left hf ht.le).trans ?_⟩
  change t * ((chain X).frac + 1 / (η * t)^2) ≤
    (1 + 8 * η) * (v * (chain X).frac) + 1 / (η^2 * t)
  rw [mul_add, ← mul_assoc]
  refine add_le_add (mul_le_mul_of_nonneg_right hratio (frac_nonneg _)) (le_of_eq ?_)
  field_simp

/-- The average-degree threshold depends only on the degree cap `Δ` and the accuracy `ε` (Section 6.2, Corollary 4). -/
theorem uniform_connected_chain_density (Δ ε : ℝ) (hΔ : 1 ≤ Δ) (he : 0 < ε) :
    ∃ Λ₀ : ℝ, 0 < Λ₀ ∧ ∀ L : List Factor, (∀ A ∈ L, A.G.Connected) →
      (∀ A ∈ L, ∀ x, A.deg x ≤ Δ) →
      Λ₀ ≤ (chain L).mean → |(chain L).connectedDensity - 1| < ε := by
  obtain ⟨M,hM,h⟩ := uniform_chain_density Δ (ε / 4) hΔ (by positivity)
  let η := ε / (32 * (1 + ε))
  have hη : 0 < η := by unfold η; positivity
  have hη' : 8 * η ≤ 1 := by unfold η; field_simp; linarith
  have herr : (1 + 8 * η) * (1 + ε / 4) ≤ 1 + ε / 2 := by
    unfold η
    field_simp
    nlinarith
  have hΔ' := zero_lt_one.trans_le hΔ
  refine ⟨Δ / η + 2 * (M + 1) + 4 / (η^2 * ε), by positivity, ?_⟩
  intro L hc hd hm
  have ht : 0 < 1 + (chain L).mean := add_pos_of_pos_of_nonneg zero_lt_one (mean_nonneg _)
  have h₁ : 0 < Δ / η := by positivity
  have h₂ : 0 < 4 / (η^2 * ε) := by positivity
  have hdw : Δ ≤ η * (1 + (chain L).mean) := (div_le_iff₀' hη).mp (by linarith)
  obtain ⟨X,hX,hhalf,hupper⟩ := connected_density_sublist hc hη hη' (hΔ.trans hdw)
    (fun A ha => (mean_le_of_deg_le (hd A ha)).trans hdw)
  have hX' := (abs_lt.mp (h X (fun A ha => hd A (hX.subset ha)) (by linarith))).2
  have hL' := (abs_lt.mp (h L hd (by linarith))).1
  have hcost : 1 / (η^2 * (1 + (chain L).mean)) ≤ ε / 4 := by
    have hbound : 4 / (η^2 * ε) ≤ 1 + (chain L).mean := by linarith
    rw [div_le_iff₀ (by positivity)] at hbound ⊢
    linarith only [hbound]
  have hmain : (1 + 8 * η) * (chain X).density ≤ 1 + ε / 2 :=
    (mul_le_mul_of_nonneg_left (by linarith only [hX'] : (chain X).density ≤ 1 + ε / 4)
      (by positivity : 0 ≤ 1 + 8 * η)).trans herr
  rw [abs_lt]
  exact ⟨by linarith only [he,hL',density_le_connectedDensity (connected_chain hc)],
    by linarith only [he,hupper,hcost,hmain]⟩

theorem varying_connected_chain_density {ι : Type*} {l : Filter ι} (H : ι → List Factor)
    (Δ : ℝ) (hΔ : 1 ≤ Δ) (hc : ∀ᶠ n in l, ∀ A ∈ H n, A.G.Connected)
    (hd : ∀ᶠ n in l, ∀ A ∈ H n, ∀ x, A.deg x ≤ Δ)
    (hm : Tendsto (fun n => (chain (H n)).mean) l atTop) :
    Tendsto (fun n => (chain (H n)).connectedDensity) l (𝓝 1) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  obtain ⟨Λ₀,_,h⟩ := uniform_connected_chain_density Δ ε hΔ he
  filter_upwards [hc,hd,hm.eventually (eventually_ge_atTop Λ₀)] with n hn hcap hlarge
  rw [Real.dist_eq]
  exact h _ hn hcap hlarge

/-- The indexed product is connected whenever every coordinate graph is. -/
theorem connected_bundle {I : Type} [Fintype I] [DecidableEq I] (A : I → Factor)
    (hc : ∀ i, (A i).G.Connected) : (bundle A).G.Connected := by
  apply (bundle_familyList A).symm.connected
  refine connected_chain fun B hB => ?_
  obtain ⟨i,rfl⟩ := mem_familyList.mp hB
  exact hc i

theorem uniform_connected_mixed_density (Δ ε : ℝ) (hΔ : 1 ≤ Δ) (he : 0 < ε) :
    ∃ Λ₀ : ℝ, 0 < Λ₀ ∧ ∀ (I : Type) [Fintype I] [DecidableEq I] (A : I → Factor),
      (∀ i, (A i).G.Connected) → (∀ i x, (A i).deg x ≤ Δ) → Λ₀ ≤ ∑ i, (A i).mean →
      |(1 + ∑ i, (A i).mean) * connectedDominationNumber (bundle A).G /
        (∏ i, (Fintype.card (A i).V : ℝ)) - 1| < ε := by
  obtain ⟨Λ₀,hΛ₀,h⟩ := uniform_connected_chain_density Δ ε hΔ he
  refine ⟨Λ₀,hΛ₀,?_⟩
  intro I fI dI A hc hd hm
  have hl : ∀ B ∈ familyList A, B.G.Connected ∧ ∀ x, B.deg x ≤ Δ := by
    intro B hB
    obtain ⟨i,rfl⟩ := mem_familyList.mp hB
    exact ⟨hc i,hd i⟩
  rw [← mean_bundle, (bundle_familyList A).mean] at hm
  have hb := h _ (fun B hB => (hl B hB).1) (fun B hB => (hl B hB).2) hm
  rw [← (bundle_familyList A).connectedDensity, connectedDensity, mean_bundle,
    connectedFrac, card_bundle, Nat.cast_prod, ← mul_div_assoc] at hb
  exact hb

theorem varying_connected_mixed_density {ι : Type*} {l : Filter ι} {I : ι → Type}
    [∀ n, Fintype (I n)] [∀ n, DecidableEq (I n)] (A : ∀ n, I n → Factor)
    (Δ : ℝ) (hΔ : 1 ≤ Δ) (hc : ∀ᶠ n in l, ∀ i, (A n i).G.Connected)
    (hd : ∀ᶠ n in l, ∀ i x, (A n i).deg x ≤ Δ)
    (hm : Tendsto (fun n => ∑ i, (A n i).mean) l atTop) :
    Tendsto (fun n => (1 + ∑ i, (A n i).mean) * connectedDominationNumber (bundle (A n)).G /
      (∏ i, (Fintype.card (A n i).V : ℝ))) l (𝓝 1) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  obtain ⟨Λ₀,_,h⟩ := uniform_connected_mixed_density Δ ε hΔ he
  filter_upwards [hc,hd,hm.eventually (eventually_ge_atTop Λ₀)] with n hn hcap hlarge
  rw [Real.dist_eq]
  exact h _ _ hn hcap hlarge

end ADCP.Mixed
