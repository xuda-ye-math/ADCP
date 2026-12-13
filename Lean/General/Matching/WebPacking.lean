import General.Matching.WebMean
import ACPD.Packing.Bound

/-!
# Packing a random subweb

The horizon and the threshold are chosen before the finite web and the
seed space. The random history is independent of the seed. The bound
is on the joint mean, allowing the error to vary across seeds.
-/

noncomputable section
namespace ACPD.General.Web
open Finset
open scoped Classical BigOperators

/-- Truncating the target at the maximum degree can only reduce the error. -/
private theorem err_cap_le {V E : Type} [DecidableEq V] [DecidableEq E] {k B : ℕ}
    (G : Packing.System V E k B) (s : Finset V) (D₀ : ℝ) :
    G.err s (min D₀ B) ≤ G.err s D₀ := by
  by_cases h : D₀ ≤ B
  · rw [min_eq_left h]
  have h' := le_of_not_ge h
  rw [min_eq_right h']
  apply sum_le_sum
  intro v _
  have hd : (G.deg s v : ℝ) ≤ B := Nat.cast_le.mpr (G.deg_le s v)
  rw [← neg_sq ((G.deg s v : ℝ) - B), ← neg_sq ((G.deg s v : ℝ) - D₀),
    neg_sub, neg_sub]
  exact pow_le_pow_left₀ (sub_nonneg.mpr hd) (sub_le_sub_right h' _) _

/-- A horizon uniform in the web, given the total initial error bound.
Here d counts directions and m counts the possible first shade coordinates. -/
theorem choose_packing_of_err (d m : ℕ) (hm : 0 < m) (C : ℝ)
    {c ξ : ℝ} (hc : 0 < c) (hξ : 0 < ξ) :
    ∃ H M₀ : ℕ, 0 < H ∧
      ∀ {X D K 𝕂 S : Type} [Zero 𝕂] [Zero K] [Fintype X] [Fintype D] [Fintype K]
        [Fintype 𝕂] [Fintype S] [Nonempty S] [DecidableEq X] [DecidableEq D]
        [DecidableEq K] [DecidableEq 𝕂] (W : Web X D 𝕂) (P : S → X → Prop)
        (Q : S → D → X → Shade K 𝕂 → Prop),
        Fintype.card D = d → Fintype.card K = m →
        M₀ ≤ Fintype.card 𝕂 → Fintype.card 𝕂 ≤ Fintype.card X →
        (𝔼 σ, (W.system K).err (W.live (P σ) (Q σ)) (c * Fintype.card 𝕂)) ≤
          C * ↑(Fintype.card K * Fintype.card X) * ↑(Fintype.card K * Fintype.card 𝕂) →
        (𝔼 σ, 𝔼 w : Fin (H * (Fintype.card K * Fintype.card X)) → Offer X K 𝕂,
          ((univ.filter fun y => P σ y ∧ W.pick (P σ) (Q σ) w y = none).card : ℝ)) ≤
            ξ * Fintype.card X := by
  let k := d + 1
  let γ := min (c / m) 1
  let δ := ξ / m
  let C' := max C 0
  have hγ : 0 < γ := lt_min (by positivity) zero_lt_one
  have hδ : 0 < δ := by unfold δ; positivity
  have hC' : 0 ≤ C' := le_max_right _ _
  obtain ⟨a, ha⟩ := Packing.choose_horizon k hγ hδ
  obtain ⟨B, hB⟩ := exists_nat_gt
    ((Packing.margin k (2^a))^2 * Packing.errorFactor k (2^a) C')
  refine ⟨2^a, max (2*k) B, by positivity, ?_⟩
  intro X D K 𝕂 S _ _ _ _ _ _ _ _ _ _ _ _ W P Q hD hK hM hX herr
  subst d m
  let _ : Nonempty X := Fintype.card_pos_iff.mp (Fintype.card_pos.trans_le hX)
  let G := W.system K
  let s := fun σ => W.live (P σ) (Q σ)
  let N := Fintype.card K * Fintype.card X
  let b := Fintype.card K * Fintype.card 𝕂
  have hb : 0 < b := by unfold b; positivity
  have hbN : b ≤ N := Nat.mul_le_mul_left _ hX
  have hRb : Fintype.card 𝕂 ≤ b := Nat.le_mul_of_pos_left _ hm
  have hn : 2 * k ≤ N := (max_le_iff.mp hM).1.trans (hRb.trans hbN)
  have hlarge : (Packing.margin k (2^a))^2 * Packing.errorFactor k (2^a) C' ≤ b :=
    hB.le.trans (Nat.cast_le.mpr ((max_le_iff.mp hM).2.trans hRb))
  have h₀ : (𝔼 σ, G.err (s σ) (γ * b)) ≤ C' * N * b := by
    have hscale : γ * b = min (c * Fintype.card 𝕂) (b : ℝ) := by
      unfold γ b
      rw [min_mul_of_nonneg _ _ (by positivity), one_mul, Nat.cast_mul, ← mul_assoc,
        div_mul_cancel₀ _ (by positivity)]
    rw [hscale]
    refine (expect_le_expect fun σ _ => err_cap_le G (s σ) _).trans (herr.trans ?_)
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left C 0) (by positivity)) (by positivity)
  have hpop := G.small_population s (fun σ => W.card_live_le (P σ) (Q σ))
    (Nat.succ_pos _) hn hb (card_offer X K 𝕂) hbN hγ (min_le_right _ _) h₀ hδ hC' ha hlarge
  rw [expect_comm]
  calc
    _ ≤ G.pop s (2^a * N) := expect_le_expect fun w _ => expect_le_expect fun σ _ =>
      Nat.cast_le.mpr (W.card_unmatched_le (P σ) (Q σ) w)
    _ ≤ δ * N := hpop
    _ = ξ * Fintype.card X := by
      unfold δ N
      rw [Nat.cast_mul, ← mul_assoc, div_mul_cancel₀ _ (by positivity)]

/-- Local mean bounds imply a small expected number of unmatched live
points. The constants work simultaneously for all admissible seed laws. -/
theorem choose_packing (d m : ℕ) (hm : 0 < m) (C : ℝ)
    {c ξ : ℝ} (hc : 0 < c) (hξ : 0 < ξ) :
    ∃ H M₀ : ℕ, 0 < H ∧
      ∀ {X D K 𝕂 S : Type} [Zero 𝕂] [Zero K] [Fintype X] [Fintype D] [Fintype K]
        [Fintype 𝕂] [Fintype S] [Nonempty S] [DecidableEq X] [DecidableEq D]
        [DecidableEq K] [DecidableEq 𝕂] (W : Web X D 𝕂) (P : S → X → Prop)
        (Q : S → D → X → Shade K 𝕂 → Prop),
        Fintype.card D = d → Fintype.card K = m →
        M₀ ≤ Fintype.card 𝕂 → Fintype.card 𝕂 ≤ Fintype.card X →
        (𝔼 y, 𝔼 σ, W.pointCost (P σ) (Q σ) (c * Fintype.card 𝕂) y) ≤
          C * Fintype.card 𝕂 →
        (∀ a, (𝔼 y, 𝔼 z, 𝔼 σ, W.lineCost (P σ) (Q σ) (c * Fintype.card 𝕂) a y z) ≤
          C * Fintype.card 𝕂) →
        (𝔼 σ, 𝔼 w : Fin (H * (Fintype.card K * Fintype.card X)) → Offer X K 𝕂,
          ((univ.filter fun y => P σ y ∧ W.pick (P σ) (Q σ) w y = none).card : ℝ)) ≤
            ξ * Fintype.card X := by
  obtain ⟨H, M₀, hH, h⟩ :=
    choose_packing_of_err d m hm ((↑(d + 1) : ℝ) * C) hc hξ
  refine ⟨H, M₀, hH, ?_⟩
  intro X D K 𝕂 S _ _ _ _ _ _ _ _ _ _ _ _ W P Q hD hK hM hX hp hl
  apply h W P Q hD hK hM hX
  rw [← hD]
  exact W.expect_err_le P Q hp hl

/-- Express the count estimate as a uniform probability over the points. -/
theorem unmatched_mean_le {X D K 𝕂 S : Type} [Zero 𝕂] [Zero K] [Fintype X] [Fintype D]
    [Fintype K] [Fintype 𝕂] [Fintype S] [DecidableEq X] [DecidableEq D]
    [DecidableEq K] [DecidableEq 𝕂] (W : Web X D 𝕂) (P : S → X → Prop)
    (Q : S → D → X → Shade K 𝕂 → Prop) {t : ℕ} {ξ : ℝ}
    (hX : 0 < Fintype.card X)
    (h : (𝔼 σ, 𝔼 w : Fin t → Offer X K 𝕂,
      ((univ.filter fun y => P σ y ∧ W.pick (P σ) (Q σ) w y = none).card : ℝ)) ≤
        ξ * Fintype.card X) :
    (𝔼 σ, 𝔼 w : Fin t → Offer X K 𝕂, 𝔼 y,
      if P σ y ∧ W.pick (P σ) (Q σ) w y = none then (1 : ℝ) else 0) ≤ ξ := by
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < Fintype.card X by positivity)
  rw [mul_comm _ ξ]
  refine le_trans (le_of_eq ?_) h
  rw [mul_expect]
  apply expect_congr rfl
  intro σ _
  rw [mul_expect]
  apply expect_congr rfl
  intro w _
  rw [Fintype.card_mul_expect, sum_boole]

/-- The uniform horizon in normalized form. -/
theorem choose_packing_mean (d m : ℕ) (hm : 0 < m) (C : ℝ)
    {c ξ : ℝ} (hc : 0 < c) (hξ : 0 < ξ) :
    ∃ H M₀ : ℕ, 0 < H ∧
      ∀ {X D K 𝕂 S : Type} [Zero 𝕂] [Zero K] [Fintype X] [Fintype D] [Fintype K]
        [Fintype 𝕂] [Fintype S] [Nonempty S] [DecidableEq X] [DecidableEq D]
        [DecidableEq K] [DecidableEq 𝕂] (W : Web X D 𝕂) (P : S → X → Prop)
        (Q : S → D → X → Shade K 𝕂 → Prop),
        Fintype.card D = d → Fintype.card K = m →
        M₀ ≤ Fintype.card 𝕂 → Fintype.card 𝕂 ≤ Fintype.card X →
        (𝔼 y, 𝔼 σ, W.pointCost (P σ) (Q σ) (c * Fintype.card 𝕂) y) ≤
          C * Fintype.card 𝕂 →
        (∀ a, (𝔼 y, 𝔼 z, 𝔼 σ, W.lineCost (P σ) (Q σ) (c * Fintype.card 𝕂) a y z) ≤
          C * Fintype.card 𝕂) →
        (𝔼 σ, 𝔼 w : Fin (H * (Fintype.card K * Fintype.card X)) → Offer X K 𝕂, 𝔼 y,
          if P σ y ∧ W.pick (P σ) (Q σ) w y = none then (1 : ℝ) else 0) ≤ ξ := by
  obtain ⟨H, M₀, hH, h⟩ := choose_packing d m hm C hc hξ
  refine ⟨H, M₀, hH, ?_⟩
  intro X D K 𝕂 S _ _ _ _ _ _ _ _ _ _ _ _ W P Q hD hK hM hX hp hl
  exact W.unmatched_mean_le P Q (Fintype.card_pos.trans_le hX)
    (h W P Q hD hK hM hX hp hl)

end ACPD.General.Web
