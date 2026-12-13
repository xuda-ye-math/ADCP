import General.Primary.MeanDegree
import General.Backup.MeanDegree
import General.Matching.Average
import General.Counting.RecordBase

/-!
# Taking both matchings with uniform time scales (Section 4.3, Lemmas 7 and 10)

Both the first (primary) and second (backup) matchings are run on the full affine
state space `Ω = State K 𝕂 L` (without projecting out the short coordinate `c ∈ U^K`
in the first stage), since both offer horizons `s₀` and `s₁` are independent of
`M = |𝕂|`, `L`, and the input block distributions.
-/

noncomputable section
namespace ACPD.General.Frame
open Finset
open scoped Classical BigOperators

variable {F K A B C : Type} [Field F] [AddCommGroup K] [Module F K] [Fintype K] [DecidableEq K]
   [Fintype F] [DecidableEq F] [Fintype A] [Nonempty A] [Fintype B] [Nonempty B]
   [Fintype C] [Nonempty C] {L : ℕ} [NeZero L]

theorem ind_of_ite (p : Prop) [Decidable p] : (if p then (1:ℝ) else 0) = Tests.ind p := by
  by_cases h : p <;> simp [Tests.ind, h]

section
variable {𝕂 : Type} [Field 𝕂] [Algebra F 𝕂] [Fintype 𝕂] [DecidableEq 𝕂]

def goodHistories (g : Frame F K 𝕂) (f : A → Prop) (b : B → Prop) (P : K × 𝕂 → C → Finset (Token F L))
    (W₀ W : Finset 𝕂) (ξ : ℝ) (t₀ t₁ : ℕ) : Prop :=
    (𝔼 s : Trial K 𝕂 A B C, 𝔼 w₀ : History K 𝕂 L t₀, 𝔼 Y,
      Tests.ind (g.primary (flags f b s) Y ∧ g.firstPick (flags f b s) W₀ w₀ Y = none)) ≤ ξ ∧
    (𝔼 s : Trial K 𝕂 A B C, 𝔼 w₁ : History K 𝕂 L t₁, 𝔼 Y,
      Tests.ind (backup (flags f b s) Y ∧ g.nextPick (flags f b s) W w₁ (table P s) Y = none)) ≤ ξ

end

variable [CharP F 2] {τ ξ : ℝ}

/-- Both time scales are fixed before the extension, the short alphabet
and any of the input distributions. -/
theorem choose_both (hm : 3 ≤ Fintype.card K) (ht₀ : 0 < τ) (ht : τ < 1) (hξ : 0 < ξ) :
    ∃ s₁ M₀ : ℕ, ∀ {𝕂 : Type} [Field 𝕂] [Algebra F 𝕂] [Fintype 𝕂] [DecidableEq 𝕂]
      (g : Frame F K 𝕂) (W₀ W : Finset 𝕂),
      M₀ ≤ Fintype.card 𝕂 →
      W.card = ⌊ratio (Fintype.card K) τ * Fintype.card 𝕂⌋₊ →
      W₀.card = ⌊ratio (Fintype.card K) τ * Fintype.card 𝕂 *
        (1-markRate (Fintype.card K))^(Fintype.card Fˣ - 1)⌋₊ →
      ∀ {L : ℕ} [NeZero L] {A B C : Type} [Fintype A] [Nonempty A] [Fintype B] [Nonempty B]
        [Fintype C] [Nonempty C] {f : A → Prop} {b : B → Prop}
        {P : K × 𝕂 → C → Finset (Token F L)},
      (𝔼 s, Tests.ind (f s)) = markRate (Fintype.card K) →
      (𝔼 s, Tests.ind (b s)) = 1 - ratio (Fintype.card K) τ →
      (∀ j e, (𝔼 s, Tests.ind (e ∈ P j s)) = τ) →
      ∃ t₀ t₁ : ℕ, t₁ ≤ s₁ * (Fintype.card K * Fintype.card (State K 𝕂 L)) ∧
        g.goodHistories f b P W₀ W ξ t₀ t₁ := by
  let m := Fintype.card K
  let r := Fintype.card (Dir F K)
  let T := Fintype.card Fˣ
  let c₀ := firstRate F K τ
  let c₁ := backupRate m T τ
  let K₀ := Tests.costFactor m (width F K)
  let K₁ := backupCost m T
  have hc₀ : 0 < c₀ := firstRate_pos F hm ht
  have hc₁ : 0 < c₁ := backupRate_pos hm ht
  have hK₀ : 0 ≤ K₀ := Tests.costFactor_nonneg _ _
  have hK₁ : 0 ≤ K₁ := backupCost_nonneg _ _
  obtain ⟨s₀,M₀,_,h₀⟩ := Web.choose_packing_mean r m Fintype.card_pos
    (K₀ + ((m:ℝ) + |c₀|)^2) hc₀ hξ
  obtain ⟨s₁,M₁,_,h₁⟩ := Web.choose_packing_mean r m Fintype.card_pos
    (K₁ + ((m:ℝ) + |c₁|)^2) hc₁ hξ
  refine ⟨s₁,max M₀ M₁,?_⟩
  intro 𝕂 _ _ _ _ g W₀ W hM hW hW₀ L _ A B C _ _ _ _ _ _ f b P hf hb hP
  let U := fun s : Trial K 𝕂 A B C => flags f b s
  let P₀ := fun s (Y : State K 𝕂 L) => g.primary (U s) Y
  let L₀ := fun s => fun a (Y : State K 𝕂 L) z => g.firstLine (U s) W₀ a Y z
  let P₁ := fun s (Y : State K 𝕂 L) => backup (U s) Y
  let L₁ := fun s => g.nextLine (U s) W (table P s)
  have hXM := state_ge K 𝕂 L
  let n := m * Fintype.card (State K 𝕂 L)
  refine ⟨s₀*n, s₁*n, le_rfl, ?_, ?_⟩
  · simpa only [ind_of_ite] using h₀ (g.web L) P₀ L₀ rfl rfl (le_trans (le_max_left _ _) hM) hXM
      (g.pointAverage P₀ L₀ hK₀ (g.firstPointCost hf hb hm ht W₀ hW₀))
      (fun a => g.lineAverage P₀ L₀ hK₀ a (g.firstLineCost hf hb hm ht W₀ a))
  · simpa only [ind_of_ite] using h₁ (g.web L) P₁ L₁ rfl rfl (le_trans (le_max_right _ _) hM) hXM
      (g.pointAverage P₁ L₁ hK₁ (g.backup_pointCost_le hm ht₀ ht hf hb hP hW))
      (fun a => g.lineAverage P₁ L₁ hK₁ a
        (g.backup_lineCost_le (W := W) hm ht₀ ht hf hb hP a))

end ACPD.General.Frame
