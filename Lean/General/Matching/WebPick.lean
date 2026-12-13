import General.Matching.WebSystem
import ADCP.Packing.Schedule

/-!
# Decisions of the matching on a web

A selected shade passes every line test. No other point on any of its
lines can select the same shade. The search depends on the history alone.
-/

noncomputable section
namespace ADCP.General.Web
open Finset
open scoped Classical BigOperators

variable {X D K 𝕂 : Type} [Zero 𝕂] [Fintype X] [Fintype D] [Fintype K] [Fintype 𝕂]
    [DecidableEq X] [DecidableEq D] [DecidableEq K] [DecidableEq 𝕂]
variable (W : Web X D 𝕂) {P : X → Prop} {Q : D → X → Shade K 𝕂 → Prop}

theorem pins_subset_live_iff {e : Offer X K 𝕂} :
    W.pins e ⊆ W.live P Q ↔ P e.1 ∧ W.pass Q e.1 e.2.1 := by
  constructor
  · intro h
    exact ⟨W.inl_mem_live.mp (h (W.inl_mem_pins.mpr rfl)), fun a =>
      (W.inr_mem_live.mp (h (W.inr_mem_pins.mpr ⟨rfl, rfl⟩))).2⟩
  · rintro ⟨hp, hl⟩ (y | ⟨a, y, z⟩) hv
    · rwa [W.inl_mem_live, ← W.inl_mem_pins.mp hv]
    · obtain ⟨rfl, rfl⟩ := W.inr_mem_pins.mp hv
      exact W.inr_mem_live.mpr ⟨W.fixed _ _, hl a⟩

variable [Zero K] {t : ℕ} {w : Fin t → Offer X K 𝕂} {y y' : X} {z : Shade K 𝕂}

theorem mem_active {e : Offer X K 𝕂} :
    e ∈ (W.system K).active (W.live P Q) ↔ e.2.2 = 0 ∧ P e.1 ∧ W.pass Q e.1 e.2.1 := by
  rw [Packing.System.mem_active]
  exact and_congr mem_potential W.pins_subset_live_iff

/-- The shade selected through a point by the common offer history. -/
def pick (P : X → Prop) (Q : D → X → Shade K 𝕂 → Prop) (w : Fin t → Offer X K 𝕂)
    (y : X) : Option (Shade K 𝕂) :=
  ((W.system K).choice (W.live P Q) w (.inl y)).map fun e => e.2.1

theorem pick_eq_some_iff :
    W.pick P Q w y = some z ↔ (y, z, 0) ∈ (W.system K).picked (W.live P Q) w := by
  rw [pick, Option.map_eq_some_iff]
  constructor
  · rintro ⟨⟨x, u, p⟩, hc, rfl⟩
    obtain ⟨he, hv⟩ := ((W.system K).choice_eq_some_iff _ _ _ _).mp hc
    have hx : x = y := W.inl_mem_pins.mp hv
    have hp : p = 0 :=
      (W.mem_active.mp ((W.system K).picked_subset_active _ _ he)).1
    rwa [← hx, ← hp]
  · intro he
    exact ⟨(y, z, 0), ((W.system K).choice_eq_some_iff _ _ _ _).mpr
      ⟨he, W.inl_mem_pins.mpr rfl⟩, rfl⟩

theorem pick_some_spec (h : W.pick P Q w y = some z) : P y ∧ W.pass Q y z :=
  (W.mem_active.mp ((W.system K).picked_subset_active _ _ (W.pick_eq_some_iff.mp h))).2

/-- Through a fixed line, a shade can be selected at only one point. -/
theorem pick_inj {a : D} (h : W.root a y = W.root a y')
    (hy : W.pick P Q w y = some z) (hy' : W.pick P Q w y' = some z) : y = y' := by
  let v : Vertex X D K 𝕂 := .inr (a, W.root a y', z)
  have h₁ := ((W.system K).choice_eq_some_iff (W.live P Q) w v (y, z, 0)).mpr
    ⟨W.pick_eq_some_iff.mp hy, W.inr_mem_pins.mpr ⟨h, rfl⟩⟩
  have h₂ := ((W.system K).choice_eq_some_iff (W.live P Q) w v (y', z, 0)).mpr
    ⟨W.pick_eq_some_iff.mp hy', W.inr_mem_pins.mpr ⟨rfl, rfl⟩⟩
  exact congrArg Prod.fst (Option.some.inj (h₁.symm.trans h₂))

theorem inl_mem_play :
    Sum.inl y ∈ (W.system K).play (W.live P Q) w ↔ P y ∧ W.pick P Q w y = none := by
  rw [Packing.System.mem_play_iff_choice_none, W.inl_mem_live, pick, Option.map_eq_none_iff]

theorem card_unmatched_le (P : X → Prop) (Q : D → X → Shade K 𝕂 → Prop)
    (w : Fin t → Offer X K 𝕂) :
    (univ.filter fun y => P y ∧ W.pick P Q w y = none).card ≤
      ((W.system K).play (W.live P Q) w).card := by
  refine card_le_card_of_injOn Sum.inl ?_ Sum.inl_injective.injOn
  exact fun _ hy => W.inl_mem_play.mpr (mem_filter.mp hy).2

theorem pick_congr {P' : X → Prop} {L' : D → X → Shade K 𝕂 → Prop}
    (h : ∀ v ∈ (W.system K).deps w (.inl y), v ∈ W.live P Q ↔ v ∈ W.live P' L') :
    W.pick P Q w y = W.pick P' L' w y := by
  unfold pick
  rw [(W.system K).choice_congr _ _ _ _ h]

/-- A bounded multiple of the time scale has bounded mean search size,
uniformly in the line length, point count and number of shades. -/
theorem expect_card_deps_le {H : ℕ} (ht : t ≤ H * (Fintype.card K * Fintype.card X))
    (y : X) :
    (𝔼 w : Fin t → Offer X K 𝕂, (((W.system K).deps w (.inl y)).card : ℝ)) ≤
      Real.exp (((Fintype.card D : ℝ) + 1) * H) := by
  let _ : Nonempty X := ⟨y⟩
  have h := (W.system K).expect_card_deps_le t (.inl y)
  have hL : 0 < (↑(Fintype.card K * Fintype.card 𝕂) : ℝ) := by positivity
  rw [card_offer, Nat.cast_mul (Fintype.card K * Fintype.card X),
    mul_div_mul_right _ _ hL.ne', Nat.cast_add, Nat.cast_one] at h
  exact h.trans (Packing.finite_growth (by positivity) (by positivity) ht)

end ADCP.General.Web
