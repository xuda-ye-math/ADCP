import General.Matching.WebPick
import General.Policy.Rules
import General.Actions.Movement

/-!
# Query sets `Q(Y)` and the finite output alphabet (Section 5.3, Lemma 10)

Only a line vertex in the second (backup) matching reads the table. Projecting
the line vertices of the backward dependency closure to their tested blocks
`ν_a(Y, κ, w)` yields the query set `Q(Y)` determined before reading the table.
-/

noncomputable section
namespace ADCP.General
open Finset
open scoped Classical BigOperators

/-- Encode a color triple using only the palette W. Values outside W are
sent to a fixed member of W before encoding. -/
theorem exists_encode (K : Type) [Fintype K] {𝕂 : Type} {W : Finset 𝕂}
    (L : ℕ) (hW : W.Nonempty) :
    ∃ encode : Paint K 𝕂 L → Fin (Fintype.card K * W.card * L),
      Set.InjOn encode {z | z.2.1 ∈ W} := by
  obtain ⟨w, hw⟩ := hW
  let f : 𝕂 → ↥W := fun x => if hx : x ∈ W then ⟨x, hx⟩ else ⟨w, hw⟩
  let e : (K × ↥W × Fin L) ≃ Fin (Fintype.card K * W.card * L) :=
    Fintype.equivFinOfCardEq (by simp [mul_assoc])
  refine ⟨fun z => e (z.1, f z.2.1, z.2.2), ?_⟩
  rintro ⟨i, x, a⟩ hx ⟨j, y, b⟩ hy he
  change x ∈ W at hx
  change y ∈ W at hy
  simpa [f, hx, hy] using e.injective he

namespace Web

/-- All vertices inspected when deciding the shade of a point. -/
def dependencies {X D K 𝕂 : Type} [Zero 𝕂] [Zero K]
    [Fintype X] [Fintype D] [Fintype K] [Fintype 𝕂]
    [DecidableEq X] [DecidableEq D] [DecidableEq K] [DecidableEq 𝕂]
    {t : ℕ} (W : Web X D 𝕂) (γ : Fin t → Offer X K 𝕂) (Y : X) : Finset (Vertex X D K 𝕂) :=
  (W.system K).deps γ (.inl Y)

end Web

namespace Frame

variable {F K 𝕂 : Type} {L t : ℕ} [Field F] [AddCommGroup K] [Module F K]
    [Field 𝕂] [Algebra F 𝕂] [Fintype F] [Fintype K] [Fintype 𝕂]
    [DecidableEq F] [DecidableEq K] [DecidableEq 𝕂]
variable (g : Frame F K 𝕂)

/-- Every line test uses just one probe block, regardless of the contents of the table. -/
def query (γ : Fin t → Web.Offer (State K 𝕂 L) K 𝕂) (Y : State K 𝕂 L) : Finset (K × 𝕂) :=
  ((g.web L).dependencies γ Y).toRight.image fun v =>
    g.capture v.1 v.2.1 v.2.2.1 v.2.2.2

lemma capture_mem_query {γ : Fin t → Web.Offer (State K 𝕂 L) K 𝕂}
    {Y Z : State K 𝕂 L} {a : Dir F K} {z : Shade K 𝕂}
    (h : .inr (a, Z, z) ∈ (g.web L).dependencies γ Y) :
    g.capture a Z z.1 z.2 ∈ g.query γ Y :=
  mem_image.mpr ⟨(a, Z, z), mem_toRight.mpr h, rfl⟩

theorem pick_backup_congr (u : Flags K 𝕂) (W : Finset 𝕂)
    (γ : Fin t → Web.Offer (State K 𝕂 L) K 𝕂) (Y : State K 𝕂 L)
    {U U' : Mask (K × 𝕂) F L} (h : ∀ j ∈ g.query γ Y, U j = U' j) :
    (g.web L).pick (backup u) (g.nextLine u W U) γ Y =
      (g.web L).pick (backup u) (g.nextLine u W U') γ Y := by
  apply Web.pick_congr
  rintro (Z | ⟨a, Z, z⟩) hv
  · simp only [Web.inl_mem_live]
  · rw [Web.inr_mem_live, Web.inr_mem_live]
    unfold nextLine
    rw [h _ (g.capture_mem_query hv)]

lemma card_query_le (γ : Fin t → Web.Offer (State K 𝕂 L) K 𝕂) (Y : State K 𝕂 L) :
    (g.query γ Y).card ≤ ((g.web L).dependencies γ Y).card :=
  card_image_le.trans card_toRight_le

/-- The expected number of queried blocks `𝔼[|Q(Y)|]` is bounded by the finite query
constant `exp((r + 1) s₁)` independent of the extension-field order `M = |𝕂|` and the
second-label alphabet size `L` (Section 5.3, Lemma 10, where the paper sharpens this to
`C₁ = (r / (r + 1)) (exp((r + 1) s₁) - 1)`). -/
theorem expect_card_query_le {s₁ : ℕ}
    (ht : t ≤ s₁ * (Fintype.card K * Fintype.card (State K 𝕂 L))) :
    (𝔼 γ : Fin t → Web.Offer (State K 𝕂 L) K 𝕂, 𝔼 Y, ((g.query γ Y).card : ℝ)) ≤
      Real.exp (((Fintype.card (Dir F K) : ℝ) + 1) * s₁) := by
  rw [expect_comm]
  rcases (univ : Finset (State K 𝕂 L)).eq_empty_or_nonempty with he | hn
  · rw [he, expect_empty]
    exact (Real.exp_pos _).le
  refine expect_le hn fun Y _ => ?_
  refine le_trans ?_ ((g.web L).expect_card_deps_le ht Y)
  exact expect_le_expect fun γ _ => Nat.cast_le.mpr (g.card_query_le γ Y)

end Frame
end ADCP.General
