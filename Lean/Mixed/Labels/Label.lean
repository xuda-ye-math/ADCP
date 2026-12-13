import General.Actions.Interface
import Mixed.Product.Basic

/-!
# Two-part labeling `(P, χ)` on a graph factor (Section 5.1)

A token `(δ, s) : Token F L` records a nonzero first-label increment `δ ∈ Fˣ`
and a second label `s ∈ Fin L` at the neighbor. Distinct tokens at `x` yield
distinct joint labels `(P(y), χ(y))`, giving `u_*(P, χ) ≤ u(P, χ)` (eq. (5.3) (`eq:capacity`)).
-/

noncomputable section
namespace ADCP.Mixed
open Finset General
open scoped Classical BigOperators

/-- A label pair `(P, χ)` in `F × Fin L` on the vertices of `H` (Section 5.1). -/
structure Label (H : Factor) (F : Type) (L : ℕ) where
  phase : H.V → F
  label : H.V → Fin L

variable {H A B : Factor} {F : Type} [Field F] [Fintype F] [DecidableEq F] {L : ℕ}

namespace Label

variable (ψ : Label H F L)

def seen (x : H.V) : Finset (Token F L) :=
  univ.filter fun a => ∃ y, H.G.Adj x y ∧
    ψ.phase y = ψ.phase x + (a.1 : F) ∧ ψ.label y = a.2

lemma mem_seen {x : H.V} {a : Token F L} :
    a ∈ ψ.seen x ↔ ∃ y, H.G.Adj x y ∧
      ψ.phase y = ψ.phase x + (a.1 : F) ∧ ψ.label y = a.2 := by
  simp only [seen, mem_filter, mem_univ, true_and]

/-- Mean seen count `u_*(P, χ) = 𝔼_x[∑_{δ ∈ Fˣ} |V_δ(x)|]` (Section 5.1, eq. (5.2) (`eq:two`)). -/
def weight : ℝ := 𝔼 x, ((ψ.seen x).card : ℝ)

lemma weight_le_joint : ψ.weight ≤ H.weight (fun x => (ψ.phase x, ψ.label x)) := by
  refine expect_le_expect fun x _ => Nat.cast_le.mpr ?_
  let f := fun a : Token F L => (ψ.phase x + (a.1 : F), a.2)
  have hf : Function.Injective f := by
    intro a b h
    exact Prod.ext (Units.ext (add_left_cancel (Prod.mk.inj h).1)) (Prod.mk.inj h).2
  rw [← card_image_of_injective _ hf]
  refine card_le_card fun a ha => ?_
  obtain ⟨c, hc, rfl⟩ := mem_image.mp ha
  obtain ⟨y, hy, hp, hl⟩ := ψ.mem_seen.mp hc
  exact mem_image.mpr ⟨y, mem_filter.mpr ⟨mem_univ _, hy⟩, Prod.ext hp hl⟩

end Label

def HasLabel (H : Factor) (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (L : ℕ) (u : ℝ) : Prop :=
  ∃ ψ : Label H F L, u ≤ ψ.weight

namespace HasLabel

variable {u v : ℝ}

lemma mono (hd : HasLabel H F L u) (h : v ≤ u) : HasLabel H F L v := by
  obtain ⟨ψ, hψ⟩ := hd
  exact ⟨ψ, h.trans hψ⟩

lemma of_similar (h : A.Similar B) (hd : HasLabel A F L u) : HasLabel B F L u := by
  obtain ⟨e⟩ := h
  obtain ⟨ψ, hψ⟩ := hd
  let ψ' : Label B F L := ⟨fun x => ψ.phase (e.symm x), fun x => ψ.label (e.symm x)⟩
  refine ⟨ψ', hψ.trans ?_⟩
  have he : ψ.weight = 𝔼 x : B.V, ((ψ.seen (e.symm x)).card : ℝ) :=
    (Fintype.expect_equiv e.symm.toEquiv _ _ (fun _ => rfl)).symm
  rw [he]
  refine expect_le_expect fun x _ => Nat.cast_le.mpr (card_le_card fun c hc => ?_)
  obtain ⟨y, hy, hp, hl⟩ := ψ.mem_seen.mp hc
  refine ψ'.mem_seen.mpr ⟨e y, ?_, ?_, ?_⟩
  · exact e.symm.map_adj_iff.mp (by simpa using hy)
  · simpa [ψ'] using hp
  · simpa [ψ'] using hl

end HasLabel
end ADCP.Mixed
