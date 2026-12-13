import General.Actions.Recode
import General.Powers.LiftBase

/-!
# The law of a single table block

Multiply all phases by a random nonzero scalar and permute the labels
independently at each original phase. Translation of the permutations away
from the current phase shifts all proposed label differences equally.
-/

noncomputable section
namespace ADCP.General.Labels
open Finset
open Power (Vec)
open scoped Classical BigOperators

variable {V F : Type} {b L : ℕ} [Field F] [DecidableEq F]
variable (D : Labels V F b L) (G : SimpleGraph V)

def recolor (π : Code F L) : Labels V F b L :=
  ⟨fun x => (π.1 : F) * D.phase x, fun x => π.2 (D.phase x) (D.label x)⟩

variable [Fintype F]

def offers (π : Code F L) (x : Vec V b) : Finset (Token F L) :=
  (D.seen G x).image fun a =>
    (π.1 * a.1, π.2 (D.phase x + (a.1 : F)) a.2 - (D.recolor π).label x)

lemma realize_offer (π : Code F L) (x : Vec V b) {c : Token F L} (hc : c ∈ D.offers G π x) :
    ∃ y, Power.Adj G x y ∧
      (D.recolor π).phase y = (D.recolor π).phase x + (c.1 : F) ∧
      (D.recolor π).label y - (D.recolor π).label x = c.2 := by
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hc
  obtain ⟨y, hy, hp, hl⟩ := (D.mem_seen G).mp ha
  exact ⟨y, hy, by simp [recolor, hp, mul_add], by simp [recolor, hp, hl]⟩

def block (s : Vec V b × Code F L) : Finset (Token F L) := D.offers G s.2 s.1

variable [NeZero L]

/-- All tokens have the same permission probability, determined by the mean size. -/
theorem block_law [Fintype V] (a : Token F L) :
    (𝔼 s, if a ∈ D.block G s then (1 : ℝ) else 0) = D.weight G / capacity F L := by
  rw [← univ_product_univ, expect_product, weight, expect_div]
  exact expect_congr rfl fun x _ =>
    recodeSet_law (D.phase x) (D.label x) (D.seen G x) a

end ADCP.General.Labels
