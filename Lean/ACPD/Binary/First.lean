import ACPD.Binary.Palette

noncomputable section
open Cone Finset
open scoped Classical
namespace ACPD.Palette

variable {K W : Type} [Field K] [Fintype K] [DecidableEq K] [AddCommGroup W] [Fintype W]

/-- Normal source-color pairs whose primary move is allowed and whose label is in S. -/
def firstSet (S : Finset W) (B : Act K W → Bool) : Finset (Point K W × Color K W) :=
  univ.filter fun p => GoodFor p.1 p.2 ∧ p.2.w ∈ S ∧ B (preferred p.1 p.2) = false

end ACPD.Palette
