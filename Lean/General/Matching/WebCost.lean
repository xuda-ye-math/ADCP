import General.Matching.Web

/-!
# Local degree costs for the parallel classes

Point costs count admissible shades. Line costs use the parametrization through
an arbitrary point on the line. Both costs vanish at deleted vertices.
-/

noncomputable section
namespace ADCP.General.Web
open Finset
open scoped Classical BigOperators

variable {X D K 𝕂 : Type} [Zero 𝕂] [Fintype K] [Fintype 𝕂]
variable (W : Web X D 𝕂) (P : X → Prop) (Q : D → X → Shade K 𝕂 → Prop) (D₀ : ℝ)

def pointCost (y : X) : ℝ :=
  if P y then (((univ.filter (W.pass Q y)).card : ℝ) - D₀)^2 else 0

def lineCost (a : D) (y : X) (z : Shade K 𝕂) : ℝ :=
  if Q a (W.root a y) z then
    (((univ.filter fun t : 𝕂 => P (W.step a y t) ∧ W.pass Q (W.step a y t) z).card : ℝ)
      - D₀)^2
  else 0

end ADCP.General.Web
