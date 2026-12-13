import General.Matching.Base

/-!
# Abstract parallel classes of lines (Section 4.3)

Use one potential linear hypergraph for either matching. A vertex is a point
or a line of a specified direction carrying a shade `(κ, w) : Shade K 𝕂`.
Only offers with zero final pad are eligible, making the padded offer count
`(|K| · |X|) (|K| · |𝕂|)`, matching Section 3's `Π = b_* N M`.
-/

noncomputable section
namespace ACPD.General
open Finset
open scoped Classical BigOperators

structure Web (X D 𝕂 : Type) [Zero 𝕂] where
  root : D → X → X
  step : D → X → 𝕂 → X
  stay : ∀ a y, step a y 0 = y
  same : ∀ a y t, root a (step a y t) = root a y
  inj : ∀ a y, Function.Injective (step a y)
  onto : ∀ a y z, root a z = root a y → ∃ t, step a y t = z
  cross : ∀ {a b x y}, a ≠ b → root a x = root a y → root b x = root b y → x = y
  fixed : ∀ a y, root a (root a y) = root a y

namespace Web

abbrev Vertex (X D K 𝕂 : Type) := X ⊕ D × X × Shade K 𝕂
abbrev Offer (X K 𝕂 : Type) := X × Shade K 𝕂 × K

variable {X D K 𝕂 : Type} [Zero 𝕂] [Zero K] [Fintype X] [Fintype D] [Fintype K] [Fintype 𝕂]
    [DecidableEq X] [DecidableEq D] [DecidableEq K] [DecidableEq 𝕂]

variable (W : Web X D 𝕂)

def vertices (K : Type) [Fintype K] [DecidableEq K] : Finset (Vertex X D K 𝕂) :=
  univ.filter fun v => Sum.elim (fun _ => True) (fun l => W.root l.1 l.2.1 = l.2.1) v

def pins (e : Offer X K 𝕂) : Finset (Vertex X D K 𝕂) :=
  insert (.inl e.1) (univ.image fun a : D => .inr (a, W.root a e.1, e.2.1))

def live (P : X → Prop) (Q : D → X → Shade K 𝕂 → Prop) : Finset (Vertex X D K 𝕂) :=
  (W.vertices K).filter fun v => Sum.elim P (fun l => Q l.1 l.2.1 l.2.2) v

def pass (Q : D → X → Shade K 𝕂 → Prop) (y : X) (w : Shade K 𝕂) :=
  ∀ a, Q a (W.root a y) w

end Web
end ACPD.General
