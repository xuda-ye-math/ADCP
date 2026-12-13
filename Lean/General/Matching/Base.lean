import General.Actions.Interface
import ADCP.Packing.History

/-!
# Finite-field lines and distinct slopes (Section 4.2)

`F` is the base field of order `Q = 2^t`, `K` is an `ℓ₀`-dimensional `F`-subspace
indexing `m = Q^{ℓ₀}` rows, and `𝕂` is an extension field of `F` of order `M = Q^e`.
Each row of a long coordinate `z ∈ Z = (𝕂²)^K` carries two entries in `𝕂`. A line
`ℓ_a(z) = z + A_a 𝕂` varies only row `i` along slope `λ_a = i + ζ δ`, keeping the
offset `h ∈ K` and short coordinates `c ∈ U^K` (`U = Fin L`) fixed.
-/

noncomputable section
namespace ADCP.General
open Finset
open scoped Classical BigOperators

/-- Direction `a = (i, δ) ∈ A = K × Fˣ` (Section 4.2, eq. (4.5) (`eq:slopes`)). -/
abbrev Dir (F K : Type) [Field F] := K × Fˣ
/-- Long coordinate space `Z = (𝕂²)^K` (Section 4.2, eq. (4.6) (`eq:states`)). -/
abbrev Plane (K 𝕂 : Type) := K → 𝕂 × 𝕂
/-- Full affine state space `Ω = K × Z × U^K` with `U = Fin L` (Section 4.2, eq. (4.6) (`eq:states`)). -/
abbrev State (K 𝕂 : Type) (L : ℕ) := K × Plane K 𝕂 × (K → Fin L)
abbrev Shade (K 𝕂 : Type) := K × 𝕂
abbrev Place (K 𝕂 : Type) := K × Plane K 𝕂
/-- Output color triple in `K × 𝕂 × U` (restricted to `K × W × U` in Section 4.3). -/
abbrev Paint (K 𝕂 : Type) (L : ℕ) := K × 𝕂 × Fin L

/-- Embedding `K ↪ 𝕂` and slope generator `ζ ∈ 𝕂 \ K` (Section 4.2). -/
structure Frame (F K 𝕂 : Type) [Field F] [AddCommGroup K] [Module F K]
    [Field 𝕂] [Algebra F 𝕂] where
  emb : K →ₗ[F] 𝕂
  inj : Function.Injective emb
  ζ : 𝕂
  outside : ζ ∉ LinearMap.range emb

namespace Frame
variable {F K 𝕂 : Type} {L : ℕ} [Field F] [AddCommGroup K] [Module F K]
    [Field 𝕂] [Algebra F 𝕂]

variable (g : Frame F K 𝕂)

/-- Direction slope `λ_a = i + ζ δ ∈ 𝕂` (Section 4.2, eq. (4.5) (`eq:slopes`)). -/
def slope (a : Dir F K) : 𝕂 := g.emb a.1 + g.ζ * algebraMap F 𝕂 (a.2 : F)

/-- Mated direction `b_κ(a) = (i + κ / δ, δ)` (Section 4.3, eq. (4.19) (`eq:mate`)). -/
def mate (κ : K) (a : Dir F K) : Dir F K :=
  (a.1 + (↑(a.2⁻¹) : F) • κ, a.2)

variable [Fintype K]

/-- First row-sum functional `Σ₁ z = ∑_{i ∈ K} u_i` (Section 4.2). -/
def sum₁ (z : Plane K 𝕂) : 𝕂 := ∑ i, (z i).1
/-- Second row-sum functional `Σ₂ z = ∑_{i ∈ K} v_i` (Section 4.2). -/
def sum₂ (z : Plane K 𝕂) : 𝕂 := ∑ i, (z i).2
/-- Compatibility alias for `sum₁` (`Σ₁`). -/
abbrev sx (z : Plane K 𝕂) : 𝕂 := sum₁ z
/-- Compatibility alias for `sum₂` (`Σ₂`). -/
abbrev sy (z : Plane K 𝕂) : 𝕂 := sum₂ z
/-- Line invariant `f_a(z) = Σ₂ z - λ_a Σ₁ z` (Section 4.2, eq. (4.9) (`eq:single`)). -/
def label (a : Dir F K) (z : Plane K 𝕂) : 𝕂 := sum₂ z - g.slope a * sum₁ z

/-- Double-center step `x_b = (w - f_a(z)) / (λ_b - λ_a)` (Section 4.2, eq. (4.10) (`eq:double`)). -/
def dist (a b : Dir F K) (z : Plane K 𝕂) (w : 𝕂) : 𝕂 :=
  (w - g.label a z) / (g.slope b - g.slope a)

variable [DecidableEq K]

/-- Single-row line vector `A_a x ∈ Z` (Section 4.2). -/
def axis (a : Dir F K) (x : 𝕂) : Plane K 𝕂 :=
  Pi.single a.1 (x, g.slope a * x)

/-- Single center `C_a(z) = z - A_a(Σ₁ z)` (Section 4.2, eq. (4.9) (`eq:single`)). -/
def center (a : Dir F K) (z : Plane K 𝕂) : Plane K 𝕂 :=
  z - g.axis a (sum₁ z)

/-- Double center `C_{ab}(z, w) = C_a(z + A_b x_b)` (Section 4.2, eq. (4.10) (`eq:double`)). -/
def joint (a b : Dir F K) (z : Plane K 𝕂) (w : 𝕂) : Plane K 𝕂 :=
  g.center a (z + g.axis b (g.dist a b z w))

def slide (a : Dir F K) (Y : State K 𝕂 L) (x : 𝕂) : State K 𝕂 L :=
  (Y.1, Y.2.1 + g.axis a x, Y.2.2)

def line (a : Dir F K) (Y : State K 𝕂 L) : State K 𝕂 L :=
  (Y.1, g.center a Y.2.1, Y.2.2)

def hit [NeZero L] (a : Dir F K) (Y : State K 𝕂 L) (x : 𝕂) (s : Fin L) : State K 𝕂 L :=
  (Y.1 + (a.2 : F) • a.1, Y.2.1 + g.axis a x, Y.2.2 + Pi.single a.1 s)

/-- Owning block `ν(a, x, s) = (i, x / δ)` (Section 4.2, eq. (4.8) (`eq:owner`)). -/
def block (a : Dir F K) (x : 𝕂) : K × 𝕂 :=
  (a.1, x / algebraMap F 𝕂 (a.2 : F))

/-- Tested block `ν_a(Y, κ, w) = (i + κ / δ, (w - f_a(z)) / κ)` (Section 4.3, eq. (4.21) (`eq:test-block`)). -/
def capture (a : Dir F K) (Y : State K 𝕂 L) (κ : K) (w : 𝕂) : K × 𝕂 :=
  ((mate κ a).1, (w - g.label a Y.2.1) / g.emb κ)

/-- Proposed color `(h, f_a(z), ∑_{k ≠ i} c_k)` (Section 4.3, eq. (4.15) (`eq:proposal`)). -/
def proposed [NeZero L] (a : Dir F K) (Y : State K 𝕂 L) : Paint K 𝕂 L :=
  (Y.1, g.label a Y.2.1, ∑ k ∈ univ.erase a.1, Y.2.2 k)

end Frame
end ADCP.General
