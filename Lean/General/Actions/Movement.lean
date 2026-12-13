import General.Geometry.StarsMate

/-!
# Edge realization by a sum of block contributions (Section 4.5, eqs. (4.27)–(4.28) (`eq:quadratic`, `eq:translated`))

The quadratic term `a_ν^2` in the second long coordinate is additive in
characteristic two. Thus changing one block `ν = (i, v)` translates the
state `X ∈ Ω` by `Δ_a(δ v, s)`.
-/

noncomputable section
namespace ADCP.General.Frame
open Finset

variable {F K 𝕂 : Type} {L : ℕ} [Field F] [AddCommGroup K] [Module F K]
    [Field 𝕂] [Algebra F 𝕂] [DecidableEq K] [NeZero L]
variable (g : Frame F K 𝕂)

/-- Translation increment `Δ_a(x, s) = (i δ, A_a x, s e_i)` (Section 4.2, eq. (4.7) (`eq:action`)). -/
def increment (a : Dir F K) (x : 𝕂) (s : Fin L) : State K 𝕂 L :=
  ((a.2 : F) • a.1, g.axis a x, Pi.single a.1 s)

theorem hit_eq_add (a : Dir F K) (X : State K 𝕂 L) (x : 𝕂) (s : Fin L) :
    g.hit a X x s = X + g.increment a x s := rfl

theorem hit_bijective (a : Dir F K) (x : 𝕂) (s : Fin L) :
    Function.Bijective fun X => g.hit a X x s :=
  (Equiv.addRight (g.increment a x s)).bijective

theorem hit_inj (a : Dir F K) (X : State K 𝕂 L) {x y : 𝕂} {s u : Fin L}
    (h : g.hit a X x s = g.hit a X y u) : x = y ∧ s = u := by
  simp only [hit, Prod.mk.injEq, add_left_cancel_iff] at h
  exact ⟨g.axis_injective a h.2.1, by simpa using congrFun h.2.2 a.1⟩

/-- Contribution of block `ν = (i, v)` carrying `(a_ν, b_ν)` (Section 4.5, eq. (4.27) (`eq:quadratic`)). -/
def part (ν : K × 𝕂) (a_ν : F) (b_ν : Fin L) : State K 𝕂 L :=
  (a_ν • ν.1,
    Pi.single ν.1 (algebraMap F 𝕂 a_ν * ν.2,
      (g.emb (a_ν • ν.1) + g.ζ * algebraMap F 𝕂 (a_ν ^ 2)) * ν.2),
    Pi.single ν.1 b_ν)

theorem part_unit (ν : K × 𝕂) (δ : Fˣ) (s : Fin L) :
    g.part ν (δ : F) s =
      g.increment (ν.1, δ) (algebraMap F 𝕂 (δ : F) * ν.2) s := by
  simp only [part, increment, axis, slope, map_smul, Algebra.smul_def, map_pow]
  congr 4
  ring

variable [CharP F 2]

theorem part_add (ν : K × 𝕂) (p p' : F) (s u : Fin L) :
    g.part ν (p + p') (s + u) = g.part ν p s + g.part ν p' u := by
  simp only [part, CharTwo.add_sq, map_add, add_smul, Prod.mk_add_mk, ← Pi.single_add]
  rw [add_mul]
  congr 4
  ring

variable [Fintype K] [Fintype 𝕂]

/-- Total block sum `∑_ν (i a_ν, z^{(ν)}, b_ν e_i)` (Section 4.5, eq. (4.28) (`eq:translated`)). -/
def total (P : K × 𝕂 → F) (χ : K × 𝕂 → Fin L) : State K 𝕂 L :=
  ∑ ν, g.part ν (P ν) (χ ν)

variable [DecidableEq 𝕂]

theorem total_update (P : K × 𝕂 → F) (χ : K × 𝕂 → Fin L) (ν : K × 𝕂)
    (δ : Fˣ) (u : Fin L) :
    g.total (Function.update P ν (P ν + (δ : F))) (Function.update χ ν u) =
      g.total P χ + g.increment (ν.1, δ) (algebraMap F 𝕂 (δ : F) * ν.2) (u - χ ν) := by
  rw [← part_unit]
  have he (k : K × 𝕂) :
      g.part k (Function.update P ν (P ν + (δ : F)) k) (Function.update χ ν u k) =
        g.part k (P k) (χ k) + if k = ν then g.part ν (δ : F) (u - χ ν) else 0 := by
    by_cases h : k = ν
    · subst k
      rw [Function.update_self, Function.update_self, ite_eq_left rfl, ← part_add, add_sub_cancel]
    · rw [Function.update_of_ne h, Function.update_of_ne h, ite_eq_right h, add_zero]
  simp only [total, he, sum_add_distrib, sum_ite_eq', mem_univ, ite_true]

/-- Translation representation of the block actions on `Ω = State K 𝕂 L`. -/
def moves (L : ℕ) [NeZero L] : Moves F (K × 𝕂) (State K 𝕂 L) L where
  act ν c := Equiv.addRight (g.increment (ν.1, c.1) (algebraMap F 𝕂 (c.1 : F) * ν.2) c.2)
  shift P χ := Equiv.addRight (g.total P χ)
  spec P χ ν δ u ω := by
    change ω + g.total _ _ = (ω + g.total P χ) + g.increment _ _ _
    rw [total_update, add_assoc]

@[simp] theorem moves_act (ν : K × 𝕂) (c : Token F L) (X : State K 𝕂 L) :
    (g.moves L).act ν c X =
      g.hit (ν.1, c.1) X (algebraMap F 𝕂 (c.1 : F) * ν.2) c.2 := rfl

theorem moves_act_block (a : Dir F K) (x : 𝕂) (s : Fin L) (X : State K 𝕂 L) :
    (g.moves L).act (block a x) (a.2, s) X = g.hit a X x s := by
  rw [moves_act]
  change g.hit a X (algebraMap F 𝕂 (a.2 : F) * (block a x).2) s = _
  rw [mul_block_snd]

@[simp] theorem moves_shift (P : K × 𝕂 → F) (χ : K × 𝕂 → Fin L) (X : State K 𝕂 L) :
    (g.moves L).shift P χ X = X + g.total P χ := rfl

end ADCP.General.Frame
