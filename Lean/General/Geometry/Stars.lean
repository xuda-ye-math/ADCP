import General.Matching.Web

/-!
# Single directions and lines in a frame (Section 5.2, Lemma 5)

The row-sum functionals `sum₁` (`Σ₁`) and `sum₂` (`Σ₂`) recover a displacement
and its slope `λ_a`. Single centers `C_a(z)` give canonical representatives of
the lines `ℓ_a(z)`, keeping the offset `h ∈ K` and short vector `c ∈ U^K` fixed.
-/

noncomputable section
namespace ADCP.General.Frame
open Finset

variable {F K 𝕂 : Type} {L : ℕ} [Field F] [AddCommGroup K] [Module F K]
    [Field 𝕂] [Algebra F 𝕂]
variable (g : Frame F K 𝕂)

theorem slope_injective : Function.Injective g.slope := by
  intro a b h
  unfold slope at h
  have hd : a.2 = b.2 := by
    by_contra hne
    have hd' : (b.2 : F) - (a.2 : F) ≠ 0 :=
      sub_ne_zero.mpr fun e => hne (Units.ext e.symm)
    have hR : algebraMap F 𝕂 ((b.2 : F) - (a.2 : F)) ≠ 0 :=
      fun e => hd' ((algebraMap F 𝕂).injective (e.trans (map_zero _).symm))
    have he : g.emb (a.1 - b.1) = g.ζ * algebraMap F 𝕂 ((b.2 : F) - (a.2 : F)) := by
      rw [map_sub, map_sub, mul_sub]
      rw [sub_eq_sub_iff_add_eq_add, h, add_comm (g.emb b.1)]
    apply g.outside
    refine ⟨((b.2 : F) - (a.2 : F))⁻¹ • (a.1 - b.1), ?_⟩
    rw [map_smul, Algebra.smul_def, map_inv₀, he, mul_left_comm,
      inv_mul_cancel₀ hR,
      mul_one]
  rw [hd] at h
  exact Prod.ext (g.inj (add_right_cancel h)) hd

theorem slope_sub_ne_zero {a b : Dir F K} (hab : a ≠ b) :
    g.slope b - g.slope a ≠ 0 :=
  sub_ne_zero.mpr (g.slope_injective.ne hab.symm)

section Axis
variable [DecidableEq K]

@[simp] theorem axis_same (a : Dir F K) (x : 𝕂) :
    g.axis a x a.1 = (x, g.slope a * x) := Pi.single_eq_same _ _

theorem axis_of_ne {a : Dir F K} {i : K} (h : i ≠ a.1) (x : 𝕂) :
    g.axis a x i = 0 := Pi.single_eq_of_ne h _

@[simp] theorem axis_zero (a : Dir F K) : g.axis a 0 = 0 := by
  unfold axis
  rw [mul_zero]
  exact Pi.single_zero _

theorem axis_add (a : Dir F K) (x y : 𝕂) :
    g.axis a (x + y) = g.axis a x + g.axis a y := by
  unfold axis
  rw [mul_add, ← Pi.single_add, Prod.mk_add_mk]

theorem axis_sub (a : Dir F K) (x y : 𝕂) :
    g.axis a (x - y) = g.axis a x - g.axis a y := by
  unfold axis
  rw [mul_sub, ← Pi.single_sub, Prod.mk_sub_mk]

theorem axis_neg (a : Dir F K) (x : 𝕂) : g.axis a (-x) = -g.axis a x := by
  simpa using g.axis_sub a 0 x

theorem axis_smul (a : Dir F K) (x y : 𝕂) :
    g.axis a (x * y) = x • g.axis a y := by
  funext i
  by_cases h : i = a.1
  · subst i
    simp [mul_left_comm]
  · simp [g.axis_of_ne h]

theorem axis_injective (a : Dir F K) : Function.Injective (g.axis a) := by
  intro x y h
  simpa using congrArg (fun z : Plane K 𝕂 => (z a.1).1) h

end Axis

variable [Fintype K]

section Sums
omit [AddCommGroup K]

theorem sx_add (z z' : Plane K 𝕂) : sum₁ (z + z') = sum₁ z + sum₁ z' := by
  simp [sum₁, sum_add_distrib]

theorem sy_add (z z' : Plane K 𝕂) : sum₂ (z + z') = sum₂ z + sum₂ z' := by
  simp [sum₂, sum_add_distrib]

theorem sx_sub (z z' : Plane K 𝕂) : sum₁ (z - z') = sum₁ z - sum₁ z' := by
  simp [sum₁, sum_sub_distrib]

theorem sy_sub (z z' : Plane K 𝕂) : sum₂ (z - z') = sum₂ z - sum₂ z' := by
  simp [sum₂, sum_sub_distrib]

end Sums

theorem label_injective {z : Plane K 𝕂} (hz : sum₁ z ≠ 0) :
    Function.Injective fun a => g.label a z := by
  intro a b h
  exact g.slope_injective (mul_right_cancel₀ hz (sub_right_injective h))

variable [DecidableEq K]

@[simp] theorem sx_axis (a : Dir F K) (x : 𝕂) : sum₁ (g.axis a x) = x := by
  unfold sum₁
  rw [sum_eq_single a.1]
  · simp
  · intro i _ h
    simp [g.axis_of_ne h]
  · simp

@[simp] theorem sy_axis (a : Dir F K) (x : 𝕂) : sum₂ (g.axis a x) = g.slope a * x := by
  unfold sum₂
  rw [sum_eq_single a.1]
  · simp
  · intro i _ h
    simp [g.axis_of_ne h]
  · simp

theorem axis_inter {a b : Dir F K} (hab : a ≠ b) {x y : 𝕂}
    (h : g.axis a x = g.axis b y) : x = 0 ∧ y = 0 := by
  have hxy : x = y := by simpa using congrArg sum₁ h
  subst y
  have he : g.slope a * x = g.slope b * x := by simpa using congrArg sum₂ h
  have hx : x = 0 := by
    by_contra hne
    exact hab (g.slope_injective (mul_right_cancel₀ hne he))
  exact ⟨hx, hx⟩

@[simp] theorem sx_add_axis (a : Dir F K) (z : Plane K 𝕂) (x : 𝕂) :
    sum₁ (z + g.axis a x) = sum₁ z + x := by rw [sx_add, sx_axis]

@[simp] theorem sy_add_axis (a : Dir F K) (z : Plane K 𝕂) (x : 𝕂) :
    sum₂ (z + g.axis a x) = sum₂ z + g.slope a * x := by rw [sy_add, sy_axis]

theorem label_add_axis (a b : Dir F K) (z : Plane K 𝕂) (x : 𝕂) :
    g.label a (z + g.axis b x) = g.label a z + (g.slope b - g.slope a) * x := by
  rw [label, label, sx_add_axis, sy_add_axis]
  ring

@[simp] theorem label_add_axis_same (a : Dir F K) (z : Plane K 𝕂) (x : 𝕂) :
    g.label a (z + g.axis a x) = g.label a z := by simp [label_add_axis]

theorem label_add_axis_injective {a b : Dir F K} (hab : a ≠ b) (z : Plane K 𝕂) :
    Function.Injective fun x => g.label a (z + g.axis b x) := by
  intro x y h
  simp only [label_add_axis] at h
  exact mul_left_cancel₀ (g.slope_sub_ne_zero hab) (add_left_cancel h)

@[simp] theorem sx_center (a : Dir F K) (z : Plane K 𝕂) : sum₁ (g.center a z) = 0 := by
  rw [center, sx_sub, sx_axis, sub_self]

@[simp] theorem sy_center (a : Dir F K) (z : Plane K 𝕂) :
    sum₂ (g.center a z) = g.label a z := by
  rw [center, sy_sub, sy_axis, label]

@[simp] theorem center_add_axis (a : Dir F K) (z : Plane K 𝕂) (x : 𝕂) :
    g.center a (z + g.axis a x) = g.center a z := by
  rw [center, sx_add_axis, axis_add, center]
  abel

@[simp] theorem center_center (a : Dir F K) (z : Plane K 𝕂) :
    g.center a (g.center a z) = g.center a z := by
  rw [center, sx_center, axis_zero, sub_zero]

@[simp] theorem label_center (a : Dir F K) (z : Plane K 𝕂) :
    g.label a (g.center a z) = g.label a z := by
  rw [label, sx_center, sy_center, mul_zero, sub_zero]

theorem center_unique (a : Dir F K) (z : Plane K 𝕂) {x : 𝕂}
    (h : sum₁ (z + g.axis a x) = 0) : z + g.axis a x = g.center a z := by
  rw [← g.center_add_axis a z x, center, h, axis_zero, sub_zero]

theorem eq_add_axis_of_center_eq {a : Dir F K} {z z' : Plane K 𝕂}
    (h : g.center a z' = g.center a z) : z + g.axis a (sum₁ z' - sum₁ z) = z' := by
  rw [axis_sub]
  unfold center at h
  calc
    _ = (z - g.axis a (sum₁ z)) + g.axis a (sum₁ z') := by abel
    _ = z' := by rw [← h, sub_add_cancel]

theorem center_add_axis_injective {a b : Dir F K} (hab : a ≠ b) (z : Plane K 𝕂) :
    Function.Injective fun x => g.center a (z + g.axis b x) := by
  intro x y h
  apply g.label_add_axis_injective hab z
  simpa only [sy_center] using congrArg sum₂ h

theorem center_injective {z : Plane K 𝕂} (hz : sum₁ z ≠ 0) :
    Function.Injective fun a => g.center a z := by
  intro a b h
  apply g.label_injective hz
  simpa only [sy_center] using congrArg sum₂ h

omit [Fintype K] in
@[simp] theorem slide_zero (a : Dir F K) (Y : State K 𝕂 L) :
    g.slide a Y 0 = Y := by simp [slide]

@[simp] theorem line_slide (a : Dir F K) (Y : State K 𝕂 L) (x : 𝕂) :
    g.line a (g.slide a Y x) = g.line a Y := by simp [line, slide]

@[simp] theorem line_line (a : Dir F K) (Y : State K 𝕂 L) :
    g.line a (g.line a Y) = g.line a Y := by simp [line]

omit [Fintype K] in
theorem slide_injective (a : Dir F K) (Y : State K 𝕂 L) :
    Function.Injective (g.slide a Y) := by
  intro x y h
  exact g.axis_injective a (add_left_cancel (congrArg (fun Z : State K 𝕂 L => Z.2.1) h))

theorem slide_of_line_eq {a : Dir F K} {Y Z : State K 𝕂 L}
    (h : g.line a Z = g.line a Y) : g.slide a Y (sum₁ Z.2.1 - sum₁ Y.2.1) = Z := by
  simp only [line, Prod.mk.injEq] at h
  exact Prod.ext h.1.symm (Prod.ext (g.eq_add_axis_of_center_eq h.2.1) h.2.2.symm)

theorem line_cross {a b : Dir F K} {Y Z : State K 𝕂 L} (hab : a ≠ b)
    (ha : g.line a Y = g.line a Z) (hb : g.line b Y = g.line b Z) : Y = Z := by
  have e := (g.slide_of_line_eq ha).trans (g.slide_of_line_eq hb).symm
  have h : g.axis a (sum₁ Y.2.1 - sum₁ Z.2.1) = g.axis b (sum₁ Y.2.1 - sum₁ Z.2.1) :=
    add_left_cancel (congrArg (fun X : State K 𝕂 L => X.2.1) e)
  have h' := g.slide_of_line_eq ha
  rw [(g.axis_inter hab h).1, slide_zero] at h'
  exact h'.symm

/-- The parallel classes from the long coordinates. -/
def web (L : ℕ) : Web (State K 𝕂 L) (Dir F K) 𝕂 where
  root := g.line
  step := g.slide
  stay := g.slide_zero
  same := g.line_slide
  inj := g.slide_injective
  onto _ _ _ h := ⟨_, g.slide_of_line_eq h⟩
  cross := g.line_cross
  fixed := g.line_line

@[simp] theorem web_root (a : Dir F K) (Y : State K 𝕂 L) :
    (g.web L).root a Y = g.line a Y := rfl

@[simp] theorem web_step (a : Dir F K) (Y : State K 𝕂 L) (x : 𝕂) :
    (g.web L).step a Y x = g.slide a Y x := rfl

end ADCP.General.Frame
