import General.Geometry.Stars

/-!
# Double centers `C_{ab}(z, w)` (Section 4.2, Lemma 5 and Lemma 6)

Two directions `a, b` in distinct rows specify a unique point `C_{ab}(z, w)` of
their affine span with `Σ₁ = 0` and `Σ₂ = w`. At a regular pair `(z, w)`, the
displacement in each row uniquely recovers the unordered pair `{a, b}`.
-/

noncomputable section
namespace ACPD.General.Frame

variable {F K 𝕂 : Type} [Field F] [AddCommGroup K] [Module F K]
    [Field 𝕂] [Algebra F 𝕂]
variable (g : Frame F K 𝕂)
variable {a b c d : Dir F K} {z : Plane K 𝕂} {x y w : 𝕂}

section Rows
variable [DecidableEq K]

/-- One nonzero row of a displacement determines its direction. -/
theorem axis_identify (hx : x ≠ 0) (h : g.axis a x a.1 = g.axis b y a.1) : a = b := by
  by_cases hr : a.1 = b.1
  · rw [axis_same, hr, axis_same, Prod.mk.injEq] at h
    obtain ⟨rfl, he⟩ := h
    exact g.slope_injective (mul_right_cancel₀ hx he)
  · rw [axis_same, g.axis_of_ne hr] at h
    exact (hx (congrArg Prod.fst h)).elim

/-- Only one of two distinct rows can contribute at the tested row. -/
theorem axis_identify_pair {u : 𝕂} (hbc : b.1 ≠ c.1) (hx : x ≠ 0)
    (h : g.axis a x a.1 = (g.axis b y + g.axis c u) a.1) : a = b ∨ a = c := by
  rw [Pi.add_apply] at h
  by_cases hr : a.1 = b.1
  · rw [g.axis_of_ne (hr ▸ hbc : a.1 ≠ c.1), add_zero] at h
    exact Or.inl (g.axis_identify hx h)
  · rw [g.axis_of_ne hr, zero_add] at h
    exact Or.inr (g.axis_identify hx h)

theorem axis_inter_pair {u : 𝕂} (hbc : b.1 ≠ c.1) (hab : a ≠ b) (hac : a ≠ c)
    (h : g.axis a x = g.axis b y + g.axis c u) : x = 0 := by
  by_contra hx
  exact (g.axis_identify_pair hbc hx (congrFun h a.1)).elim hab hac

end Rows

variable [Fintype K]

theorem dist_ne_zero (hab : a ≠ b) (hw : w ≠ g.label a z) :
    g.dist a b z w ≠ 0 :=
  div_ne_zero (sub_ne_zero.mpr hw) (g.slope_sub_ne_zero hab)

variable [DecidableEq K]

theorem label_add_axis_dist (hab : a ≠ b) (z : Plane K 𝕂) (w : 𝕂) :
    g.label a (z + g.axis b (g.dist a b z w)) = w := by
  rw [label_add_axis, dist, mul_div_cancel₀ _ (g.slope_sub_ne_zero hab), add_sub_cancel]

theorem label_add_axis_eq_iff (hab : a ≠ b) :
    g.label a (z + g.axis b x) = w ↔ x = g.dist a b z w := by
  constructor
  · intro h
    exact g.label_add_axis_injective hab z (h.trans (g.label_add_axis_dist hab z w).symm)
  · rintro rfl
    exact g.label_add_axis_dist hab z w

@[simp] theorem dist_add_axis_left (a b : Dir F K) (z : Plane K 𝕂) (x w : 𝕂) :
    g.dist a b (z + g.axis a x) w = g.dist a b z w := by simp [dist]

@[simp] theorem dist_center_left (a b : Dir F K) (z : Plane K 𝕂) (w : 𝕂) :
    g.dist a b (g.center a z) w = g.dist a b z w := by simp [dist]

@[simp] theorem sx_joint (a b : Dir F K) (z : Plane K 𝕂) (w : 𝕂) :
    sum₁ (g.joint a b z w) = 0 := by rw [joint, sx_center]

theorem sy_joint (hab : a ≠ b) (z : Plane K 𝕂) (w : 𝕂) :
    sum₂ (g.joint a b z w) = w := by rw [joint, sy_center, g.label_add_axis_dist hab]

theorem joint_unique (hab : a ≠ b) (hs : sum₁ (z + g.axis b x + g.axis a y) = 0)
    (ht : sum₂ (z + g.axis b x + g.axis a y) = w) :
    z + g.axis b x + g.axis a y = g.joint a b z w := by
  rw [g.center_unique a _ hs] at ht ⊢
  rw [sy_center, g.label_add_axis_eq_iff hab] at ht
  rw [ht, joint]

theorem joint_eq_add (hab : a ≠ b) (z : Plane K 𝕂) (w : 𝕂) :
    g.joint a b z w =
      z + g.axis b (g.dist a b z w) + g.axis a (g.dist b a z w) := by
  let y := -sum₁ (z + g.axis b (g.dist a b z w))
  have he : g.joint a b z w = z + g.axis b (g.dist a b z w) + g.axis a y := by
    rw [joint, center, sub_eq_add_neg, ← axis_neg]
  have hy : y = g.dist b a z w := by
    apply (g.label_add_axis_eq_iff hab.symm).mp
    have hw : g.label b (g.joint a b z w) = w := by
      rw [label, g.sy_joint hab, sx_joint, mul_zero, sub_zero]
    rw [he, add_right_comm, label_add_axis_same] at hw
    exact hw
  rw [he, hy]

theorem joint_comm (a b : Dir F K) (z : Plane K 𝕂) (w : 𝕂) :
    g.joint a b z w = g.joint b a z w := by
  by_cases hab : a = b
  · rw [hab]
  rw [g.joint_eq_add hab, g.joint_eq_add (Ne.symm hab), add_right_comm]

@[simp] theorem joint_add_axis_left (a b : Dir F K) (z : Plane K 𝕂) (x w : 𝕂) :
    g.joint a b (z + g.axis a x) w = g.joint a b z w := by
  rw [joint, dist_add_axis_left, add_right_comm, center_add_axis, joint]

@[simp] theorem joint_add_axis_right (a b : Dir F K) (z : Plane K 𝕂) (x w : 𝕂) :
    g.joint a b (z + g.axis b x) w = g.joint a b z w := by
  rw [joint_comm, joint_add_axis_left, joint_comm]

@[simp] theorem joint_center_left (a b : Dir F K) (z : Plane K 𝕂) (w : 𝕂) :
    g.joint a b (g.center a z) w = g.joint a b z w := by
  rw [center, sub_eq_add_neg, ← axis_neg, joint_add_axis_left]

@[simp] theorem joint_center_right (a b : Dir F K) (z : Plane K 𝕂) (w : 𝕂) :
    g.joint a b (g.center b z) w = g.joint a b z w := by
  rw [joint_comm, joint_center_left, joint_comm]

theorem joint_target_injective (hab : a ≠ b) (z : Plane K 𝕂) :
    Function.Injective (g.joint a b z) := by
  intro x y h
  simpa only [g.sy_joint hab] using congrArg sum₂ h

private theorem displacements {A : Type} [AddCommGroup A] {p x y u v r s : A}
    (h : p + x + u + v = p + y + r + s) : x - y = r - u + (s - v) := by
  calc
    _ = (p + x + u + v) - (p + y + u + v) := by abel
    _ = _ := by rw [h]; abel

/-- Two different rows cannot absorb a nonzero change in a third direction. -/
theorem joint_add_axis_injective (hab : a.1 ≠ b.1) (hca : c ≠ a) (hcb : c ≠ b)
    (z : Plane K 𝕂) (w : 𝕂) :
    Function.Injective fun x => g.joint a b (z + g.axis c x) w := by
  intro x y h
  simp only [g.joint_eq_add (ne_of_apply_ne Prod.fst hab)] at h
  have h' := displacements h
  rw [← axis_sub, ← axis_sub, ← axis_sub] at h'
  exact sub_eq_zero.mp (g.axis_inter_pair hab.symm hcb hca h')

theorem joint_ne_center (hab : a ≠ b) (hw : w ≠ g.label c z) :
    g.joint a b z w ≠ g.center c z := by
  intro h
  exact hw (by simpa only [g.sy_joint hab, sy_center] using congrArg sum₂ h)

/-- Identifying the second direction only needs one exceptional target removed. -/
theorem joint_right_mem (hab : a.1 ≠ b.1) (hcd : c.1 ≠ d.1) (hw : w ≠ g.label a z)
    (h : g.joint a b z w = g.joint c d z w) : b = c ∨ b = d := by
  have hab' := ne_of_apply_ne Prod.fst hab
  rw [g.joint_eq_add hab', g.joint_eq_add (ne_of_apply_ne Prod.fst hcd),
    add_assoc, add_assoc, add_left_cancel_iff] at h
  have he := congrFun h b.1
  rw [Pi.add_apply, g.axis_of_ne hab.symm, add_zero] at he
  exact (g.axis_identify_pair hcd.symm (g.dist_ne_zero hab' hw) he).symm

theorem joint_right_inj (hab : a.1 ≠ b.1) (hac : a.1 ≠ c.1) (hw : w ≠ g.label a z)
    (h : g.joint a b z w = g.joint a c z w) : b = c :=
  (g.joint_right_mem hab hac hw h).resolve_left (ne_of_apply_ne Prod.fst hab.symm)

theorem joint_left_inj (hab : a.1 ≠ b.1) (hcb : c.1 ≠ b.1) (hw : w ≠ g.label b z)
    (h : g.joint a b z w = g.joint c b z w) : a = c := by
  rw [joint_comm, g.joint_comm c b] at h
  exact g.joint_right_inj hab.symm hcb.symm hw h

/-- At regular position equality of double centers recovers the unordered pair. -/
theorem joint_eq_iff (hab : a.1 ≠ b.1) (hcd : c.1 ≠ d.1)
    (hwa : w ≠ g.label a z) (hwb : w ≠ g.label b z) :
    g.joint a b z w = g.joint c d z w ↔ (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  constructor
  · intro h
    have hb := g.joint_right_mem hab hcd hwa h
    rw [joint_comm] at h
    have ha := g.joint_right_mem hab.symm hcd hwb h
    have hne := ne_of_apply_ne Prod.fst hab
    rcases ha with rfl | rfl
    · exact Or.inl ⟨rfl, hb.resolve_left hne.symm⟩
    · exact Or.inr ⟨rfl, hb.resolve_right hne.symm⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · exact g.joint_comm _ _ _ _

end ACPD.General.Frame
