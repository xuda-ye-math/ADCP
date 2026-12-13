import General.Geometry.StarsJoint

/-!
# Mated directions `b_κ(a)` and tested blocks `ν_a(Y, κ, w)` (Section 4.3, Lemma 9)

For a nonzero row shift `κ ∈ K \ {0}`, the mated direction `b_κ(a)` changes row
without changing `δ ∈ Fˣ`. In characteristic two, `b_κ` is a fixed-point-free
involution sharing the double center `C_{ab}(z, w)` while querying `r` distinct
blocks whenever `Σ₁ z ≠ 0`.
-/

noncomputable section
namespace ADCP.General.Frame

variable {F K 𝕂 : Type} {L : ℕ} [Field F] [AddCommGroup K] [Module F K]
    [Field 𝕂] [Algebra F 𝕂]
variable (g : Frame F K 𝕂)
variable {a b : Dir F K} {κ : K}

@[simp] theorem mate_snd (κ : K) (a : Dir F K) : (mate κ a).2 = a.2 := rfl

theorem mate_fst_ne (hκ : κ ≠ 0) (a : Dir F K) : (mate κ a).1 ≠ a.1 := by
  intro h
  have he : (↑(a.2⁻¹) : F) • κ = 0 :=
    add_left_cancel (h.trans (add_zero _).symm)
  exact smul_ne_zero (Units.ne_zero _) hκ he

theorem mate_ne (hκ : κ ≠ 0) (a : Dir F K) : mate κ a ≠ a :=
  ne_of_apply_ne Prod.fst (mate_fst_ne hκ a)

/-- The offset at a probe coincides with the prescribed change in row. -/
theorem smul_mate (κ : K) (a : Dir F K) :
    (a.2 : F) • (mate κ a).1 = (a.2 : F) • a.1 + κ := by
  simp only [mate, smul_add, smul_smul, Units.mul_inv, one_smul]

theorem eq_mate_of_smul_eq (hd : b.2 = a.2)
    (he : (b.2 : F) • b.1 = (a.2 : F) • a.1 + κ) : b = mate κ a := by
  rw [hd, ← smul_mate] at he
  exact Prod.ext (smul_right_injective K (Units.ne_zero a.2) he) hd

@[simp] theorem mate_mate [CharP F 2] (κ : K) (a : Dir F K) :
    mate κ (mate κ a) = a := by
  refine Prod.ext ?_ rfl
  simp only [mate, add_assoc, ← add_smul, CharTwo.add_self_eq_zero, zero_smul, add_zero]

theorem mate_involutive [CharP F 2] (κ : K) :
    Function.Involutive (mate (F := F) κ) := mate_mate κ

theorem emb_ne_zero (hκ : κ ≠ 0) : g.emb κ ≠ 0 :=
  fun h => hκ (g.inj (h.trans (map_zero g.emb).symm))

theorem slope_mate_sub (κ : K) (a : Dir F K) :
    g.slope (mate κ a) - g.slope a = g.emb κ / algebraMap F 𝕂 (a.2 : F) := by
  simp only [slope, mate, map_add, map_smul, Algebra.smul_def, Units.val_inv_eq_inv_val,
    map_inv₀, div_eq_mul_inv]
  ring

theorem phase_ne_zero (𝕂 : Type) [Field 𝕂] [Algebra F 𝕂] (d : Fˣ) :
    algebraMap F 𝕂 (d : F) ≠ 0 :=
  fun h => d.ne_zero ((algebraMap F 𝕂).injective (h.trans (map_zero _).symm))

theorem slope_mate_mul (κ : K) (a : Dir F K) :
    (g.slope (mate κ a) - g.slope a) * algebraMap F 𝕂 (a.2 : F) = g.emb κ := by
  rw [slope_mate_sub, div_mul_cancel₀ _ (phase_ne_zero 𝕂 a.2)]

omit [AddCommGroup K] [Module F K] in
@[simp] theorem block_mul (a : Dir F K) (v : 𝕂) :
    block a (algebraMap F 𝕂 (a.2 : F) * v) = (a.1, v) := by
  rw [block, mul_div_cancel_left₀ _ (phase_ne_zero 𝕂 a.2)]

omit [AddCommGroup K] [Module F K] in
@[simp] theorem mul_block_snd (a : Dir F K) (x : 𝕂) :
    algebraMap F 𝕂 (a.2 : F) * (block a x).2 = x := by
  exact mul_div_cancel₀ x (phase_ne_zero 𝕂 a.2)

variable [Fintype K]

theorem capture_eq_block (a : Dir F K) (Y : State K 𝕂 L) (κ : K) (w : 𝕂) :
    g.capture a Y κ w = block (mate κ a) (g.dist a (mate κ a) Y.2.1 w) := by
  simp only [capture, block, mate_snd, dist, div_div, g.slope_mate_mul]

theorem capture_injective {Y : State K 𝕂 L} (hκ : κ ≠ 0) (hz : sum₁ Y.2.1 ≠ 0) (w : 𝕂) :
    Function.Injective fun a => g.capture a Y κ w := by
  intro a b h
  have he := (div_left_inj' (g.emb_ne_zero hκ)).mp (congrArg Prod.snd h)
  exact g.label_injective hz (sub_right_injective he)

theorem capture_target_injective (a : Dir F K) (Y : State K 𝕂 L) (hκ : κ ≠ 0) :
    Function.Injective (g.capture a Y κ) := by
  intro x y h
  have he := (div_left_inj' (g.emb_ne_zero hκ)).mp (congrArg Prod.snd h)
  exact sub_left_injective he

variable [DecidableEq K]

@[simp] theorem capture_line (a : Dir F K) (Y : State K 𝕂 L) (κ : K) (w : 𝕂) :
    g.capture a (g.line a Y) κ w = g.capture a Y κ w := by simp [capture, line]

@[simp] theorem capture_slide (a : Dir F K) (Y : State K 𝕂 L) (x : 𝕂) (κ : K) (w : 𝕂) :
    g.capture a (g.slide a Y x) κ w = g.capture a Y κ w := by simp [capture, slide]

theorem capture_slide_injective (hab : a ≠ b) (Y : State K 𝕂 L) (hκ : κ ≠ 0) (w : 𝕂) :
    Function.Injective fun x => g.capture a (g.slide b Y x) κ w := by
  intro x y h
  have he := (div_left_inj' (g.emb_ne_zero hκ)).mp (congrArg Prod.snd h)
  exact g.label_add_axis_injective hab Y.2.1 (sub_right_injective he)

@[simp] theorem joint_mate_mate [CharP F 2] (κ : K) (a : Dir F K) (z : Plane K 𝕂) (w : 𝕂) :
    g.joint (mate κ a) (mate κ (mate κ a)) z w = g.joint a (mate κ a) z w := by
  rw [mate_mate, joint_comm]

theorem joint_mate_eq_iff [CharP F 2] {z : Plane K 𝕂} {w : 𝕂} (hκ : κ ≠ 0)
    (hw : ∀ c, w ≠ g.label c z) :
    g.joint a (mate κ a) z w = g.joint b (mate κ b) z w ↔ a = b ∨ a = mate κ b := by
  rw [g.joint_eq_iff (mate_fst_ne hκ a).symm (mate_fst_ne hκ b).symm (hw a) (hw _)]
  constructor
  · exact fun h => h.imp And.left And.left
  · rintro (rfl | rfl)
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, mate_mate _ _⟩

end ADCP.General.Frame
