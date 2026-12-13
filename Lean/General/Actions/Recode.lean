import General.Actions.Cost

/-! # Equal marginals for all nonzero first-label increments `δ ∈ Fˣ` (Section 4.5, Lemma 12) -/

noncomputable section
namespace ADCP.General.Labels
open Finset
open scoped Classical BigOperators

/-- Random block recoding `(θ, π)` with scalar `θ ∈ Fˣ` and per-phase bijections `π : F → Perm (Fin L)`. -/
abbrev Code (F : Type) [Field F] (L : ℕ) := Fˣ × (F → Equiv.Perm (Fin L))

variable {F : Type} {L : ℕ} [Field F] [DecidableEq F] [NeZero L]

/-- Translate the output of every permutation except that at the input first label `p`. -/
def translate (p : F) (s : Fin L) : Equiv.Perm (F → Equiv.Perm (Fin L)) where
  toFun π a₀ := if a₀ = p then π a₀ else (π a₀).trans (Equiv.addRight s)
  invFun π a₀ := if a₀ = p then π a₀ else (π a₀).trans (Equiv.addRight s).symm
  left_inv π := by
    funext a₀
    ext i
    by_cases hs : a₀ = p <;> simp [hs]
  right_inv π := by
    funext a₀
    ext i
    by_cases hs : a₀ = p <;> simp [hs]

omit [Field F] in
lemma translate_here (π : F → Equiv.Perm (Fin L)) (p : F) (s c : Fin L) :
    translate p s π p c = π p c := by
  simp [translate]

lemma translate_there (π : F → Equiv.Perm (Fin L)) (p : F) (δ : Fˣ) (s c : Fin L) :
    translate p s π (p + (δ : F)) c = π (p + (δ : F)) c + s := by
  have h : p + (δ : F) ≠ p := by simp
  simp [translate, h]

/-- Recode a set of available increments `(δ, χ(y))` at a vertex.
Because `δ ≠ 0`, source and destination use independent bijections `π`. -/
def recodeSet (x : F) (y : Fin L) (S : Finset (Token F L)) (π : Code F L) :=
  S.image fun a => (π.1 * a.1, π.2 (x + (a.1 : F)) a.2 - π.2 x y)

variable (x : F) (y : Fin L) (S : Finset (Token F L))

lemma card_recodeSet (π : Code F L) :
    (recodeSet x y S π).card = S.card := by
  apply card_image_of_injective
  rintro ⟨a,c⟩ ⟨d,e⟩ h
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
  have had : a = d := mul_left_cancel h₁
  subst d
  exact Prod.ext rfl ((π.2 (x + (a : F))).injective (sub_left_inj.mp h₂))

lemma mem_recodeSet (π : Code F L) (δ θ : Fˣ) (c s : Fin L) :
    (θ*δ,c+s) ∈ recodeSet x y S (θ*π.1,translate x s π.2) ↔ (δ,c) ∈ recodeSet x y S π := by
  simp only [recodeSet,mem_image,Prod.mk.injEq,translate_here,translate_there,
    mul_assoc,mul_right_inj,add_sub_right_comm,add_left_inj]

variable [Fintype F]

lemma recodeSet_equal (a c : Token F L) :
    (𝔼 π : Code F L, if a ∈ recodeSet x y S π then (1:ℝ) else 0) =
      𝔼 π : Code F L, if c ∈ recodeSet x y S π then (1:ℝ) else 0 := by
  refine Fintype.expect_equiv (Equiv.prodCongr (Equiv.mulLeft (c.1/a.1))
    (translate x (c.2-a.2))) _ _ fun π => ?_
  have h := mem_recodeSet x y S π a.1 (c.1/a.1) a.2 (c.2-a.2)
  rw [div_mul_cancel,add_sub_cancel,Prod.mk.eta] at h
  exact if_congr h.symm rfl rfl

theorem recodeSet_law (a : Token F L) :
    (𝔼 π : Code F L, if a ∈ recodeSet x y S π then (1:ℝ) else 0) = S.card / capacity F L := by
  rw [eq_div_iff (capacity_pos F (NeZero.pos L)).ne']
  calc
    _ = ∑ _c : Token F L, 𝔼 π : Code F L, if a ∈ recodeSet x y S π then (1:ℝ) else 0 := by
      rw [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul,
        mul_comm]
      rfl
    _ = ∑ c : Token F L, 𝔼 π : Code F L, if c ∈ recodeSet x y S π then (1:ℝ) else 0 :=
      sum_congr rfl fun c _ => recodeSet_equal x y S a c
    _ = _ := by
      rw [← expect_sum_comm]
      simp only [sum_boole, filter_mem_eq_inter, univ_inter, card_recodeSet, Fintype.expect_const]

end ADCP.General.Labels
