import General.Matching.WebCost

/-!
# The linear system attached to a web

Only offers with zero pad represent edges. Every point has one such offer
per shade, and each colored line has one per point of its root fiber.
-/

noncomputable section
namespace ADCP.General.Web
open Finset
open scoped Classical BigOperators

variable {X D K 𝕂 : Type} [Zero 𝕂] (W : Web X D 𝕂)

section Fibers
variable [Fintype X] [Fintype 𝕂] [DecidableEq X]

theorem card_fiber (a : D) (y : X) :
    (univ.filter fun x => W.root a x = W.root a y).card = Fintype.card 𝕂 := by
  rw [← card_univ]
  symm
  refine card_bij (fun t _ => W.step a y t) ?_ ?_ ?_
  · exact fun t _ => mem_filter.mpr ⟨mem_univ _, W.same a y t⟩
  · exact fun _ _ _ _ h => W.inj a y h
  · intro x hx
    obtain ⟨t, ht⟩ := W.onto a y x (mem_filter.mp hx).2
    exact ⟨t, mem_univ _, ht⟩

/-- Replacing a root by an arbitrary point of its line multiplies the sum by
the common length of the lines. -/
theorem sum_root {A : Type*} [AddCommMonoid A] (a : D) (f : X → A) :
    (∑ y, f (W.root a y)) =
      Fintype.card 𝕂 • ∑ y ∈ univ.filter (fun x => W.root a x = x), f y := by
  have hm : ∀ y ∈ univ, W.root a y ∈ univ.filter (fun x => W.root a x = x) :=
    fun y _ => mem_filter.mpr ⟨mem_univ _, W.fixed a y⟩
  rw [← sum_fiberwise_of_maps_to' hm, smul_sum]
  apply sum_congr rfl
  intro y hy
  have h := W.card_fiber a y
  rw [(mem_filter.mp hy).2] at h
  rw [sum_const, h]

theorem card_roots (a : D) :
    (univ.filter fun x => W.root a x = x).card * Fintype.card 𝕂 = Fintype.card X := by
  simpa [mul_comm] using (W.sum_root a (fun _ => (1 : ℕ))).symm

end Fibers

section Vertices
variable [Fintype X] [Fintype D] [Fintype K] [Fintype 𝕂] [DecidableEq K]

@[simp] theorem inl_mem_vertices {y : X} : Sum.inl y ∈ W.vertices K := by
  simp [vertices]

@[simp] theorem inr_mem_vertices {a : D} {y : X} {z : Shade K 𝕂} :
    Sum.inr (a, y, z) ∈ W.vertices K ↔ W.root a y = y := by
  simp [vertices]

@[simp] theorem inl_mem_live {P : X → Prop} {Q : D → X → Shade K 𝕂 → Prop} {y : X} :
    Sum.inl y ∈ W.live P Q ↔ P y := by
  simp [live]

@[simp] theorem inr_mem_live {P : X → Prop} {Q : D → X → Shade K 𝕂 → Prop}
    {a : D} {y : X} {z : Shade K 𝕂} :
    Sum.inr (a, y, z) ∈ W.live P Q ↔ W.root a y = y ∧ Q a y z := by
  simp [live]

variable [DecidableEq X]

theorem sum_vertices {A : Type*} [AddCommMonoid A] (f : Vertex X D K 𝕂 → A) :
    (∑ v ∈ W.vertices K, f v) =
      (∑ y : X, f (.inl y)) +
        ∑ a : D, ∑ y ∈ univ.filter (fun x => W.root a x = x),
          ∑ z : Shade K 𝕂, f (.inr (a, y, z)) := by
  simp only [vertices, sum_filter, Fintype.sum_sum_type, Fintype.sum_prod_type,
    Sum.elim_inl, Sum.elim_inr]
  congr 1
  · exact sum_congr rfl fun _ _ => ite_eq_left trivial
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro y _
  by_cases h : W.root a y = y <;> simp [h]

theorem card_vertices :
    (W.vertices K).card =
      Fintype.card X + Fintype.card D * (Fintype.card K * Fintype.card X) := by
  have h (a : D) :
      (univ.filter fun x => W.root a x = x).card * (Fintype.card K * Fintype.card 𝕂) =
        Fintype.card K * Fintype.card X := by
    rw [mul_left_comm, W.card_roots]
  rw [card_eq_sum_ones, W.sum_vertices]
  simp [Shade, h]

variable [Zero K]

theorem card_vertices_le :
    (W.vertices K).card ≤
      (Fintype.card D + 1) * (Fintype.card K * Fintype.card X) := by
  rw [W.card_vertices, add_mul, one_mul, add_comm]
  exact Nat.add_le_add_left (Nat.le_mul_of_pos_left _ Fintype.card_pos) _

theorem card_live_le (P : X → Prop) (Q : D → X → Shade K 𝕂 → Prop) :
    (W.live P Q).card ≤
      (Fintype.card D + 1) * (Fintype.card K * Fintype.card X) :=
  (card_filter_le _ _).trans W.card_vertices_le

end Vertices

section Edges
variable [Fintype D] [DecidableEq X] [DecidableEq D] [DecidableEq K] [DecidableEq 𝕂]

@[simp] theorem inl_mem_pins {e : Offer X K 𝕂} {y : X} :
    Sum.inl y ∈ W.pins e ↔ e.1 = y := by
  simp [pins, eq_comm]

@[simp] theorem inr_mem_pins {e : Offer X K 𝕂} {a : D} {y : X} {z : Shade K 𝕂} :
    Sum.inr (a, y, z) ∈ W.pins e ↔ W.root a e.1 = y ∧ e.2.1 = z := by
  simp [pins]

theorem card_pins (e : Offer X K 𝕂) :
    (W.pins e).card = Fintype.card D + 1 := by
  rw [pins, card_insert_of_notMem (by simp), card_image_of_injective, card_univ]
  intro a b h
  exact congrArg Prod.fst (Sum.inr.inj h)

theorem pins_subset [Fintype X] [Fintype K] [Fintype 𝕂] (e : Offer X K 𝕂) :
    W.pins e ⊆ W.vertices K := by
  rintro (y | ⟨a, y, z⟩) h
  · exact W.inl_mem_vertices
  · rw [W.inr_mem_vertices, ← (W.inr_mem_pins.mp h).1]
    exact W.fixed _ _

private theorem shared_pins_eq {e f : Offer X K 𝕂} (hp : e.2.2 = f.2.2)
    {a : D} {y : X} {z : Shade K 𝕂}
    (h : Sum.inr (a, y, z) ∈ W.pins e ∩ W.pins f) (he : e.1 = f.1) : e = f := by
  obtain ⟨he', hf'⟩ := mem_inter.mp h
  exact Prod.ext he (Prod.ext
    ((W.inr_mem_pins.mp he').2.trans (W.inr_mem_pins.mp hf').2.symm) hp)

theorem linear_pins {e f : Offer X K 𝕂} (hp : e.2.2 = f.2.2) (hne : e ≠ f) :
    (W.pins e ∩ W.pins f).card ≤ 1 := by
  apply card_le_one.mpr
  rintro (x | ⟨a, x, z⟩) hx (y | ⟨b, y, u⟩) hy
  · exact congrArg Sum.inl ((W.inl_mem_pins.mp (mem_inter.mp hx).1).symm.trans
      (W.inl_mem_pins.mp (mem_inter.mp hy).1))
  · obtain ⟨he, hf⟩ := mem_inter.mp hx
    exact (hne (W.shared_pins_eq hp hy
      ((W.inl_mem_pins.mp he).trans (W.inl_mem_pins.mp hf).symm))).elim
  · obtain ⟨he, hf⟩ := mem_inter.mp hy
    exact (hne (W.shared_pins_eq hp hx
      ((W.inl_mem_pins.mp he).trans (W.inl_mem_pins.mp hf).symm))).elim
  · obtain ⟨hx₁, hx₂⟩ := W.inr_mem_pins.mp (mem_inter.mp hx).1
    obtain ⟨hy₁, hy₂⟩ := W.inr_mem_pins.mp (mem_inter.mp hy).1
    by_cases h : a = b
    · subst b
      rw [← hx₁, ← hx₂, ← hy₁, ← hy₂]
    · exact (hne (W.shared_pins_eq hp hx (W.cross h
        (hx₁.trans (W.inr_mem_pins.mp (mem_inter.mp hx).2).1.symm)
        (hy₁.trans (W.inr_mem_pins.mp (mem_inter.mp hy).2).1.symm)))).elim

end Edges

section Offers

omit [Zero 𝕂] in
theorem card_offer (X K 𝕂 : Type) [Fintype X] [Fintype K] [Fintype 𝕂] :
    Fintype.card (Offer X K 𝕂) =
      (Fintype.card K * Fintype.card X) * (Fintype.card K * Fintype.card 𝕂) := by
  simp only [Offer, Shade, Fintype.card_prod]
  ring

def potential (X K 𝕂 : Type) [Fintype X] [Fintype K] [Fintype 𝕂] [Zero K] [DecidableEq K] :
    Finset (Offer X K 𝕂) :=
  univ.filter fun e => e.2.2 = 0

variable [Fintype X] [Fintype D] [Fintype K] [Fintype 𝕂] [Zero K]
    [DecidableEq X] [DecidableEq D] [DecidableEq K] [DecidableEq 𝕂]

omit [Zero 𝕂] [DecidableEq X] [DecidableEq 𝕂] in
@[simp] theorem mem_potential {e : Offer X K 𝕂} :
    e ∈ potential X K 𝕂 ↔ e.2.2 = 0 := by
  simp [potential]

theorem card_point_offers (A : Offer X K 𝕂 → Prop) [DecidablePred A] (y : X) :
    (((potential X K 𝕂).filter A).filter fun e => Sum.inl y ∈ W.pins e).card =
      (univ.filter fun z => A (y, z, 0)).card := by
  symm
  refine card_bij (fun z _ => (y, z, 0)) ?_ ?_ ?_
  · simp
  · simp
  · rintro ⟨x, z, p⟩ h
    simp only [mem_filter, mem_potential, W.inl_mem_pins] at h
    obtain ⟨⟨rfl, h⟩, rfl⟩ := h
    exact ⟨z, mem_filter.mpr ⟨mem_univ _, h⟩, rfl⟩

theorem card_line_offers (A : Offer X K 𝕂 → Prop) [DecidablePred A]
    (a : D) (y : X) (z : Shade K 𝕂) :
    (((potential X K 𝕂).filter A).filter fun e =>
      Sum.inr (a, W.root a y, z) ∈ W.pins e).card =
        (univ.filter fun t => A (W.step a y t, z, 0)).card := by
  symm
  refine card_bij (fun t _ => (W.step a y t, z, 0)) ?_ ?_ ?_
  · simp [W.same]
  · exact fun _ _ _ _ h => W.inj a y (congrArg Prod.fst h)
  · rintro ⟨x, u, p⟩ h
    simp only [mem_filter, mem_potential, W.inr_mem_pins] at h
    obtain ⟨⟨rfl, h⟩, hx, rfl⟩ := h
    obtain ⟨t, rfl⟩ := W.onto a y x hx
    exact ⟨t, mem_filter.mpr ⟨mem_univ _, h⟩, rfl⟩

theorem degree_le (v : Vertex X D K 𝕂) :
    ((potential X K 𝕂).filter fun e => v ∈ W.pins e).card ≤
      Fintype.card K * Fintype.card 𝕂 := by
  rcases v with y | ⟨a, y, z⟩
  · simpa [Shade] using (W.card_point_offers (fun _ : Offer X K 𝕂 => True) y).le
  · by_cases hy : W.root a y = y
    · have hc := W.card_line_offers (fun _ => True) a y z
      rw [hy] at hc
      simp only [filter_true, card_univ] at hc
      exact hc.le.trans (Nat.le_mul_of_pos_left _ Fintype.card_pos)
    · have he : ((potential X K 𝕂).filter fun e =>
          Sum.inr (a, y, z) ∈ W.pins e) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro e h
        apply hy
        rw [← (W.inr_mem_pins.mp (mem_filter.mp h).2).1]
        exact W.fixed _ _
      rw [he, card_empty]
      exact Nat.zero_le _

/-- Padded offers supply the product of the time scale and the degree bound. -/
def system (K : Type) [Fintype K] [Zero K] [DecidableEq K] :
    Packing.System (Vertex X D K 𝕂) (Offer X K 𝕂)
      (Fintype.card D + 1) (Fintype.card K * Fintype.card 𝕂) where
  carrier := W.vertices K
  eligible := potential X K 𝕂
  edge := W.pins
  sub e _ := W.pins_subset e
  uniform e _ := W.card_pins e
  linear _ he _ hf := W.linear_pins ((mem_potential.mp he).trans (mem_potential.mp hf).symm)
  degree := W.degree_le

end Offers
end ADCP.General.Web
