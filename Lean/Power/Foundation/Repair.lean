import Power.Foundation.Basic

/-! # Repairing missing labels using a cover of any suffix -/

noncomputable section
namespace ADCP.Power
open Finset
open scoped Classical

variable {V : Type} {G : SimpleGraph V}

private theorem append_adj_left {b d : ℕ} {x y : Vec V b} (h : Adj G x y) (z : Vec V d) :
    Adj G (Fin.append x z) (Fin.append y z) := by
  obtain ⟨i, hi, he⟩ := h
  refine ⟨Fin.castAdd d i, by simpa only [Fin.append_left] using hi, ?_⟩
  refine Fin.addCases (fun j hj => ?_) (fun j _ => ?_)
  · rw [Fin.append_left, Fin.append_left]
    exact he j fun hji => hj (congrArg _ hji)
  · rw [Fin.append_right, Fin.append_right]

private theorem append_touch_right {b d : ℕ} (x : Vec V b) {z t : Vec V d} (h : Touch G z t) :
    Touch G (Fin.append x z) (Fin.append x t) := by
  rcases h with rfl | ⟨i, hi, he⟩
  · exact Or.inl rfl
  refine Or.inr ⟨Fin.natAdd b i, by simpa only [Fin.append_right] using hi, ?_⟩
  refine Fin.addCases (fun j _ => ?_) (fun j hj => ?_)
  · rw [Fin.append_left, Fin.append_left]
  · rw [Fin.append_right, Fin.append_right]
    exact he j fun hji => hj (congrArg _ hji)

variable [Fintype V]

/-- For one target color, take all suffixes at prefixes of this color, and
only the dominating suffixes at prefixes whose neighbors miss the color. -/
private theorem repair_color {b d Q : ℕ} (C : Vec V b → Fin Q) (c : Fin Q)
    {S : Finset (Vec V d)} (hS : Dominates G S) :
    gamma G (b + d) ≤ (univ.filter fun x => C x = c).card * Fintype.card V ^ d +
      (univ.filter fun x => ¬ Sees G C x c).card * S.card := by
  let A := univ.filter fun x => C x = c
  let B := univ.filter fun x => ¬ Sees G C x c
  let pairs : Finset (Vec V b × Vec V d) := A ×ˢ univ ∪ B ×ˢ S
  let join := fun w : Vec V b × Vec V d => Fin.append w.1 w.2
  have hdom : Dominates G (pairs.image join) := by
    intro w
    let x : Vec V b := fun i => w (Fin.castAdd d i)
    let z : Vec V d := fun j => w (Fin.natAdd b j)
    have hw : Fin.append x z = w := Fin.append_castAdd_natAdd
    rw [← hw]
    by_cases h : Sees G C x c
    · obtain ⟨y, hxy, hy⟩ := h
      have hmem : (y, z) ∈ pairs := mem_union_left _ <|
        mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, hy⟩, mem_univ _⟩
      exact ⟨_, mem_image_of_mem join hmem, Or.inr (append_adj_left hxy z)⟩
    · obtain ⟨t, ht, hzt⟩ := hS z
      have hmem : (x, t) ∈ pairs := mem_union_right _ <|
        mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, h⟩, ht⟩
      exact ⟨_, mem_image_of_mem join hmem, append_touch_right x hzt⟩
  calc
    _ ≤ (pairs.image join).card := gamma_le hdom
    _ ≤ pairs.card := card_image_le
    _ ≤ (A ×ˢ (univ : Finset (Vec V d))).card + (B ×ˢ S).card := card_union_le _ _
    _ = _ := by rw [card_product, card_product, card_univ, card_vec]

/-- Sum the repair estimate over all target colors. -/
theorem repair_count (G : SimpleGraph V) {b d Q : ℕ} (C : Vec V b → Fin Q) :
    Q * gamma G (b + d) ≤
      Fintype.card V ^ b * Fintype.card V ^ d + missing G C * gamma G d := by
  obtain ⟨S, hS, hs⟩ := gamma_spec G d
  have hmiss : (∑ c, (univ.filter fun x => ¬ Sees G C x c).card) = missing G C := by
    simp only [missing, card_filter, Fintype.sum_prod_type_right]
  have h := sum_le_sum (s := univ) (fun c _ => repair_color C c hS)
  rw [sum_add_distrib, ← sum_mul, ← sum_mul, hmiss, sum_card_fiberwise_eq_card_filter, hs] at h
  simpa using h

end ADCP.Power
