import General.Primary.Rate

/-! # Point and line costs away from the exceptional positions -/

noncomputable section
namespace ADCP.General.Frame
open Finset
open scoped Classical BigOperators

variable {F K : Type} [Field F] [Fintype F] [DecidableEq F] [Fintype K] [DecidableEq K]
    {τ : ℝ}
variable {𝕂 A B C : Type} {L : ℕ}
    [AddCommGroup K] [Module F K] [Field 𝕂] [Algebra F 𝕂] [Fintype 𝕂] [DecidableEq 𝕂]
    [Fintype A] [Nonempty A] [Fintype B] [Nonempty B] [Fintype C] [Nonempty C]
    (g : Frame F K 𝕂)
    {f : A → Prop} {b : B → Prop}
    (hf : (𝔼 v, Tests.ind (f v)) = markRate (Fintype.card K))
    (hb : (𝔼 v, Tests.ind (b v)) = 1 - ratio (Fintype.card K) τ)

variable (hm : 3 ≤ Fintype.card K) (ht : τ < 1) (W : Finset 𝕂)
  (hW : W.card = ⌊ratio (Fintype.card K) τ * Fintype.card 𝕂 *
      (1 - markRate (Fintype.card K)) ^ (Fintype.card Fˣ - 1)⌋₊)

omit [AddCommGroup K] [DecidableEq 𝕂] [Field 𝕂] in
include hW hm ht in
theorem firstRound :
    |(W.card:ℝ) * firstChance F K - firstRate F K τ * Fintype.card 𝕂| ≤ width F K := by
  let x := ratio (Fintype.card K) τ * Fintype.card 𝕂 *
    (1 - markRate (Fintype.card K)) ^ (Fintype.card Fˣ - 1)
  have hx : 0 ≤ x := mul_nonneg (mul_nonneg (ratio_pos hm ht).le (Nat.cast_nonneg _))
    (pow_nonneg (sub_pos.mpr (markRate_lt_one hm)).le _)
  have hw₁ : (W.card:ℝ) ≤ x := hW ▸ Nat.floor_le hx
  have hw₂ : x < W.card + (1:ℝ) := by rw [hW]; exact Nat.lt_floor_add_one _
  have hd : |(W.card:ℝ) - x| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  have hwidth : (1:ℝ) ≤ width F K := by exact_mod_cast (by unfold width; omega : 1 ≤ width F K)
  rw [show firstRate F K τ * Fintype.card 𝕂 = x * firstChance F K by
    unfold x firstRate; ring, ← sub_mul, abs_mul, abs_of_pos (firstChance_pos F hm)]
  exact (mul_le_of_le_one_left (firstChance_pos F hm).le hd).trans
    ((firstChance_le F hm).trans hwidth)

include hf hb hm ht

include hW in
theorem firstPointCost (Y : State K 𝕂 L) (hY : sum₁ Y.2.1 ≠ 0) :
    (𝔼 s : Trial K 𝕂 A B C, (g.web L).pointCost (g.primary (flags f b s))
      (g.firstLine (flags f b s) W) (firstRate F K τ * Fintype.card 𝕂) Y) ≤
        Tests.costFactor (Fintype.card K) (width F K) * Fintype.card 𝕂 := by
  let S : Finset (Shade K 𝕂) := ({0} : Finset K) ×ˢ W
  let P (z : Shade K 𝕂) := g.regular Y.2.1 z.2
  let T := S.filter P
  have hS : S.card = W.card := by simp [S]
  have hs (z : Shade K 𝕂) : z ∈ S ↔ z.1 = 0 ∧ z.2 ∈ W := by simp only [S, mem_product, mem_singleton]
  have herr : S.card ≤ T.card + width F K := by
    have he : S.filter (fun z => ¬P z) =
        ({0} : Finset K) ×ˢ (W.filter fun w => ¬g.regular Y.2.1 w) := by
      ext z
      simp only [mem_filter, hs, P, mem_product, mem_singleton, and_assoc]
    have hi := g.card_irregular_target_le hY W
    have hc := card_filter_add_card_filter_not (s := S) P
    rw [he,card_product,card_singleton,one_mul] at hc
    unfold T width
    omega
  unfold Web.pointCost
  refine Tests.costBound _ _ S T (g.firstPointTests Y) (fun v => ¬f v) (fun v => ¬b v)
    (fun _ _ _ => True) _ _ _ (firstChance F K) _ Fintype.card_pos (firstChance_pos F hm).le
    (firstChance_le F hm) ?_ (filter_subset _ _) herr ?_ ?_ ?_ ?_ ?_
  · simpa only [Fintype.card_prod, Shade] using card_le_univ S
  · rw [hS]
    exact firstRound hm ht W hW
  · intro s _ z hz
    obtain ⟨h₁,h₂,_⟩ := (g.pass_first _ _ _ _).mp hz
    exact (hs z).mpr ⟨h₁,h₂⟩
  · intro s h z hz
    obtain ⟨h₁,h₂⟩ := (hs z).mp (mem_filter.mp hz).1
    exact g.firstPointTests_iff f b s W Y z h h₁ h₂
  · intro z hz
    exact g.firstPointTests_mean hf hb (mem_filter.mp hz).2
  · exact g.firstPointTests_sparse Y T (fun z hz => ((hs z).mp (mem_filter.mp hz).1).1)

theorem firstLineCost (a : Dir F K) (Y : State K 𝕂 L) (z : Shade K 𝕂)
    (hz : z.2 ≠ g.label a Y.2.1) :
    (𝔼 s : Trial K 𝕂 A B C, (g.web L).lineCost (g.primary (flags f b s))
      (g.firstLine (flags f b s) W) (firstRate F K τ * Fintype.card 𝕂) a Y z) ≤
        Tests.costFactor (Fintype.card K) (width F K) * Fintype.card 𝕂 := by
  let P x := g.regular (Y.2.1 + g.axis a x) z.2
  let T := univ.filter P
  have herr : (univ : Finset 𝕂).card ≤ T.card + width F K := by
    have hi := g.card_irregular_line_le hz univ
    have hc := card_filter_add_card_filter_not (s := univ) P
    change (univ.filter fun x => ¬P x).card ≤ _ at hi
    unfold T width
    omega
  unfold Web.lineCost
  refine Tests.costBound _ _ univ T (g.firstLineTests a Y z.2) (fun v => ¬f v) (fun v => ¬b v)
    (fun _ _ _ => True) _ _ _ (firstRate F K τ) _ Fintype.card_pos (firstRate_pos F hm ht).le
    (firstRate_le F hm ht) ?_ (filter_subset _ _) herr ?_ (fun _ _ _ _ => mem_univ _) ?_ ?_ ?_
  · rw [card_univ]; exact Nat.le_mul_of_pos_left _ (by omega)
  · rw [card_univ, mul_comm, sub_self, abs_zero]
    positivity
  · intro s h x _
    exact g.firstLineTests_iff f b s W a Y z h x
  · intro x hx
    exact g.firstLineTests_mean hf hb (mem_filter.mp hx).2
  · exact g.firstLineTests_sparse a Y z.2 T

end ADCP.General.Frame
