import Mixed.Product.Moments

/-!
# The Clark–Suen inequality

Assign each vertex of the first graph to a center that covers it. A
minimum product cover projects to a set in the second graph for each
class. The missing vertices in these projections are counted one layer
at a time, using minimality of the first set of centers.
-/

noncomputable section
namespace ACPD.Mixed.Factor
open Finset
open scoped Classical BigOperators

private theorem sum_fiber_card {V I : Type} [Fintype I] [DecidableEq I]
    (S : Finset V) (f : V → I) :
    (∑ i, (S.filter fun x => f x = i).card) = S.card := by
  simpa using sum_card_fiberwise_eq_card_filter S univ f

/-- A product cover of size `z` satisfies `γ(A) γ(B) ≤ 2z`. -/
theorem clark_suen (A B : Factor) :
    dominationNumber A.G * dominationNumber B.G ≤ 2 * dominationNumber (A.box B).G := by
  obtain ⟨S,hS,hs⟩ := dominationNumber_spec A.G
  obtain ⟨Z,hZ,hz⟩ := dominationNumber_spec (A.G □ B.G)
  rw [isDominatingSet_iff] at hS hZ
  have hass (x : A.V) : ∃ i : S, x = i.val ∨ A.G.Adj x i.val := by
    obtain ⟨i,hi,h⟩ := hS x
    exact ⟨⟨i,hi⟩,h⟩
  choose c hc using hass
  let row (i : S) := Z.filter fun z => c z.1 = i
  let proj (i : S) := (row i).image Prod.snd
  let missed (i : S) (y : B.V) := ¬ ∃ b ∈ proj i, y = b ∨ B.G.Adj y b
  let holes (i : S) := univ.filter (missed i)
  let bad (y : B.V) := univ.filter fun i => missed i y
  let layer (y : B.V) := Z.filter fun z => z.2 = y
  have hrow (i : S) : dominationNumber B.G ≤ (row i).card + (holes i).card := by
    have h : IsDominatingSet B.G (proj i ∪ holes i) := by
      rw [isDominatingSet_iff]
      intro y
      by_cases hy : missed i y
      · exact ⟨y, mem_union_right _ (mem_filter.mpr ⟨mem_univ _,hy⟩), Or.inl rfl⟩
      obtain ⟨b,hb,hby⟩ := not_not.mp hy
      exact ⟨b,mem_union_left _ hb,hby⟩
    exact (dominationNumber_le h).trans ((card_union_le ..).trans
      (Nat.add_le_add_right card_image_le _))
  have hcol (y : B.V) : (bad y).card ≤ (layer y).card := by
    let T := (layer y).image Prod.fst
    let U := ((bad y)ᶜ).image (fun i : S => i.val)
    have h : IsDominatingSet A.G (T ∪ U) := by
      rw [isDominatingSet_iff]
      intro x
      by_cases hi : c x ∈ bad y
      · have hm : missed (c x) y := (mem_filter.mp hi).2
        obtain ⟨⟨a,b⟩,hab,hxy⟩ := hZ (x,y)
        have hcon (ha : x = a) (hb : y = b ∨ B.G.Adj y b) : False := by
          have hz' : (a,b) ∈ row (c x) :=
            mem_filter.mpr ⟨hab,congrArg c ha.symm⟩
          exact hm ⟨b,mem_image.mpr ⟨(a,b),hz',rfl⟩,hb⟩
        rcases hxy with he | he
        · exact (hcon (Prod.mk.inj he).1 (Or.inl (Prod.mk.inj he).2)).elim
        rcases SimpleGraph.boxProd_adj.mp he with he | he
        · have hz' : (a,b) ∈ layer y := mem_filter.mpr ⟨hab,he.2.symm⟩
          exact ⟨a,mem_union_left _ (mem_image.mpr ⟨(a,b),hz',rfl⟩),Or.inr he.1⟩
        · exact (hcon he.2 (Or.inr he.1)).elim
      · exact ⟨(c x).val,mem_union_right _ (mem_image_of_mem _ (mem_compl.mpr hi)),hc x⟩
    have low := (dominationNumber_le h).trans (card_union_le ..)
    have hu : U.card ≤ (bad y)ᶜ.card := card_image_le
    have ht : T.card ≤ (layer y).card := card_image_le
    have he : (bad y)ᶜ.card + (bad y).card = S.card := by
      rw [card_compl, Nat.sub_add_cancel (card_le_univ _), Fintype.card_coe]
    omega
  have he : (∑ i, (holes i).card) = ∑ y, (bad y).card := by
    simp only [holes, bad, card_filter]
    rw [sum_comm]
  have hr : (∑ i, (row i).card) = Z.card := sum_fiber_card Z (fun z => c z.1)
  have hl : (∑ y, (layer y).card) = Z.card := sum_fiber_card Z Prod.snd
  have h := sum_le_sum (s := univ) (fun i _ => hrow i)
  rw [sum_const, card_univ, Fintype.card_coe, hs, smul_eq_mul, sum_add_distrib, hr, he] at h
  have h' := (sum_le_sum (s := univ) (fun y _ => hcol y)).trans_eq hl
  change dominationNumber A.G * dominationNumber B.G ≤ 2 * dominationNumber (A.G □ B.G)
  rw [← hz, two_mul]
  exact h.trans (Nat.add_le_add_left h' _)

/-- Clark–Suen in terms of the fraction of selected vertices. -/
theorem frac_box_lower (A B : Factor) :
    A.frac * B.frac / 2 ≤ (A.box B).frac := by
  have h : (dominationNumber A.G : ℝ) * dominationNumber B.G ≤
      2 * dominationNumber (A.box B).G := by exact_mod_cast clark_suen A B
  simp only [frac, card_box, Nat.cast_mul]
  field_simp
  linarith only [h]

end ACPD.Mixed.Factor
