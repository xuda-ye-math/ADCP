import Supplement.Cubes.Basic

/-!
# A twelve-word cover of the six-dimensional binary cube

The weights in the first and last triples are (0,1), (1,3), (2,0)
or (3,2). We check directly that every input agrees with a listed
word outside one position.
-/

noncomputable section
namespace ADCP.Mixed.Cube

private def code : List (Word 6) :=
  [![0,0,0,1,0,0], ![0,0,0,0,1,0], ![0,0,0,0,0,1],
   ![1,0,0,1,1,1], ![0,1,0,1,1,1], ![0,0,1,1,1,1],
   ![1,1,0,0,0,0], ![1,0,1,0,0,0], ![0,1,1,0,0,0],
   ![1,1,1,1,1,0], ![1,1,1,1,0,1], ![1,1,1,0,1,1]]

private lemma test : ∀ a b c d e f : Bit,
    ∃ y ∈ code, ∃ i : Fin 6, ∀ j, j ≠ i → ![a,b,c,d,e,f] j = y j := by
  decide +kernel

private theorem dom : IsDominatingSet (cube 6).G code.toFinset := by
  apply isDominatingSet_iff.mpr
  intro x
  change Word 6 at x
  obtain ⟨y,hy,i,hi⟩ := test (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)
  have hx : ![x 0,x 1,x 2,x 3,x 4,x 5] = x := by
    ext j
    fin_cases j <;> rfl
  rw [hx] at hi
  have hym : y ∈ code.toFinset := List.mem_toFinset.mpr hy
  refine ⟨y, hym, ?_⟩
  by_cases he : x i = y i
  · exact Or.inl (funext fun j => if h : j = i then h ▸ he else hi j h)
  · exact Or.inr ⟨i,(SimpleGraph.top_adj _ _).mpr he,hi⟩

theorem six : 4 * g 6 < 1 := by
  have h : dominationNumber (cube 6).G ≤ 12 :=
    (dominationNumber_le dom).trans (List.toFinset_card_le (l := code))
  rw [g, Factor.frac, cube_card]
  have h' : (dominationNumber (cube 6).G : ℝ) ≤ 12 := by exact_mod_cast h
  norm_num
  linarith

end ADCP.Mixed.Cube
