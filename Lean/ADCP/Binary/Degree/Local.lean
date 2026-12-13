import ADCP.Binary.Degree.Tests

/-!
# Degree tests with the vertex's own condition removed

A present point admits all labels in the fixed palette for which all
directions are blocked. On a present line, vary the missing coordinate and
test only the remaining directions. Distinct directions use distinct rows.
Within a row, distinct first group coordinates use disjoint blocks.
-/

noncomputable section
open Cone Finset
open scoped BigOperators Classical

namespace ADCP.Palette
open ADCP.Geometry

variable {K H W : Type} {q : ℕ} [Field K] [Fintype K] [DecidableEq K]

def directions (y : Point K W) : Finset K := univ.filter (Valid y)

omit [DecidableEq K] in
@[simp] theorem mem_directions {y : Point K W} {i : K} :
    i ∈ directions y ↔ Valid y i := by simp [directions]

theorem card_directions {y : Point K W} (hy : Regular y) :
    (directions y).card = Fintype.card K - 2 := card_valid_directions hy

theorem card_other_directions {y : Point K W} {i : K} (hi : Valid y i) :
    ((directions y).erase i).card = Fintype.card K - 3 := by
  rw [card_erase_of_mem (mem_directions.mpr hi), card_directions hi.1]
  omega

section FixedPalette
variable [AddCommGroup W] [Fintype W]

abbrev startDegree (S : Finset W) (B : Act K W → Bool) (v : V K W) :=
  (system K W).deg (initial S B) v

abbrev startError (S : Finset W) (B : Act K W → Bool) (D : ℝ) :=
  (system K W).err (initial S B) D

/-- Translations for which the translated point is in reserve. -/
def reserveShifts (S : Finset W) (y : Point K W) (i : K) : Finset W :=
  univ.filter fun v => (base (vary y i v)).w ∉ S

theorem card_reserveShifts (S : Finset W) {y : Point K W} {i : K} (hi : Valid y i) :
    (reserveShifts S y i).card + S.card = Fintype.card W := by
  have he : (univ.filter fun v : W => (base (vary y i v)).w ∈ S).card = S.card := by
    refine card_bijective _ (Equiv.addLeft (base y).w).bijective ?_
    intro v
    simp [base_vary hi.2.2]
  rw [add_comm, ← he, reserveShifts, card_filter_add_card_filter_not, card_univ]

theorem verts_subset_initial_iff (hm : 4 ≤ Fintype.card K)
    {S : Finset W} {B : Act K W → Bool} {y : Point K W} (hy : Regular y) {w : W} :
    verts (y,w) ⊆ initial S B ↔
      (base y).w ∉ S ∧ w ∈ S ∧ ∀ i, Valid y i → B (query y i w) = true := by
  have h := active_iff (S := S) (B := B) (y := y) (w := w) hm
  rw [Packing.System.mem_active] at h
  change (y,w) ∈ potential ∧ verts (y,w) ⊆ initial S B ↔ _ at h
  simpa only [mem_potential, hy, true_and] using h

end FixedPalette

variable [AddCommGroup H] [NeZero q]

/-- Probe a point for a proposed backup label and a direction. -/
def pointTest (y : Point K (H × Fin q)) (w : H × Fin q) (i : K) :=
  query y i w

/-- Probe a translated point of a given line in another direction. -/
def lineTest (y : Point K (H × Fin q)) (a : K) (w v : H × Fin q) (i : K) :=
  query (vary y a v) i w

omit [DecidableEq K] in
theorem pointTest_inj (y : Point K (H × Fin q)) (w : H × Fin q) :
    Function.Injective (fun i => blockKey (pointTest y w i)) := by
  intro i j he
  exact add_right_cancel (show i + Cone.slope y = j + Cone.slope y from congrArg Prod.fst he)

omit [DecidableEq K] in
theorem pointTest_sep (y : Point K (H × Fin q)) {w v : H × Fin q} (hne : w.1 ≠ v.1)
    (i j : K) : blockKey (pointTest y w i) ≠ blockKey (pointTest y v j) := by
  intro he
  have hij := add_right_cancel (show i + Cone.slope y = j + Cone.slope y from congrArg Prod.fst he)
  subst j
  apply hne
  simpa [blockKey, pointTest, query, deltaW] using
    congrArg (fun x : K × K × H => x.2.2) he

theorem lineTest_inj (y : Point K (H × Fin q)) (a : K) (w v : H × Fin q) :
    Function.Injective (fun i => blockKey (lineTest y a w v i)) :=
  pointTest_inj (vary y a v) w

theorem lineTest_sep (y : Point K (H × Fin q)) (a : K) (w : H × Fin q)
    {v z : H × Fin q} (hne : v.1 ≠ z.1) {i : K} (hi : i ≠ a) (j : K) :
    blockKey (lineTest y a w v i) ≠ blockKey (lineTest y a w z j) := by
  intro he
  have hij := add_right_cancel (show i + Cone.slope y = j + Cone.slope y from congrArg Prod.fst he)
  subst j
  apply hne
  simpa [blockKey, lineTest, query_vary, hi] using
    congrArg (fun x : K × K × H => x.2.2) he

variable [Fintype H]

theorem deg_point_eq_passing (hm : 4 ≤ Fintype.card K)
    {S : Finset (H × Fin q)} {B : Act K (H × Fin q) → Bool}
    {y : Point K (H × Fin q)} (hy : Regular y) (hl : live S B (Sum.inl y)) :
    startDegree S B (Sum.inl y) =
      (passing S (directions y) (pointTest y) B).card := by
  change ((potential.filter (fun e => verts e ⊆ initial S B)).filter
    (fun e => Sum.inl y ∈ verts e)).card = _
  rw [filtered_degree_point _ hy]
  apply congrArg Finset.card
  ext w
  change (base y).w ∉ S at hl
  simp only [mem_filter, mem_univ, true_and, verts_subset_initial_iff hm hy, hl,
    passing, mem_directions, pointTest, not_false_eq_true]

theorem deg_line_eq_passing (hm : 4 ≤ Fintype.card K)
    {S : Finset (H × Fin q)} {B : Act K (H × Fin q) → Bool}
    {y : Point K (H × Fin q)} {a : K} (ha : Valid y a) {w : H × Fin q}
    (hl : live S B (Sum.inr (line y a w))) :
    startDegree S B (Sum.inr (line y a w)) =
      (passing (reserveShifts S y a) ((directions y).erase a) (lineTest y a w) B).card := by
  change ((potential.filter (fun e => verts e ⊆ initial S B)).filter
    (fun e => Sum.inr (line y a w) ∈ verts e)).card = _
  rw [filtered_degree_line _ ha w]
  apply congrArg Finset.card
  ext v
  change w ∈ S ∧ B (probe (line y a w)) = true at hl
  have hqa : B (query (vary y a v) a w) = true := by
    rw [← probe_line, line_vary]
    exact hl.2
  have hv : Regular (vary y a v) := ha.1
  simp only [mem_filter, mem_univ, true_and, verts_subset_initial_iff hm hv, hl.1,
    passing, reserveShifts, mem_erase, mem_directions, lineTest]
  constructor
  · rintro ⟨hr,hq⟩
    exact ⟨hr, fun i hi => hq i hi.2⟩
  · rintro ⟨hr,hq⟩
    refine ⟨hr, fun i hi => ?_⟩
    by_cases hia : i = a
    · subst i; exact hqa
    · exact hq i ⟨hia,hi⟩

end ADCP.Palette
