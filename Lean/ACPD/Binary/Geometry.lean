import Mathlib
import ACPD.Binary.Cone

/-!
# The point and line hypergraph

An edge records a regular point and a proposed backup label. It contains
that point and one colored line through it for each valid direction. The
ambient vertex type also contains invalid points and line records. These
extra elements have degree zero.
-/

noncomputable section
open Cone Finset
open scoped Classical

namespace ACPD.Geometry

abbrev V (K W : Type) := Point K W ⊕ Line K W
abbrev E (K W : Type) := Point K W × W

variable {K W : Type}

instance instFintypeLine [Fintype K] [DecidableEq K] [Fintype W] : Fintype (Line K W) :=
  Fintype.ofEquiv (K × (K → Bool) × (K → K) × (K → W) × W)
    ⟨fun x => ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2⟩,
     fun L => (L.i, L.t, L.a, L.rest, L.w), fun _ => rfl, fun _ => rfl⟩

variable [Field K] [Fintype K] [DecidableEq K]

theorem card_valid_directions {y : Point K W} (hy : Regular y) :
    (univ.filter (Valid y)).card = Fintype.card K - 2 := by
  have h : univ.filter (Valid y) = univ \ ({0, Cone.slope y} : Finset K) := by
    ext i
    simp [Valid, hy, not_or]
  rw [h, card_sdiff, inter_univ, card_pair (slope_ne hy).symm, card_univ]

section Potential
variable [Fintype W]

def validPoints : Finset (Point K W) := univ.filter Regular

def potential : Finset (E K W) := univ.filter fun e => Regular e.1

@[simp] theorem mem_validPoints {y : Point K W} : y ∈ validPoints ↔ Regular y := by
  simp [validPoints]

@[simp] theorem mem_potential {e : E K W} : e ∈ potential ↔ Regular e.1 := by
  simp [potential]

theorem potential_eq_product :
    (potential : Finset (E K W)) = validPoints ×ˢ univ := by
  ext e
  simp

theorem card_potential :
    (potential : Finset (E K W)).card =
      (validPoints : Finset (Point K W)).card * Fintype.card W := by
  rw [potential_eq_product, card_product, card_univ]

end Potential

variable [AddCommGroup W]

def verts (e : E K W) : Finset (V K W) :=
  insert (.inl e.1) ((univ.filter (Valid e.1)).image fun i => .inr (line e.1 i e.2))

@[simp] theorem inl_mem_verts {e : E K W} {y : Point K W} :
    Sum.inl y ∈ verts e ↔ y = e.1 := by
  simp [verts]

theorem inr_mem_verts {e : E K W} {L : Line K W} :
    Sum.inr L ∈ verts e ↔ Valid e.1 L.i ∧ line e.1 L.i e.2 = L := by
  simp only [verts, mem_insert, reduceCtorEq, false_or, mem_image, mem_filter,
    mem_univ, true_and, Sum.inr.injEq]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨hi, rfl⟩
  · exact fun h => ⟨L.i, h⟩

theorem line_mem_verts {y : Point K W} {i : K} (hi : Valid y i) (w : W) :
    Sum.inr (line y i w) ∈ verts (y, w) :=
  inr_mem_verts.mpr ⟨hi, rfl⟩

theorem card_verts_of_regular {e : E K W} (he : Regular e.1) :
    (verts e).card = Fintype.card K - 1 := by
  have hinj : Function.Injective (fun i => (Sum.inr (line e.1 i e.2) : V K W)) :=
    fun _ _ h => congrArg Line.i (Sum.inr.inj h)
  rw [verts, card_insert_of_notMem (by simp), card_image_of_injective _ hinj,
    card_valid_directions he]
  have hm : 1 < Fintype.card K := Fintype.one_lt_card
  omega

/-- If two edges contain the same point and the same line, they coincide. -/
theorem eq_of_point_line {e f : E K W} {y : Point K W} {L : Line K W}
    (hp : Sum.inl y ∈ verts e ∩ verts f) (hl : Sum.inr L ∈ verts e ∩ verts f) : e = f := by
  obtain ⟨hpe, hpf⟩ := mem_inter.mp hp
  obtain ⟨hle, hlf⟩ := mem_inter.mp hl
  exact Prod.ext ((inl_mem_verts.mp hpe).symm.trans (inl_mem_verts.mp hpf))
    (congrArg Line.w ((inr_mem_verts.mp hle).2.trans (inr_mem_verts.mp hlf).2.symm))

/-- Different edges share at most one vertex, even before restricting the
ambient edge labels to regular points. -/
theorem card_inter_le_one {e f : E K W} (hne : e ≠ f) :
    (verts e ∩ verts f).card ≤ 1 := by
  apply card_le_one.mpr
  rintro (y | L) ha (z | M) hb
  · exact congrArg Sum.inl ((inl_mem_verts.mp (mem_inter.mp ha).1).trans
      (inl_mem_verts.mp (mem_inter.mp hb).1).symm)
  · exact (hne (eq_of_point_line ha hb)).elim
  · exact (hne (eq_of_point_line hb ha)).elim
  · obtain ⟨hle, hlf⟩ := mem_inter.mp ha
    obtain ⟨hme, hmf⟩ := mem_inter.mp hb
    have heL := (inr_mem_verts.mp hle).2
    have heM := (inr_mem_verts.mp hme).2
    by_cases h : L.i = M.i
    · rw [h] at heL
      exact congrArg Sum.inr (heL.symm.trans heM)
    · obtain ⟨hp, hw⟩ := two_lines h
        (heL.trans (inr_mem_verts.mp hlf).2.symm)
        (heM.trans (inr_mem_verts.mp hmf).2.symm)
      exact (hne (Prod.ext hp hw)).elim

variable [Fintype W]

theorem card_verts {e : E K W} (he : e ∈ potential) :
    (verts e).card = Fintype.card K - 1 :=
  card_verts_of_regular (mem_potential.mp he)

def validLines : Finset (Line K W) :=
  (triples (fun _ : Line K W => True)).image lineOf

def vertices : Finset (V K W) := validPoints.disjSum validLines

def incident (v : V K W) : Finset (E K W) :=
  potential.filter fun e => v ∈ verts e

theorem mem_triples {A : Line K W → Prop} {z : Triple K W} :
    z ∈ triples A ↔ Valid z.1 z.2.1 ∧ A (lineOf z) := by
  simp [triples]

theorem mem_validLines {L : Line K W} :
    L ∈ validLines ↔ ∃ (y : Point K W) (i : K) (w : W), Valid y i ∧ line y i w = L := by
  constructor
  · intro h
    obtain ⟨⟨y,i,w⟩, ht, he⟩ := mem_image.mp h
    exact ⟨y,i,w, (mem_triples.mp ht).1, he⟩
  · rintro ⟨y,i,w,hi,rfl⟩
    exact mem_image.mpr ⟨(y,i,w), mem_triples.mpr ⟨hi, trivial⟩, rfl⟩

@[simp] theorem inl_mem_vertices {y : Point K W} :
    Sum.inl y ∈ vertices ↔ Regular y := by
  rw [vertices, inl_mem_disjSum, mem_validPoints]

@[simp] theorem inr_mem_vertices {L : Line K W} :
    Sum.inr L ∈ vertices ↔ L ∈ validLines :=
  inr_mem_disjSum

theorem mem_incident {e : E K W} {v : V K W} :
    e ∈ incident v ↔ e ∈ potential ∧ v ∈ verts e :=
  mem_filter

theorem verts_subset_vertices {e : E K W} (he : e ∈ potential) :
    verts e ⊆ vertices := by
  rintro (y | L) hv
  · rw [inl_mem_vertices, inl_mem_verts.mp hv]
    exact mem_potential.mp he
  · exact inr_mem_vertices.mpr (mem_validLines.mpr ⟨e.1, L.i, e.2, inr_mem_verts.mp hv⟩)

theorem incident_eq_empty {v : V K W} (hv : v ∉ vertices) : incident v = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro e he
  obtain ⟨hp, hv'⟩ := mem_incident.mp he
  exact hv (verts_subset_vertices hp hv')

/-- At a regular point the only free choice is the backup label. -/
def pointEquiv {y : Point K W} (hy : Regular y) :
    W ≃ ↥(incident (Sum.inl y)) where
  toFun w := ⟨(y,w), mem_incident.mpr ⟨mem_potential.mpr hy, inl_mem_verts.mpr rfl⟩⟩
  invFun e := e.val.2
  left_inv _ := rfl
  right_inv e := Subtype.ext (Prod.ext (inl_mem_verts.mp (mem_incident.mp e.property).2) rfl)

@[simp] theorem pointEquiv_apply {y : Point K W} (hy : Regular y) (w : W) :
    (pointEquiv hy w).val = (y,w) := rfl

/-- With any representative of a valid line as origin, its incident edges
are parameterized once each by adding to the omitted coordinate. -/
def lineEquiv {y : Point K W} {i : K} (hi : Valid y i) (w : W) :
    W ≃ ↥(incident (Sum.inr (line y i w))) where
  toFun v := ⟨(vary y i v, w), mem_incident.mpr ⟨mem_potential.mpr hi.1,
    inr_mem_verts.mpr ⟨hi, line_vary y i w v⟩⟩⟩
  invFun e := e.val.1.d i - y.d i
  left_inv v := by simp [vary]
  right_inv := by
    rintro ⟨⟨z,w'⟩,he⟩
    have h : line z i w' = line y i w := (inr_mem_verts.mp (mem_incident.mp he).2).2
    have hw : w' = w := congrArg Line.w h
    subst w'
    obtain ⟨v, rfl, _⟩ := line_param.mp h
    apply Subtype.ext
    simp [vary]

@[simp] theorem lineEquiv_apply {y : Point K W} {i : K} (hi : Valid y i) (w v : W) :
    (lineEquiv hi w v).val = (vary y i v, w) := rfl

/-- Sum over the backup labels instead of incident edge records. -/
theorem sum_incident_point {M : Type*} [AddCommMonoid M]
    {y : Point K W} (hy : Regular y) (f : E K W → M) :
    ∑ e ∈ incident (Sum.inl y), f e = ∑ w : W, f (y,w) := by
  rw [← sum_coe_sort]
  exact ((pointEquiv hy).sum_comp fun e => f e.val).symm

/-- Sum over the translations in a line instead of incident edge records. -/
theorem sum_incident_line {M : Type*} [AddCommMonoid M]
    {y : Point K W} {i : K} (hi : Valid y i) (w : W) (f : E K W → M) :
    ∑ e ∈ incident (Sum.inr (line y i w)), f e = ∑ v : W, f (vary y i v,w) := by
  rw [← sum_coe_sort]
  exact ((lineEquiv hi w).sum_comp fun e => f e.val).symm

theorem card_incident {v : V K W} (hv : v ∈ vertices) :
    (incident v).card = Fintype.card W := by
  rw [← Fintype.card_coe]
  cases v with
  | inl y => exact Fintype.card_congr (pointEquiv (inl_mem_vertices.mp hv)).symm
  | inr L =>
    obtain ⟨y, i, w, hi, rfl⟩ := mem_validLines.mp (inr_mem_vertices.mp hv)
    exact Fintype.card_congr (lineEquiv hi w).symm

theorem card_incident_le (v : V K W) : (incident v).card ≤ Fintype.card W := by
  by_cases hv : v ∈ vertices
  · exact (card_incident hv).le
  · simp [incident_eq_empty hv]

theorem vertices_eq_biUnion :
    (vertices : Finset (V K W)) = potential.biUnion verts := by
  ext v
  constructor
  · intro hv
    obtain ⟨e,he⟩ := card_pos.mp ((card_incident hv).symm ▸ Fintype.card_pos :
      0 < (incident v).card)
    exact mem_biUnion.mpr ⟨e, mem_incident.mp he⟩
  · intro hv
    obtain ⟨e,he,hve⟩ := mem_biUnion.mp hv
    exact verts_subset_vertices he hve

/-- The representative with the omitted coordinate set to zero. -/
def origin (L : Line K W) : Point K W := ⟨L.t, L.a, L.rest⟩

theorem origin_valid {L : Line K W} (hL : L ∈ validLines) : Valid (origin L) L.i := by
  obtain ⟨y,i,w,hi,rfl⟩ := mem_validLines.mp hL
  exact hi

theorem origin_zero {L : Line K W} (hL : L ∈ validLines) : (origin L).d L.i = 0 := by
  obtain ⟨y,i,w,_,rfl⟩ := mem_validLines.mp hL
  simp [origin, line]

theorem line_origin {L : Line K W} (hL : L ∈ validLines) :
    line (origin L) L.i L.w = L := by
  obtain ⟨y,i,w,_,rfl⟩ := mem_validLines.mp hL
  refine Line.ext rfl rfl rfl ?_ rfl
  funext a
  by_cases ha : a = i <;> simp [origin, line, ha]

omit [Field K] [Fintype K] [Fintype W] in
theorem vary_origin (y : Point K W) (i : K) (w : W) :
    vary (origin (line y i w)) i (y.d i) = y := by
  refine Point.ext rfl rfl ?_
  funext a
  by_cases ha : a = i <;> simp [origin, line, vary, ha]

/-- The parameter now equals the missing coordinate itself. -/
def missingEquiv {L : Line K W} (hL : L ∈ validLines) :
    W ≃ ↥(incident (Sum.inr L)) where
  toFun v := ⟨(vary (origin L) L.i v, L.w), mem_incident.mpr
    ⟨mem_potential.mpr (origin_valid hL).1, inr_mem_verts.mpr
      ⟨origin_valid hL, (line_vary _ _ _ _).trans (line_origin hL)⟩⟩⟩
  invFun e := e.val.1.d L.i
  left_inv v := by simp [vary, origin_zero hL]
  right_inv := by
    rintro ⟨⟨z,w⟩,he⟩
    have h : line z L.i w = L := (inr_mem_verts.mp (mem_incident.mp he).2).2
    apply Subtype.ext
    change (vary (origin L) L.i (z.d L.i), L.w) = (z,w)
    rw [← h]
    exact Prod.ext (vary_origin z _ w) rfl

@[simp] theorem missingEquiv_apply {L : Line K W} (hL : L ∈ validLines) (v : W) :
    (missingEquiv hL v).val = (vary (origin L) L.i v, L.w) := rfl

@[simp] theorem missingEquiv_coord {L : Line K W} (hL : L ∈ validLines) (v : W) :
    (missingEquiv hL v).val.1.d L.i = v :=
  (missingEquiv hL).left_inv v

/-! ## Global counts -/

theorem card_validPoints [CharP K 2] (hm : 4 ≤ Fintype.card K) :
    (validPoints : Finset (Point K W)).card * (Fintype.card K) ^ 2 =
      (Fintype.card K - 1) ^ 2 * Fintype.card (Point K W) :=
  regular_count hm

theorem card_validLines :
    (validLines : Finset (Line K W)).card =
      (validPoints : Finset (Point K W)).card * (Fintype.card K - 2) := by
  apply Nat.eq_of_mul_eq_mul_right (Fintype.card_pos (α := W))
  rw [validLines, ← line_double_count, triples_count, mul_assoc]
  rfl

theorem card_validLines_exact [CharP K 2] (hm : 4 ≤ Fintype.card K) :
    (validLines : Finset (Line K W)).card * (Fintype.card K) ^ 2 =
      (Fintype.card K - 1) ^ 2 * Fintype.card (Point K W) * (Fintype.card K - 2) := by
  rw [card_validLines, mul_right_comm, card_validPoints hm]

theorem card_validLines_le :
    (validLines : Finset (Line K W)).card ≤
      Fintype.card (Point K W) * (Fintype.card K - 2) := by
  rw [card_validLines]
  exact Nat.mul_le_mul_right _ (card_le_univ _)

theorem card_vertices :
    (vertices : Finset (V K W)).card =
      (validPoints : Finset (Point K W)).card * (Fintype.card K - 1) := by
  rw [vertices, card_disjSum, card_validLines, add_comm, ← Nat.mul_succ]
  have hm : 1 < Fintype.card K := Fintype.one_lt_card
  congr 1
  omega

theorem card_vertices_le :
    (vertices : Finset (V K W)).card ≤ Fintype.card (Point K W) * (Fintype.card K - 1) := by
  rw [card_vertices]
  exact Nat.mul_le_mul_right _ (card_le_univ _)

/-- At most `kL` potential edges meet a given potential edge, counting
the given edge too. This is the branching bound for decreasing chains. -/
theorem card_meeting_le {e : E K W} (he : e ∈ potential) :
    (potential.filter fun f => ¬ Disjoint (verts e) (verts f)).card ≤
      (Fintype.card K - 1) * Fintype.card W := by
  have hsub : (potential.filter fun f => ¬ Disjoint (verts e) (verts f)) ⊆
      (verts e).biUnion incident := by
    intro f hf
    obtain ⟨hf, h⟩ := mem_filter.mp hf
    obtain ⟨v,hve,hvf⟩ := not_disjoint_iff.mp h
    exact mem_biUnion.mpr ⟨v, hve, mem_incident.mpr ⟨hf,hvf⟩⟩
  refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
  rw [← card_verts he]
  exact sum_const_nat (fun v hv => card_incident (verts_subset_vertices he hv)) |>.le

/-! ## Restricting to a family of actual edges -/

theorem card_incident_le_of_subset {S : Finset (E K W)} (hS : S ⊆ potential) (v : V K W) :
    (S.filter fun e => v ∈ verts e).card ≤ Fintype.card W :=
  (card_le_card (filter_subset_filter _ hS)).trans (card_incident_le v)

theorem filtered_incident (A : E K W → Prop) [DecidablePred A] (v : V K W) :
    ((potential.filter A).filter fun e => v ∈ verts e) = (incident v).filter A := by
  ext e
  simp only [mem_filter, mem_incident, and_right_comm]

/-- The degree at a point after testing individual edges. -/
theorem filtered_degree_point (A : E K W → Prop) [DecidablePred A]
    {y : Point K W} (hy : Regular y) :
    ((potential.filter A).filter fun e => Sum.inl y ∈ verts e).card =
      (univ.filter fun w : W => A (y,w)).card := by
  rw [filtered_incident, card_filter, card_filter, sum_incident_point hy]

/-- The degree at a colored line after testing individual edges. -/
theorem filtered_degree_line (A : E K W → Prop) [DecidablePred A]
    {y : Point K W} {i : K} (hi : Valid y i) (w : W) :
    ((potential.filter A).filter fun e => Sum.inr (line y i w) ∈ verts e).card =
      (univ.filter fun v : W => A (vary y i v,w)).card := by
  rw [filtered_incident, card_filter, card_filter, sum_incident_line hi w]

end ACPD.Geometry
