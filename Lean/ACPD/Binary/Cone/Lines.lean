import ACPD.Binary.Cone.Action

/-! # The second assignment and its lines -/

namespace Cone
variable {K W : Type*}

section Backup
variable [Field K] [Fintype K] [AddCommGroup W]

def Valid (y : Point K W) (i : K) : Prop := Regular y ∧ i ≠ 0 ∧ i ≠ slope y
def backup (y : Point K W) (w : W) : Color K W := ⟨h y + slope y, p y, w⟩
def query (y : Point K W) (i : K) (w : W) : Act K W :=
  ⟨i + slope y, l y / slope y, deltaW y i w⟩

omit [AddCommGroup W] in
theorem slope_ne {y : Point K W} (hy : Regular y) : slope y ≠ 0 :=
  div_ne_zero hy.2 hy.1

variable [DecidableEq K] [CharP K 2]

private theorem back_row (y : Point K W) (i u : K) (v w : W) :
    row (back y ⟨i,u,v⟩) (backup y w) = i + slope y := by
  simp only [row, back, backup, h_move, add_add_add_comm (h y) i (h y),
    CharTwo.add_self_eq_zero, zero_add]

private theorem back_shifted (y : Point K W) (i u : K) (v w : W) :
    shifted (back y ⟨i,u,v⟩) (backup y w) = u := by
  simp only [shifted, back, backup, p_move, add_comm (p y) u, CharTwo.add_cancel_right]

theorem back_den (y : Point K W) (i u : K) (v w : W) :
    let x := back y ⟨i,u,v⟩
    let c := backup y w
    l x + row x c * shifted x c = l y + slope y*u := by
  dsimp only
  rw [back_row, back_shifted]
  simp only [back, l_move, add_mul, add_comm (i*u) (slope y*u), cancelMiddle]

/-- Exactly one value of u is exceptional, independently of v and w. -/
theorem exceptional_iff {y : Point K W} (hy : Regular y) (i u : K) (v w : W) :
    let x := back y ⟨i,u,v⟩
    let c := backup y w
    l x + row x c * shifted x c = 0 ↔ u = l y / slope y := by
  dsimp only
  rw [back_den, CharTwo.add_eq_zero, eq_div_iff (slope_ne hy), mul_comm, eq_comm]

private theorem back_num {y : Point K W} (hy : Regular y) (i u : K) (v w : W) :
    let x := back y ⟨i,u,v⟩
    let c := backup y w
    r x + row x c * l x = i * (l y + slope y * u) := by
  dsimp only
  rw [back_row]
  simp only [back, r_move, l_move]
  have hs : r y = slope y * l y := (div_mul_cancel₀ _ hy.1).symm
  calc
    _ = (r y + i^2*u) + (r y + i^2*u) + i * (l y + slope y*u) := by
      rw [hs]
      ring
    _ = _ := by rw [CharTwo.add_self_eq_zero, zero_add]

/-- For all nonexceptional actions the unique primary action `preferred x c` equals `query y i w`. -/
theorem backup_formula {y : Point K W} {i u : K} (v w : W)
    (hi : Valid y i) (hu : u ≠ l y / slope y) :
    let x := back y ⟨i,u,v⟩
    let c := backup y w
    GoodFor x c ∧ idx x c = i ∧ preferred x c = query y i w := by
  let x := back y ⟨i,u,v⟩
  let c := backup y w
  have hd : l x + row x c * shifted x c ≠ 0 := mt (exceptional_iff hi.1 i u v w).mp hu
  have hj : row x c = i + slope y := back_row y i u v w
  have hp : shifted x c = u := back_shifted y i u v w
  have hx : idx x c = i := by
    rw [idx, ignoreRow, div_eq_iff hd]
    exact (back_num hi.1 i u v w).trans (congrArg (i * ·) (back_den y i u v w).symm)
  have hij : i ≠ row x c := by
    rw [hj]
    exact fun e => slope_ne hi.1 (add_left_cancel (e.symm.trans (add_zero i).symm))
  have g : GoodFor x c := ⟨hd, fun e => hi.2.1 (hx.symm.trans e),
    fun e => hij (hx.symm.trans e)⟩
  refine ⟨g, hx, ?_⟩
  change preferred x c = query y i w
  rw [preferred, hx, hj, hp]
  apply Act.ext
  · rfl
  · simp only [query, increment, x, back, l_move, CharTwo.add_cancel_right,
      CharTwo.add_cancel_left]
  · simp only [c, backup, x, back, query, deltaW_move, ite_true]

def PrimaryReach (B : Act K W → Bool) (x : Point K W) (c : Color K W) : Prop :=
  ∃ e, B e = false ∧ Primary (move x e) c

def Reach (B : Act K W → Bool) (Φ : Point K W → Color K W)
    (x : Point K W) (c : Color K W) : Prop :=
  ∃ e, B e = false ∧ Φ (move x e) = c

/-- A matched, unblocked nonexceptional action contributes a genuinely new pair. -/
theorem fresh_pair (B : Act K W → Bool) (Φ : Point K W → Color K W)
    {y : Point K W} {i u : K} {v w : W} (hi : Valid y i) (hu : u ≠ l y / slope y)
    (hq : B (query y i w) = true) (hav : B ⟨i,u,v⟩ = false) (hc : Φ y = backup y w) :
    let x := back y ⟨i,u,v⟩
    let c := backup y w
    Reach B Φ x c ∧ ¬ PrimaryReach B x c := by
  obtain ⟨g,_,ha⟩ := backup_formula v w hi hu
  refine ⟨⟨⟨i,u,v⟩, hav, by rw [move_back, hc]⟩, ?_⟩
  rintro ⟨e, hbe, he⟩
  rw [(primary_iff _ _ g e).mp he, ha, hq] at hbe
  contradiction

end Backup

/-! A coloured line keeps its direction, all the bits and second coordinates,
    every third coordinate except one (replaced by zero), and the label w. -/
@[ext] structure Line (K W : Type*) where
  i : K
  t : K → Bool
  a : K → K
  rest : K → W
  w : W

section Lines
variable [DecidableEq K] [AddCommGroup W]

def line (y : Point K W) (i : K) (w : W) : Line K W :=
  ⟨i, y.t, y.a, fun k => if k = i then 0 else y.d k, w⟩

def vary (y : Point K W) (i : K) (v : W) : Point K W :=
  { y with d := fun k => y.d k + if k = i then v else 0 }

@[simp] theorem line_vary (y : Point K W) (i : K) (w v : W) :
    line (vary y i v) i w = line y i w := by
  refine Line.ext rfl rfl rfl ?_ rfl
  funext k
  by_cases hk : k = i <;> simp [line, vary, hk]

/-- Varying the omitted coordinate parametrizes the whole line, once each. -/
theorem line_param {y z : Point K W} {i : K} {w : W} :
    line z i w = line y i w ↔ ∃! v, z = vary y i v := by
  constructor
  · intro e
    refine ⟨z.d i - y.d i, Point.ext (congrArg Line.t e) (congrArg Line.a e) ?_, ?_⟩
    · funext k
      by_cases hk : k = i
      · simp [hk, vary]
      · simpa [line, vary, hk] using congrFun (congrArg Line.rest e) k
    · intro v hv
      rw [hv]
      simp [vary]
  · rintro ⟨v,rfl,_⟩
    exact line_vary _ _ _ _

/-- Two distinct directions through the same edge determine its endpoint and label. -/
theorem two_lines {y z : Point K W} {i j : K} {w w' : W} (hne : i ≠ j)
    (ei : line y i w = line z i w') (ej : line y j w = line z j w') :
    y = z ∧ w = w' := by
  refine ⟨Point.ext (congrArg Line.t ei) (congrArg Line.a ei) ?_, congrArg Line.w ei⟩
  funext k
  by_cases hk : k = i
  · subst k
    simpa [line, hne] using congrFun (congrArg Line.rest ej) i
  · simpa [line, hk] using congrFun (congrArg Line.rest ei) k

variable [Field K] [Fintype K]

omit [Field K] in
@[simp] theorem total_vary (y : Point K W) (i : K) (v : W) :
    total (vary y i v) = total y + v := by
  simp [total, vary, Finset.sum_add_distrib]

theorem query_vary (y : Point K W) (i k : K) (v w : W) :
    query (vary y i v) k w =
      ⟨k + slope y, l y / slope y, if k = i then deltaW y k w else deltaW y k w - v⟩ := by
  refine Act.ext rfl rfl ?_
  simp only [query, deltaW, total_vary]
  by_cases e : k = i <;> simp [vary, e] <;> abel

theorem base_vary {y : Point K W} {i : K} (hi : i ≠ slope y) (v : W) :
    (base (vary y i v)).w = (base y).w + v := by
  have hs : slope (vary y i v) = slope y := rfl
  simp only [base, hs, total_vary]
  simp [vary, Ne.symm hi]
  abel

variable [CharP K 2]

def recover (x : Point K W) (c : Color K W) : Line K W :=
  line (move x ⟨idx x c, shifted x c, 0⟩) (idx x c) c.w

omit [Fintype K] [CharP K 2] in
private lemma line_move (x : Point K W) (i u : K) (v w : W) :
    line (move x ⟨i,u,0⟩) i w = line (move x ⟨i,u,v⟩) i w := by
  refine Line.ext rfl rfl rfl ?_ rfl
  funext k
  by_cases hk : k = i <;> simp [move, line, hk]

/-- The recovery function uses only the source and target, never the matching. -/
theorem recover_spec {y : Point K W} {i u : K} (v w : W)
    (hi : Valid y i) (hu : u ≠ l y / slope y) :
    recover (back y ⟨i,u,v⟩) (backup y w) = line y i w := by
  rw [recover, (backup_formula v w hi hu).2.1, back_shifted, line_move _ _ _ v, move_back]
  rfl

end Lines

end Cone
