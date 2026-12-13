import ADCP.Binary.Cone.Algebra

/-! # Single-coordinate actions and the inverse formula -/

namespace Cone
variable {K W : Type*}

/-! The finite model. A Bool is one binary coordinate, with true contributing its index. -/
@[ext] structure Point (K W : Type*) where
  t : K → Bool
  a : K → K
  d : K → W
instance [Fintype K] [Fintype W] [DecidableEq K] : Fintype (Point K W) :=
  Fintype.ofEquiv ((K → Bool) × (K → K) × (K → W))
    ⟨fun x => ⟨x.1, x.2.1, x.2.2⟩, fun x => (x.t, x.a, x.d),
     fun _ => rfl, fun _ => rfl⟩

@[ext] structure Act (K W : Type*) where
  row : K
  u : K
  v : W
  deriving Fintype

@[ext] structure Color (K W : Type*) where
  c : K
  δ : K
  w : W
  deriving Fintype

section Moves
variable [Field K] [AddCommGroup W] [DecidableEq K]

def move (x : Point K W) (e : Act K W) : Point K W :=
  ⟨fun k => if k = e.row then !(x.t k) else x.t k,
   fun k => x.a k + if k = e.row then e.u else 0,
   fun k => x.d k + if k = e.row then e.v else 0⟩

def back (y : Point K W) (e : Act K W) : Point K W :=
  move y ⟨e.row, e.u, -e.v⟩

variable [CharP K 2]

@[simp] theorem move_back (y : Point K W) (e : Act K W) :
    move (back y e) e = y := by
  apply Point.ext <;> funext k <;> by_cases h : k = e.row <;>
    simp [move, back, h, CharTwo.add_cancel_right]

@[simp] theorem back_move (x : Point K W) (e : Act K W) :
    back (move x e) e = x := by
  apply Point.ext <;> funext k <;> by_cases h : k = e.row <;>
    simp [move, back, h, CharTwo.add_cancel_right]

def translation (e : Act K W) : Point K W ≃ Point K W :=
  ⟨fun x => move x e, fun y => back y e, fun x => back_move x e, fun y => move_back y e⟩

end Moves

section Coordinates
variable [Field K] [AddCommGroup W] [Fintype K]

def h (x : Point K W) := ∑ k, if x.t k then k else 0
def p (x : Point K W) := ∑ k, x.a k
def l (x : Point K W) := ∑ k, k * x.a k
def r (x : Point K W) := ∑ k, k^2 * x.a k
def total (x : Point K W) := ∑ k, x.d k
def slope (y : Point K W) := r y / l y
def Regular (y : Point K W) : Prop := l y ≠ 0 ∧ r y ≠ 0
def deltaW (x : Point K W) (i : K) (w : W) := w - total x + x.d i

def base (y : Point K W) : Color K W :=
  ⟨h y, p y + (l y)^2 / r y, total y - y.d (slope y)⟩

/-- The raw primary test. Membership in the palette is imposed separately. -/
def Primary (y : Point K W) (c : Color K W) : Prop := Regular y ∧ base y = c

def row (x : Point K W) (c : Color K W) := h x + c.c
def shifted (x : Point K W) (c : Color K W) := p x + c.δ
def idx (x : Point K W) (c : Color K W) := ignoreRow (row x c) (shifted x c) (l x) (r x)
def GoodFor (x : Point K W) (c : Color K W) : Prop := Good (row x c) (shifted x c) (l x) (r x)

def preferred (x : Point K W) (c : Color K W) : Act K W :=
  ⟨row x c, increment (row x c) (shifted x c) (l x) (idx x c), deltaW x (idx x c) c.w⟩

variable [DecidableEq K]

@[simp] theorem p_move (x : Point K W) (e : Act K W) :
    p (move x e) = p x + e.u := by
  simp [p, move, Finset.sum_add_distrib]

@[simp] theorem l_move (x : Point K W) (e : Act K W) :
    l (move x e) = l x + e.row * e.u := by
  simp [l, move, mul_add, mul_ite, Finset.sum_add_distrib]

@[simp] theorem r_move (x : Point K W) (e : Act K W) :
    r (move x e) = r x + e.row^2 * e.u := by
  simp [r, move, mul_add, mul_ite, Finset.sum_add_distrib]

@[simp] theorem total_move (x : Point K W) (e : Act K W) :
    total (move x e) = total x + e.v := by
  simp [total, move, Finset.sum_add_distrib]

/-- Varying the ignored coordinate changes neither the proposed increment nor the query. -/
theorem deltaW_move (x : Point K W) (e : Act K W) (i : K) (w : W) :
    deltaW (move x e) i w =
      if i = e.row then deltaW x i w else deltaW x i w - e.v := by
  unfold deltaW
  rw [total_move]
  by_cases he : i = e.row <;> simp [move, he] <;> abel

variable [CharP K 2]

@[simp] theorem h_move (x : Point K W) (e : Act K W) :
    h (move x e) = h x + e.row := by
  have hv (k : K) : (if (move x e).t k then k else 0) =
      (if x.t k then k else 0) + (if k = e.row then k else 0) := by
    by_cases he : k = e.row
    · subst k
      cases hb : x.t e.row <;> simp [move, hb, CharTwo.add_self_eq_zero]
    · simp [move, he]
  unfold h
  simp_rw [hv, Finset.sum_add_distrib, Fintype.sum_ite_eq']

end Coordinates

section Inverse
variable [Field K] [CharP K 2] [AddCommGroup W] [Fintype K] [DecidableEq K]

omit [Fintype K] [DecidableEq K] in
private theorem shifted_iff (p δ a u : K) : p + u + a = δ ↔ p + δ + u = a := by
  rw [add_comm p δ, add_assoc δ, add_comm δ, CharTwo.add_eq_iff_eq_add (b := a),
      CharTwo.add_eq_iff_eq_add (b := δ), add_comm δ a]

omit [CharP K 2] in
private theorem third_iff (x : Point K W) (j u i : K) (v w : W) (hij : i ≠ j) :
    total (move x ⟨j,u,v⟩) - (move x ⟨j,u,v⟩).d i = w ↔ v = deltaW x i w := by
  rw [total_move]
  simp only [move, hij, ite_false, add_zero, deltaW]
  constructor
  · intro e
    rw [← e]
    abel
  · intro e
    rw [e]
    abel

/-- For every target satisfying `GoodFor x c`, `preferred x c` is the unique
    action leading to a regular endpoint having that raw primary colour. -/
theorem primary_iff (x : Point K W) (c : Color K W) (g : GoodFor x c) (e : Act K W) :
    Primary (move x e) c ↔ e = preferred x c := by
  rcases e with ⟨j,u,v⟩
  constructor
  · rintro ⟨⟨hln,hrn⟩, he⟩
    have hj := congrArg Color.c he
    have hp := congrArg Color.δ he
    have hw := congrArg Color.w he
    simp only [base, h_move] at hj
    have hje : j = row x c := by rw [row, ← hj, CharTwo.add_cancel_left]
    subst j
    simp only [base, p_move, l_move, r_move] at hln hrn hp
    have hc : OnCone (shifted x c + u) (l x + row x c*u) (r x + (row x c)^2*u) :=
      ⟨hln, hrn, (shifted_iff _ _ _ _).mp hp⟩
    obtain ⟨hi, hu⟩ := cone_reverse g.1 hc
    have hs : slope (move x ⟨row x c,u,v⟩) = idx x c := by
      simp only [slope, r_move, l_move, idx, hi]
    simp only [base, hs] at hw
    have hv := (third_iff x _ _ _ v c.w g.2.2).mp hw
    exact Act.ext rfl hu hv
  · intro he
    rw [he]
    obtain ⟨_,⟨hln,hrn,hp⟩,hi⟩ := cone_forward g
    have hs : slope (move x (preferred x c)) = idx x c := by
      simp only [slope, preferred, r_move, l_move]
      exact hi
    refine ⟨⟨?_,?_⟩, Color.ext ?_ ?_ ?_⟩
    · rw [l_move]
      exact hln
    · rw [r_move]
      exact hrn
    · simp only [base, h_move, preferred, row, CharTwo.add_cancel_left]
    · simp only [base, p_move, l_move, r_move]
      exact (shifted_iff _ _ _ _).mpr hp
    · simp only [base, hs]
      exact (third_iff x _ _ _ _ _ g.2.2).mpr rfl

end Inverse

end Cone
