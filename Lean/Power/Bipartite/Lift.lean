import ADCP.Binary.Permutations
import Power.Foundation.Update
import ADCP.Binary.Existence
import Power.Foundation.Basic

/-!
# Lifting a coloring through a bipartition

Block parity changes across every edge. The two parities use independent
permutations of the inner colors. At a neighbor, the table of permitted
increments changes only in the moving block, so we pay for a query of
that block at the destination.
-/

noncomputable section
namespace ADCP.Power
open Filter Finset
open scoped BigOperators Classical

namespace Lift
open Blocks
open LocalCode (Code translate translate_here translate_there)

variable {V : Type} {G : SimpleGraph V} {p : V → ZMod 2} {b q : ℕ}

def parity (p : V → ZMod 2) (x : Vec V b) : ZMod 2 := ∑ i, p (x i)

lemma parity_adj (hp : Flips G p) {x y : Vec V b} (h : Adj G x y) :
    parity p y = parity p x + 1 := by
  obtain ⟨i, hi, heq⟩ := h
  unfold parity
  rw [← univ.sum_erase_add _ (mem_univ i),
    ← univ.sum_erase_add (fun j => p (x j)) (mem_univ i), hp _ _ hi, add_assoc]
  exact congrArg (· + (p (x i) + 1))
    (sum_congr rfl fun j hj => congrArg p (heq j (mem_erase.mp hj).1).symm)

def label (p : V → ZMod 2) (F : Vec V b → Fin q) (π : Code q) (x : Vec V b) : Fin q :=
  π (parity p x) (F x)

variable [Fintype V]

def moves (G : SimpleGraph V) (p : V → ZMod 2) (F : Vec V b → Fin q) (π : Code q)
    (x : Vec V b) : Finset (Fin q) :=
  (available G F x).image fun c => π (parity p x + 1) c - label p F π x

lemma realize_move (hp : Flips G p) (F : Vec V b → Fin q) (π : Code q) (x : Vec V b)
    {c : Fin q} (hc : c ∈ moves G p F π x) :
    ∃ y, Adj G x y ∧ label p F π y - label p F π x = c := by
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hc
  obtain ⟨y, hy, rfl⟩ := mem_image.mp ha
  have h := (mem_filter.mp hy).2
  exact ⟨y, h, by rw [label, parity_adj hp h]⟩

def seedMoves (G : SimpleGraph V) (p : V → ZMod 2) (F : Vec V b → Fin q)
    (s : Vec V b × Code q) : Finset (Fin q) := moves G p F s.2 s.1

section Distribution
variable [NeZero q] (G : SimpleGraph V) (p : V → ZMod 2) (F : Vec V b → Fin q)

lemma card_moves (π : Code q) (x : Vec V b) :
    (moves G p F π x).card = (available G F x).card := by
  apply card_image_of_injective
  intro a d h
  exact (π (parity p x + 1)).injective (sub_left_inj.mp h)

/-- Translating only the opposite parity makes all increments equiprobable. -/
lemma expect_mem_moves_eq (x : Vec V b) (c d : Fin q) :
    (𝔼 π : Code q, if c ∈ moves G p F π x then (1 : ℝ) else 0) =
      𝔼 π : Code q, if d ∈ moves G p F π x then (1 : ℝ) else 0 := by
  refine Fintype.expect_equiv (translate (parity p x) (d - c)) _ _ fun π => ?_
  have h (t : Fin q) : c + t ∈ moves G p F (translate (parity p x) t π) x ↔
      c ∈ moves G p F π x := by
    simp only [moves, mem_image, label, translate_here, translate_there, add_sub_right_comm,
      add_left_inj]
  have he := h (d - c)
  rw [add_sub_cancel] at he
  simp only [he]

/-- The uniform row law required by `frozen_supply`. -/
theorem mean_mem_seedMoves (c : Fin q) :
    (𝔼 s, if c ∈ seedMoves G p F s then (1 : ℝ) else 0) = meanU G F / q := by
  rw [← univ_product_univ, expect_product, meanU, expect_div]
  refine expect_congr rfl fun x _ => ?_
  have hq := NeZero.pos q
  rw [eq_div_iff (by positivity)]
  calc
    _ = ∑ _d : Fin q, 𝔼 π : Code q, if c ∈ moves G p F π x then (1 : ℝ) else 0 := by
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
      rfl
    _ = ∑ d : Fin q, 𝔼 π : Code q, if d ∈ moves G p F π x then (1 : ℝ) else 0 :=
      sum_congr rfl fun d _ => expect_mem_moves_eq G p F x c d
    _ = _ := by
      rw [← expect_sum_comm]
      simp only [sum_boole, filter_mem_eq_inter, univ_inter, card_moves, Fintype.expect_const]

end Distribution

variable {J X : Type} [Fintype J] [DecidableEq J] {r : ℕ}

section Realization

variable (m : Movement J X q) (R : Rule J X q r) (F : Vec V b → Fin q) (π : J → Code q)
  (ξ : X) (z : J → Vec V b)

def state (p : V → ZMod 2) : X :=
  m.shift (fun j => parity p (z j)) (fun j => label p F (π j) (z j)) ξ

def table (G : SimpleGraph V) (p : V → ZMod 2) : Table J q :=
  fun j => moves G p F (π j) (z j)

def color (G : SimpleGraph V) (p : V → ZMod 2) (x : Vec V (Fintype.card J * b)) : Fin r :=
  R.color (state m F π ξ (split J b x) p) (table F π (split J b x) G p)

omit [Fintype J] [Fintype V] in
lemma state_update (hp : Flips G p) {j : J} {y : Vec V b} (hy : Adj G (z j) y) :
    state m F π ξ (Function.update z j y) p =
      m.act j (label p F (π j) y - label p F (π j) (z j)) (state m F π ξ z p) := by
  have h₁ : (fun k => parity p (Function.update z j y k)) =
      Function.update (fun k => parity p (z k)) j (parity p (z j) + 1) := by
    funext k
    by_cases hk : k = j <;> simp [hk, parity_adj hp hy]
  have h₂ : (fun k => label p F (π k) (Function.update z j y k)) =
      Function.update (fun k => label p F (π k) (z k)) j (label p F (π j) y) := by
    funext k
    by_cases hk : k = j <;> simp [hk]
  unfold state
  rw [h₁, h₂, m.spec]

/-- A destination that leaves the moving block unqueried has the frozen color. -/
lemma mem_available (hp : Flips G p) (j : J) (c : Fin q) (hc : c ∈ table F π z G p j)
    (hj : j ∉ R.query (m.act j c (state m F π ξ z p))) :
    R.color (m.act j c (state m F π ξ z p)) (table F π z G p) ∈
      available G (color m R F π ξ G p) ((split J b).symm z) := by
  obtain ⟨y, hy, he⟩ := realize_move hp F (π j) (z j) hc
  refine mem_image.mpr ⟨_, mem_filter.mpr ⟨mem_univ _, adj_update z hy⟩, ?_⟩
  unfold color
  rw [Equiv.apply_symm_apply, state_update m F π ξ z hp hy, he]
  refine R.localize _ _ _ fun k hk => ?_
  have hkj : k ≠ j := fun h => hj (h ▸ hk)
  simp [table, hkj]

/-- Each color lost from the frozen table requires a move that queries its own block. -/
theorem frozen_le (hp : Flips G p) :
    (frozen m R (state m F π ξ z p) (table F π z G p)).card ≤
      (available G (color m R F π ξ G p) ((split J b).symm z)).card +
        losses m R (state m F π ξ z p) := by
  let s := state m F π ξ z p
  let bad := univ.filter fun a : J × Fin q => a.1 ∈ R.query (m.act a.1 a.2 s)
  let out := fun a : J × Fin q => R.color (m.act a.1 a.2 s) (table F π z G p)
  have hbad : bad.card = losses m R s := by
    simp only [bad, card_filter, Fintype.sum_prod_type, losses]
  have hsub : frozen m R s (table F π z G p) ⊆
      available G (color m R F π ξ G p) ((split J b).symm z) ∪ bad.image out := by
    intro a ha
    obtain ⟨j, _, hv⟩ := mem_biUnion.mp ha
    obtain ⟨c, hc, rfl⟩ := mem_image.mp hv
    by_cases hj : j ∈ R.query (m.act j c s)
    · have ha : (j, c) ∈ bad := mem_filter.mpr ⟨mem_univ _, hj⟩
      exact mem_union_right _ (mem_image_of_mem out ha)
    · exact mem_union_left _ (mem_available m R F π ξ z hp j c hc hj)
  exact (card_le_card hsub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left (card_image_le.trans hbad.le) _))

end Realization

section Averaging
variable [Fintype X] (G : SimpleGraph V) (p : V → ZMod 2)
  (m : Movement J X q) (R : Rule J X q r) (F : Vec V b → Fin q)

/-- The initial state is shifted by a permutation for each fixed input and code.
Regrouping the input and code gives independent rows of the table. -/
theorem expect_state_table (g : X → Table J q → ℝ) :
    (𝔼 a : (J → Code q) × X, 𝔼 z : J → Vec V b,
      g (state m F a.1 a.2 z p) (table F a.1 z G p)) =
    𝔼 s : J → Vec V b × Code q, 𝔼 x : X, g x (fun j => seedMoves G p F (s j)) := by
  rw [expect_comm]
  calc
    _ = 𝔼 z : J → Vec V b, 𝔼 π : J → Code q, 𝔼 x : X, g x (table F π z G p) := by
      refine expect_congr rfl fun z _ => ?_
      rw [← univ_product_univ, expect_product]
      refine expect_congr rfl fun π _ => ?_
      exact Fintype.expect_equiv
        (m.shift (fun j => parity p (z j)) (fun j => label p F (π j) (z j))) _ _ (fun _ => rfl)
    _ = _ := by
      rw [← expect_product', univ_product_univ]
      exact Fintype.expect_equiv
        (Equiv.arrowProdEquivProdArrow J (fun _ => Vec V b) (fun _ => Code q)).symm _ _
        (fun _ => rfl)

variable [Nonempty V] [Nonempty X] {G p}

/-- After averaging, a possible table change costs only `q * queryMean R`. -/
theorem pick_seed (hp : Flips G p) :
    ∃ (π : J → Code q) (ξ : X),
      meanFrozen m R (seedMoves G p F) - q * queryMean R ≤ meanU G (color m R F π ξ G p) := by
  let g := fun (x : X) (T : Table J q) => ((frozen m R x T).card : ℝ) - losses m R x
  have havg : meanFrozen m R (seedMoves G p F) - q * queryMean R ≤
      𝔼 a : (J → Code q) × X, meanU G (color m R F a.1 a.2 G p) := by
    calc
      _ = 𝔼 a : (J → Code q) × X, 𝔼 z : J → Vec V b,
          g (state m F a.1 a.2 z p) (table F a.1 z G p) := by
        rw [expect_state_table]
        simp only [g, expect_sub_distrib, losses_mean, Fintype.expect_const, meanFrozen]
      _ ≤ _ := by
        refine expect_le_expect fun a _ => ?_
        let f := color m R F a.1 a.2 G p
        have hsplit : meanU G f =
            𝔼 z : J → Vec V b, ((available G f ((split J b).symm z)).card : ℝ) :=
          (Fintype.expect_equiv (split J b).symm _ _ (fun _ => rfl)).symm
        rw [hsplit]
        refine expect_le_expect fun z _ => ?_
        apply sub_le_iff_le_add.mpr
        exact_mod_cast frozen_le m R F a.1 a.2 z hp
  obtain ⟨⟨π, ξ⟩, _, h⟩ := exists_le_of_le_expect univ_nonempty havg
  exact ⟨π, ξ, h⟩

end Averaging
end Lift

variable {V : Type} [Fintype V] [Nonempty V] {G : SimpleGraph V} {p : V → ZMod 2} {b q : ℕ}

/-- One coloring step on a Cartesian power whose base graph has a bipartition. -/
theorem lift_step (hp : Flips G p) (hq : 0 < q) (F : Vec V b → Fin q)
    (hu : 0 < meanU G F) (hu' : meanU G F < (q : ℝ)) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∃ r : ℕ, 0 < r ∧ ∃ F' : Vec V (2^k * b) → Fin r,
      (r : ℝ) / ((2^k : ℕ) * (q : ℝ)) - 1 / (1 + (1 - meanU G F / q)) ≤ ε ∧
      (meanU G F / q) * ((2^k : ℕ) * (q : ℝ)) - meanU G F' ≤ ε * ((2^k : ℕ) * (q : ℝ)) := by
  let _ : NeZero q := ⟨hq.ne'⟩
  have hτ : 0 < meanU G F / q := div_pos hu (by positivity)
  have hτ' : meanU G F / q < 1 := (div_lt_one (by positivity)).mpr hu'
  filter_upwards [frozen_supply q hq _ (Lift.seedMoves G p F) _ hτ hτ'
    (Lift.mean_mem_seedMoves G p F) ε hε] with k hk
  obtain ⟨J, X, iJ, dJ, iX, nX, hJ, m, r, hr, R, hlabel, hcost⟩ := hk
  obtain ⟨π, ξ, hseed⟩ := Lift.pick_seed m R F hp
  have hquery : 0 ≤ (q : ℝ) * queryMean R :=
    mul_nonneg (Nat.cast_nonneg _) (expect_nonneg fun _ _ => Nat.cast_nonneg _)
  rw [← hJ]
  exact ⟨r, hr, Lift.color m R F π ξ G p, hlabel, by linarith only [hseed, hquery, hcost]⟩

end ADCP.Power
