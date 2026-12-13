import Power.Foundation.Count
import General.Actions.Cost
import General.Actions.Interface

/-!
# Two labels on a Cartesian power

We count the pairs consisting of a nonzero phase increment and a destination
label. Each such pair gives an ordinary neighbor color. Initially an injective
phase alphabet and an injective word label let us count every neighbor.
-/

noncomputable section
namespace ACPD.General
open Finset
open Power (Vec)
open scoped Classical BigOperators

structure Labels (V F : Type) (b L : ℕ) where
  phase : Vec V b → F
  label : Vec V b → Fin L

namespace Labels

variable {V F : Type} {b L : ℕ} [Field F] [Fintype F] [DecidableEq F]

variable (D : Labels V F b L) (G : SimpleGraph V)

def seen (x : Vec V b) : Finset (Token F L) :=
  univ.filter fun a => ∃ y, Power.Adj G x y ∧
    D.phase y = D.phase x + (a.1 : F) ∧ D.label y = a.2

lemma mem_seen {x : Vec V b} {a : Token F L} :
    a ∈ D.seen G x ↔ ∃ y, Power.Adj G x y ∧
      D.phase y = D.phase x + (a.1 : F) ∧ D.label y = a.2 := by
  simp only [seen, mem_filter, mem_univ, true_and]

def pad : Labels V F b (L+1) := ⟨D.phase, fun x => (D.label x).castSucc⟩

lemma seen_pad (x : Vec V b) :
    D.pad.seen G x = (D.seen G x).image (fun a => (a.1, a.2.castSucc)) := by
  ext a
  rw [mem_seen, mem_image]
  constructor
  · rintro ⟨y, hy, hd, hl⟩
    exact ⟨(a.1, D.label y), (D.mem_seen G).mpr ⟨y, hy, hd, rfl⟩, Prod.ext rfl hl⟩
  · rintro ⟨u, hu, rfl⟩
    obtain ⟨y, hy, hd, hl⟩ := (D.mem_seen G).mp hu
    exact ⟨y, hy, hd, congrArg Fin.castSucc hl⟩

def joint : Vec V b → Fin (Fintype.card (F × Fin L)) :=
  fun x => Fintype.equivFin _ (D.phase x, D.label x)

variable [Fintype V]

def weight : ℝ := 𝔼 x, ((D.seen G x).card : ℝ)

lemma weight_pad : D.pad.weight G = D.weight G := by
  refine expect_congr rfl fun x _ => ?_
  rw [seen_pad, card_image_of_injective]
  exact fun u v h => Prod.ext ((Prod.mk.inj h).1)
    ((Fin.castSucc_injective _) ((Prod.mk.inj h).2))

/-- Only equal-phase edges are ignored when passing to the pair of ordinary colors. -/
lemma weight_le_joint : D.weight G ≤ Power.meanU G D.joint := by
  refine expect_le_expect fun x _ => Nat.cast_le.mpr ?_
  let f := fun a : Token F L => Fintype.equivFin (F × Fin L) (D.phase x + (a.1 : F), a.2)
  have hf : Function.Injective f := by
    intro a c h
    have he := (Fintype.equivFin (F × Fin L)).injective h
    exact Prod.ext (Units.ext (add_left_cancel ((Prod.mk.inj he).1))) ((Prod.mk.inj he).2)
  rw [← card_image_of_injective _ hf]
  refine card_le_card fun a ha => ?_
  obtain ⟨c, hc, rfl⟩ := mem_image.mp ha
  obtain ⟨y, hy, hp, hl⟩ := (D.mem_seen G).mp hc
  exact mem_image.mpr ⟨y, mem_filter.mpr ⟨mem_univ _, hy⟩, by simp [joint, f, hp, hl]⟩

variable [Nonempty V]

lemma weight_le_degree : D.weight G ≤ (b : ℝ) * averageDegree G :=
  (D.weight_le_joint G).trans (Power.meanU_le_degree G D.joint)

lemma weight_le_capacity : D.weight G ≤ capacity F L := by
  refine le_trans ?_ (Fintype.expect_const (ι := Vec V b) (capacity F L)).le
  refine expect_le_expect fun x _ => ?_
  have h := card_le_univ (D.seen G x)
  simpa only [capacity, Token, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
    using (Nat.cast_le (α := ℝ)).mpr h

lemma weight_pad_lt : D.pad.weight G < capacity F (L+1) := by
  rw [weight_pad]
  refine (D.weight_le_capacity G).trans_lt ?_
  unfold capacity
  gcongr
  exact Nat.lt_succ_self L

/-- An exact starting rate on any fixed power, including powers with isolated vertices. -/
theorem initial (p : V ↪ F) (b : ℕ) :
    ∃ L : ℕ, 0 < L ∧ ∃ D : Labels V F b L,
      D.weight G = (b : ℝ) * averageDegree G ∧ D.weight G < capacity F L := by
  let e := Fintype.equivFin (Vec V b)
  let D : Labels V F b (Fintype.card (Vec V b)) :=
    ⟨fun x => ∑ i, p (x i), e⟩
  have hphase {x y : Vec V b} (h : Power.Adj G x y) : D.phase y ≠ D.phase x := by
    obtain ⟨i, hi, heq⟩ := h
    change (∑ j, p (y j)) ≠ ∑ j, p (x j)
    have hs : (∑ j ∈ univ.erase i, p (y j)) = ∑ j ∈ univ.erase i, p (x j) :=
      sum_congr rfl fun j hj => congrArg p (heq j (mem_erase.mp hj).1).symm
    rw [← univ.sum_erase_add _ (mem_univ i),
      ← univ.sum_erase_add (fun j => p (x j)) (mem_univ i), hs]
    exact fun hh => hi.ne (p.injective (add_left_cancel hh)).symm
  refine ⟨_, Nat.succ_pos _, D.pad, ?_, D.weight_pad_lt G⟩
  rw [weight_pad]
  refine le_antisymm (D.weight_le_degree G) ?_
  rw [← Power.mean_neighbors]
  refine expect_le_expect fun x _ => Nat.cast_le.mpr ?_
  rw [← card_image_of_injective _ e.injective]
  refine le_trans ?_ (card_image_le (s := D.seen G x) (f := Prod.snd))
  refine card_le_card fun a ha => ?_
  obtain ⟨y, hy, rfl⟩ := mem_image.mp ha
  have hxy := (mem_filter.mp hy).2
  let d := Units.mk0 (D.phase y - D.phase x) (sub_ne_zero.mpr (hphase hxy))
  exact mem_image.mpr ⟨(d, D.label y), (D.mem_seen G).mpr
    ⟨y, hxy, by simp [d], rfl⟩, rfl⟩

end Labels
end ACPD.General
