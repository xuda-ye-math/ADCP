import General.Geometry.Pairs
import General.Probability.Variance
import General.Probability.RealizeBase

/-! # Free tests at a primary point and at a primary line -/

noncomputable section
namespace ADCP.General.Frame
open Finset
open scoped Classical BigOperators

variable {F K 𝕂 : Type} {L : ℕ} [Field F] [AddCommGroup K] [Module F K]
    [Field 𝕂] [Algebra F 𝕂] [Fintype K] [DecidableEq K]
variable (g : Frame F K 𝕂)

def duo (Y : State K 𝕂 L) (w : 𝕂) (p : Dir F K × Dir F K) : Place K 𝕂 :=
  (Y.1, g.joint p.1 p.2 Y.2.1 w)

def solo (Y : State K 𝕂 L) (a : Dir F K) : Place K 𝕂 :=
  (Y.1, g.center a Y.2.1)

variable [Fintype F] [DecidableEq F]

theorem duo_sorted (Y : State K 𝕂 L) (w : 𝕂) (a b : Dir F K) :
    g.duo Y w (sorted a b) = (Y.1, g.joint a b Y.2.1 w) := by
  unfold sorted
  split
  · rfl
  · simp only [duo, g.joint_comm b a]

theorem duo_inj {Y : State K 𝕂 L} {w : 𝕂} (h : g.regular Y.2.1 w) :
    Set.InjOn (g.duo Y w) (pairs F K) := by
  rintro ⟨a,b⟩ hp ⟨c,d⟩ hq he
  obtain ⟨hne,hl⟩ := mem_pairs.mp hp
  obtain ⟨hne',hl'⟩ := mem_pairs.mp hq
  rcases (g.joint_eq_iff hne hne' (h.2 a) (h.2 b)).mp (congrArg Prod.snd he)
    with ⟨ha,hb⟩ | ⟨ha,hb⟩
  · exact Prod.ext ha hb
  · exact False.elim (lt_asymm hl (ha.symm ▸ hb.symm ▸ hl'))

omit [Fintype F] [DecidableEq F] in
theorem solo_inj {Y : State K 𝕂 L} (h : sum₁ Y.2.1 ≠ 0) :
    Function.Injective (g.solo Y) := by
  intro a b he
  exact g.center_injective h (congrArg Prod.snd he)

variable [DecidableEq 𝕂]

def firstPointTests (Y : State K 𝕂 L) (z : Shade K 𝕂) :
    Tests (Place K 𝕂) (K × 𝕂) Unit :=
  ⟨(pairs F K).image (g.duo Y z.2), ∅, ∅⟩

def firstLineTests (a : Dir F K) (Y : State K 𝕂 L) (w : 𝕂) (x : 𝕂) :
    Tests (Place K 𝕂) (K × 𝕂) Unit :=
  let Z := g.slide a Y x
  ⟨(away a).image (g.duo Z w) ∪ (univ.erase a).image (g.solo Z), {(Z.1,Z.2.1)}, ∅⟩

theorem firstPointTests_card {Y : State K 𝕂 L} {z : Shade K 𝕂} (h : g.regular Y.2.1 z.2) :
    (g.firstPointTests Y z).marks.card = (pairs F K).card :=
  card_image_of_injOn (g.duo_inj h)

theorem firstLineTests_card {a : Dir F K} {Y : State K 𝕂 L} {w x : 𝕂}
    (h : g.regular (Y.2.1 + g.axis a x) w) :
    (g.firstLineTests a Y w x).marks.card =
      (pairs F K).card + (Fintype.card Fˣ - 1) := by
  let Z := g.slide a Y x
  have hz : g.regular Z.2.1 w := h
  have hd : Disjoint ((away a).image (g.duo Z w)) ((univ.erase a).image (g.solo Z)) := by
    refine disjoint_left.mpr fun i hi hi' => ?_
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hi
    obtain ⟨b,_,hb⟩ := mem_image.mp hi'
    have hne := (mem_pairs.mp (mem_away.mp hp).1).1
    exact g.joint_ne_center (ne_of_apply_ne Prod.fst hne) (hz.2 b) (congrArg Prod.snd hb.symm)
  have ha : Set.InjOn (g.duo Z w) (away a) :=
    (g.duo_inj hz).mono (fun _ h => (mem_away.mp h).1)
  exact (card_union_of_disjoint hd).trans (by rw [card_image_of_injOn ha,
    card_image_of_injective _ (g.solo_inj hz.1), away_card])

def width (F K : Type) [Field F] [Fintype F] [DecidableEq F] [Fintype K] [DecidableEq K] :=
  (pairs F K).card + Fintype.card (Dir F K) + 1

theorem firstPointTests_sparse (Y : State K 𝕂 L) (T : Finset (Shade K 𝕂))
    (hT : ∀ z ∈ T, z.1 = 0) :
    Tests.sparse T (g.firstPointTests Y) (width F K) := by
  refine ⟨?_, Spread.empty _ _, ?_⟩
  · apply Spread.cover (pairs F K) (fun p z => g.duo Y z.2 p) (by unfold width; omega)
    · intro z _ i hi
      obtain ⟨p,hp,he⟩ := mem_image.mp hi
      exact ⟨p,hp,he.symm⟩
    · intro p hp z hz u hu he
      have hinj := g.joint_target_injective
        (ne_of_apply_ne Prod.fst (mem_pairs.mp hp).1) Y.2.1
      exact Prod.ext ((hT z hz).trans (hT u hu).symm) (hinj (congrArg Prod.snd he))
  · simpa only [firstPointTests, image_empty] using
      (Spread.empty (X := K × 𝕂) T (width F K))

theorem firstLineTests_sparse (a : Dir F K) (Y : State K 𝕂 L) (w : 𝕂) (T : Finset 𝕂) :
    Tests.sparse T (g.firstLineTests a Y w) (width F K) := by
  have h₀ : Spread T (fun x => (away a).image (g.duo (g.slide a Y x) w))
      (pairs F K).card := by
    apply Spread.cover (away a) (fun p x => g.duo (g.slide a Y x) w p)
      (card_le_card (filter_subset _ _))
    · intro x _ i hi
      obtain ⟨p,hp,he⟩ := mem_image.mp hi
      exact ⟨p,hp,he.symm⟩
    · intro p hp x _ y _ he
      obtain ⟨hp,h₁,h₂⟩ := mem_away.mp hp
      exact g.joint_add_axis_injective (mem_pairs.mp hp).1 h₁ h₂ Y.2.1 w (congrArg Prod.snd he)
  have h₁ : Spread T (fun x => (univ.erase a).image (g.solo (g.slide a Y x)))
      (Fintype.card (Dir F K)) := by
    apply Spread.cover (univ.erase a) (fun b x => g.solo (g.slide a Y x) b)
      (card_le_univ _)
    · intro x _ i hi
      obtain ⟨b,hb,he⟩ := mem_image.mp hi
      exact ⟨b,hb,he.symm⟩
    · intro b hb x _ y _ he
      exact g.center_add_axis_injective (mem_erase.mp hb).1 Y.2.1 (congrArg Prod.snd he)
  refine ⟨h₀.union h₁ (Nat.le_succ _), ?_, ?_⟩
  · apply Spread.one (fun x => (Y.1,Y.2.1 + g.axis a x)) (by unfold width; omega)
    · intro x _ i hi
      exact mem_singleton.mp hi
    · intro x _ y _ he
      exact g.axis_injective a (add_left_cancel (congrArg Prod.snd he))
  · simpa only [firstLineTests, image_empty] using
      (Spread.empty (X := K × 𝕂) T (width F K))

end ADCP.General.Frame
