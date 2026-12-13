import ACPD.Binary.Cone.Lines

/-! # Counting additional outcomes -/

namespace Cone
variable {K W : Type*}

/-- One matched line together with its chosen endpoint. -/
structure Hit (K W : Type*) where
  y : Point K W
  i : K
  w : W

section Counting
open scoped Classical
open Finset
variable [DecidableEq K] [Field K] [AddCommGroup W] [Fintype K] [Fintype W]

def Hit.key (t : Hit K W) := line t.y t.i t.w
def Hit.pair (t : Hit K W) (a : K × W) :=
  (back t.y ⟨t.i, a.1, a.2⟩, backup t.y t.w)

def available (B : Act K W → Bool) (i : K) : Finset (K × W) :=
  univ.filter fun a => B ⟨i,a.1,a.2⟩ = false

def usable (B : Act K W → Bool) (t : Hit K W) : Finset (K × W) :=
  (available B t.i).filter fun a => a.1 ≠ l t.y / slope t.y

noncomputable def gains (B : Act K W → Bool) (t : Hit K W) :=
  (usable B t).image t.pair

omit [AddCommGroup W] in
/-- Excluding the one exceptional u costs at most L actions, for an arbitrary table. -/
theorem single_loss (B : Act K W → Bool) (t : Hit K W) :
    (available B t.i).card ≤ (usable B t).card + Fintype.card W := by
  let s := available B t.i
  let f := fun a : K × W => a.1 ≠ l t.y / slope t.y
  let bad := s.filter fun a => ¬f a
  have eqn : (usable B t).card + bad.card = (available B t.i).card :=
    card_filter_add_card_filter_not f
  have hle : bad.card ≤ (univ : Finset W).card := by
    apply card_le_card_of_injOn Prod.snd (by intro _ _; exact mem_univ _)
    intro a ha b hb he
    have ea : a.1 = l t.y / slope t.y := not_not.mp (mem_filter.mp ha).2
    have eb : b.1 = l t.y / slope t.y := not_not.mp (mem_filter.mp hb).2
    exact Prod.ext (ea.trans eb.symm) he
  rw [← eqn]
  exact Nat.add_le_add_left (by simpa using hle) _

omit [Fintype W] in
theorem Hit.pair_injective (t : Hit K W) : Function.Injective t.pair := by
  intro a b he
  have eqn := congrArg Prod.fst he
  have hu := congrArg p eqn
  have hv := congrArg (fun x : Point K W => x.d t.i) eqn
  exact Prod.ext (by simpa [Hit.pair, back] using hu)
    (by simpa [Hit.pair, back, move] using hv)

variable [CharP K 2]

theorem recover_gain (B : Act K W → Bool) {t : Hit K W} (hi : Valid t.y t.i)
    {z : Point K W × Color K W} (hz : z ∈ gains B t) : recover z.1 z.2 = t.key := by
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
  exact recover_spec a.2 t.w hi (mem_filter.mp ha).2

/-- Distinct matched lines cannot count a source–colour pair twice.
    Matching means each coloured line is used by at most one hit. -/
theorem gain_count (B : Act K W → Bool) (M : Finset (Hit K W))
    (hm : Set.InjOn Hit.key (↑M : Set (Hit K W)))
    (valid : ∀ t ∈ M, Valid t.y t.i) :
    (M.biUnion (gains B)).card = ∑ t ∈ M, (usable B t).card := by
  have hd : (↑M : Set (Hit K W)).PairwiseDisjoint (gains B) := by
    intro t ht s hs hne
    apply disjoint_left.mpr
    intro z hzt hzs
    exact hne (hm ht hs ((recover_gain B (valid t ht) hzt).symm.trans
      (recover_gain B (valid s hs) hzs)))
  rw [card_biUnion hd]
  exact sum_congr rfl fun t _ => card_image_iff.mpr t.pair_injective.injOn

/-- Every counted pair is reachable and is disjoint from all primary pairs. -/
theorem gain_sound (B : Act K W → Bool) (Φ : Point K W → Color K W)
    (M : Finset (Hit K W))
    (valid : ∀ t ∈ M, Valid t.y t.i)
    (blocked : ∀ t ∈ M, B (query t.y t.i t.w) = true)
    (chosen : ∀ t ∈ M, Φ t.y = backup t.y t.w) :
    ∀ z ∈ M.biUnion (gains B), Reach B Φ z.1 z.2 ∧ ¬PrimaryReach B z.1 z.2 := by
  intro z hz
  obtain ⟨t,ht,hzt⟩ := mem_biUnion.mp hz
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hzt
  obtain ⟨ha,hu⟩ := mem_filter.mp ha
  exact fresh_pair B Φ (valid t ht) hu (blocked t ht) (mem_filter.mp ha).2 (chosen t ht)

theorem gain_lower_bound (B : Act K W → Bool) (M : Finset (Hit K W))
    (hm : Set.InjOn Hit.key (↑M : Set (Hit K W)))
    (valid : ∀ t ∈ M, Valid t.y t.i) :
    (∑ t ∈ M, (available B t.i).card) ≤
      (M.biUnion (gains B)).card + M.card * Fintype.card W := by
  rw [gain_count B M hm valid]
  apply (sum_le_sum (s := M) (fun t _ => single_loss B t)).trans
  simp [sum_add_distrib]

end Counting

end Cone
