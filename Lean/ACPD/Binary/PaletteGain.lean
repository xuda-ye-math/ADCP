import ACPD.Binary.PaletteRule

/-!
# Deterministic gain of the palette rule

Each matched edge yields one hit for every valid direction. The matching
ensures that a colored line occurs at most once. Cone recovery separates
the gains from each other and from the allowed primary pairs. Decoding
the frozen labels then counts all these pairs in the actual finite rule.
-/

noncomputable section
open Cone Finset
open scoped Classical BigOperators
namespace ACPD.Palette
open ACPD.Geometry

variable {K W : Type} {t : ℕ}

section Hits
variable [Field K] [Fintype K]

def edgeHits (e : E K W) : Finset (Hit K W) :=
  (univ.filter (Valid e.1)).image fun i => ⟨e.1, i, e.2⟩

def hits (M : Finset (E K W)) : Finset (Hit K W) := M.biUnion edgeHits

theorem mem_edgeHits {e : E K W} {a : Hit K W} :
    a ∈ edgeHits e ↔ (a.y, a.w) = e ∧ Valid a.y a.i := by
  constructor
  · intro h
    obtain ⟨i, hi, rfl⟩ := mem_image.mp h
    exact ⟨rfl, (mem_filter.mp hi).2⟩
  · rintro ⟨rfl, hi⟩
    exact mem_image.mpr ⟨a.i, mem_filter.mpr ⟨mem_univ _, hi⟩, rfl⟩

theorem mem_hits {M : Finset (E K W)} {a : Hit K W} :
    a ∈ hits M ↔ (a.y, a.w) ∈ M ∧ Valid a.y a.i := by
  rw [hits, mem_biUnion]
  constructor
  · rintro ⟨e, he, ha⟩
    obtain ⟨rfl, hi⟩ := mem_edgeHits.mp ha
    exact ⟨he, hi⟩
  · rintro ⟨he, hi⟩
    exact ⟨_, he, mem_edgeHits.mpr ⟨rfl, hi⟩⟩

variable [DecidableEq K]

theorem card_hits {M : Finset (E K W)} (hM : ∀ e ∈ M, Regular e.1) :
    (hits M).card = (Fintype.card K - 2) * M.card := by
  have hd : (↑M : Set (E K W)).PairwiseDisjoint edgeHits := by
    intro e _ f _ hne
    exact disjoint_left.mpr fun a ha hb =>
      hne ((mem_edgeHits.mp ha).1.symm.trans (mem_edgeHits.mp hb).1)
  rw [hits, card_biUnion hd, mul_comm]
  refine sum_const_nat fun e he => ?_
  have hinj : Function.Injective (fun i : K => (⟨e.1, i, e.2⟩ : Hit K W)) :=
    fun _ _ h => congrArg Hit.i h
  rw [edgeHits, card_image_of_injective _ hinj, card_valid_directions (hM e he)]

variable [AddCommGroup W]

/-- A common hit key is a common line vertex of the two edges. -/
theorem hits_injOn {M : Finset (E K W)}
    (hd : (↑M : Set (E K W)).PairwiseDisjoint verts) :
    Set.InjOn Hit.key (↑(hits M) : Set (Hit K W)) := by
  intro a ha b hb hkey
  obtain ⟨hma, hva⟩ := mem_hits.mp ha
  obtain ⟨hmb, hvb⟩ := mem_hits.mp hb
  have he : (a.y, a.w) = (b.y, b.w) := by
    by_contra hne
    have h₁ : Sum.inr a.key ∈ verts (a.y, a.w) := line_mem_verts hva a.w
    have h₂ : Sum.inr b.key ∈ verts (b.y, b.w) := line_mem_verts hvb b.w
    rw [hkey] at h₁
    exact disjoint_left.mp (hd hma hmb hne) h₁ h₂
  have hi : a.i = b.i := congrArg Line.i hkey
  exact congrArg₂ (fun (e : E K W) (i : K) => (⟨e.1, i, e.2⟩ : Hit K W)) he hi

end Hits

section Pairs
variable [Field K] [Fintype K] [DecidableEq K] [AddCommGroup W] [Fintype W]
variable (S : Finset W) (B : Act K W → Bool) (w : Fin t → E K W)

def addedPairs : Finset (Point K W × Color K W) :=
  (hits (matching S B w)).biUnion (gains B)

variable [CharP K 2]

theorem firstSet_sound (hS : S.Nonempty) {z : Point K W × Color K W}
    (hz : z ∈ firstSet S B) :
    Reach B (phi S hS w B) z.1 z.2 ∧ PrimaryReach B z.1 z.2 := by
  obtain ⟨_, hg, hw, hb⟩ := mem_filter.mp hz
  have hp := (primary_iff z.1 z.2 hg (preferred z.1 z.2)).mpr rfl
  have hc := phi_primary S hS w B hp.1 (by rw [hp.2]; exact hw)
  exact ⟨⟨_, hb, hc.trans hp.2⟩, ⟨_, hb, hp⟩⟩

theorem addedPairs_sound (hS : S.Nonempty) {z : Point K W × Color K W}
    (hz : z ∈ addedPairs S B w) :
    Reach B (phi S hS w B) z.1 z.2 ∧ ¬ PrimaryReach B z.1 z.2 :=
  gain_sound B (phi S hS w B) (hits (matching S B w))
    (fun _ ha => (mem_hits.mp ha).2)
    (fun a ha => ((picked_spec (mem_hits.mp ha).1).2.2 a.i (mem_hits.mp ha).2).2)
    (fun _ ha => phi_picked hS (mem_hits.mp ha).1 (mem_hits.mp ha).2) z hz

theorem first_added_disjoint (hS : S.Nonempty) :
    Disjoint (firstSet S B) (addedPairs S B w) := by
  apply disjoint_left.mpr
  intro z hf ha
  exact (addedPairs_sound S B w hS ha).2 (firstSet_sound S B w hS hf).2

theorem addedPairs_lower_bound (u : ℝ) (hu : ∀ i, u ≤ ((Cone.available B i).card : ℝ)) :
    ((Fintype.card K - 2 : ℕ) : ℝ) * (matching S B w).card * (u - Fintype.card W) ≤
      ((addedPairs S B w).card : ℝ) := by
  let M := matching S B w
  have hm : ∀ e ∈ M, Regular e.1 := fun _ he => (picked_spec he).1
  have hd : (↑M : Set (E K W)).PairwiseDisjoint verts :=
    (system K W).picked_pairwiseDisjoint (initial S B) w
  have hcount := gain_lower_bound B (hits M) (hits_injOn hd)
    (fun _ ha => (mem_hits.mp ha).2)
  have hcast : (∑ a ∈ hits M, ((Cone.available B a.i).card : ℝ)) ≤
      ((addedPairs S B w).card : ℝ) + (hits M).card * (Fintype.card W : ℝ) := by
    exact_mod_cast hcount
  have hsum : ((hits M).card : ℝ) * u ≤ ∑ a ∈ hits M, ((Cone.available B a.i).card : ℝ) := by
    simpa only [sum_const, nsmul_eq_mul] using
      (sum_le_sum (s := hits M) (fun a _ => hu a.i))
  have h : ((hits M).card : ℝ) * (u - Fintype.card W) ≤ ((addedPairs S B w).card : ℝ) := by
    linarith only [hcast, hsum]
  rw [card_hits hm, Nat.cast_mul] at h
  exact h

end Pairs

/-- If every claimed pair is represented by some label at its source, its
count is bounded by the total number of distinct labels across all sources. -/
private theorem card_le_sum_of_decoded {X Y Z : Type} [Fintype X] [Fintype Y]
    (D : Finset (X × Z)) (F : X → Finset Y) (d : Y → Z)
    (h : ∀ p ∈ D, ∃ a ∈ F p.1, d a = p.2) :
    D.card ≤ ∑ x, (F x).card := by
  let A := univ.filter fun p : X × Y => p.2 ∈ F p.1
  have hsub : D ⊆ A.image (fun p => (p.1, d p.2)) := by
    intro p hp
    obtain ⟨a, ha, he⟩ := h p hp
    exact mem_image.mpr ⟨(p.1, a), mem_filter.mpr ⟨mem_univ _, ha⟩, Prod.ext rfl he⟩
  apply (card_le_card hsub).trans
  apply card_image_le.trans
  unfold A
  rw [card_filter, Fintype.sum_prod_type]
  simp only [← card_filter, filter_mem_eq_inter, univ_inter, le_refl]

section Frozen
variable {H : Type} {q : ℕ} [Field K] [Fintype K] [DecidableEq K] [CharP K 2]
  [AddCommGroup H] [Fintype H] [DecidableEq H] [NeZero q]
variable (hH : ∀ h : H, h + h = 0) (S : Finset (H × Fin q)) (hS : S.Nonempty)
  (w : Fin t → E K (H × Fin q)) (T : Table (K × K × H) q)

/-- Read an allowed cone action as a block and one of its permitted cyclic increments. -/
theorem reach_in_frozen {x : Point K (H × Fin q)} {c : Color K (H × Fin q)}
    (h : Reach (blocked T) (phi S hS w (blocked T)) x c) :
    ∃ a ∈ frozen (ConeModel.movement K H hH q) (rule S hS w) x T, decode K S a = c := by
  obtain ⟨e, he, hc⟩ := h
  have hmem : e.v.2 ∈ T (e.row, e.u, e.v.1) := by simpa [blocked] using he
  refine ⟨(rule S hS w).color (move x e) T, ?_, (decode_rule_color _ _ _ _ _).trans hc⟩
  exact mem_biUnion.mpr ⟨_, mem_univ _, mem_image.mpr ⟨e.v.2, hmem, rfl⟩⟩

/-- A deterministic lower bound for any fixed table and offer history.
The common row bound `u` is arbitrary, including values below the group order. -/
theorem frozen_lower_bound (u : ℝ)
    (hu : ∀ i, u ≤ ((Cone.available (blocked T) i).card : ℝ)) :
    ((firstSet S (blocked T)).card : ℝ) +
        ((Fintype.card K - 2 : ℕ) : ℝ) * (matching S (blocked T) w).card *
          (u - Fintype.card (H × Fin q)) ≤
      ∑ x, ((frozen (ConeModel.movement K H hH q) (rule S hS w) x T).card : ℝ) := by
  let B := blocked T
  let D := firstSet S B ∪ addedPairs S B w
  let F := fun x => frozen (ConeModel.movement K H hH q) (rule S hS w) x T
  have hd : D.card ≤ ∑ x, (F x).card := by
    apply card_le_sum_of_decoded D F (decode K S)
    intro p hp
    apply reach_in_frozen hH S hS w T
    rcases mem_union.mp hp with hp | hp
    · exact (firstSet_sound S B w hS hp).1
    · exact (addedPairs_sound S B w hS hp).1
  have hc : (D.card : ℝ) ≤ ∑ x, ((F x).card : ℝ) := by exact_mod_cast hd
  unfold D at hc
  rw [card_union_of_disjoint (first_added_disjoint S B w hS), Nat.cast_add] at hc
  exact (add_le_add le_rfl (addedPairs_lower_bound S B w u hu)).trans hc

end Frozen

end ACPD.Palette
