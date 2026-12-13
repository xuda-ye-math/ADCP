import ACPD.Packing.History
import ACPD.Binary.First

/-!
# The palette rule from a sequential matching

The palette contains every pair of field coordinates over a fixed nonempty
set of group labels. An unmatched point with no primary color receives one
fixed fallback. Testing a point requires no table entry, and testing a line
requires just one block. The backward search therefore gives a query set
independent of the actual table.
-/

noncomputable section
open Cone Finset
open scoped Classical BigOperators
namespace ACPD.Palette
open ACPD.Geometry

variable {K W : Type} {t : ℕ}

section Labels
variable [Fintype K]

/-- Number the palette by the two field entries and the restricted group entry. -/
def numbering (K : Type) [Fintype K] (S : Finset W) :
    K × K × ↥S ≃ Fin (Fintype.card K ^ 2 * S.card) :=
  Fintype.equivOfCardEq (by simp [sq, mul_assoc])

def encode (S : Finset W) (c : Color K W) (hc : c.w ∈ S) :
    Fin (Fintype.card K ^ 2 * S.card) :=
  numbering K S (c.c, c.δ, ⟨c.w, hc⟩)

def decode (K : Type) [Fintype K] (S : Finset W)
    (a : Fin (Fintype.card K ^ 2 * S.card)) : Color K W :=
  let z := (numbering K S).symm a
  ⟨z.1, z.2.1, z.2.2.val⟩

@[simp] theorem decode_encode (S : Finset W) (c : Color K W) (hc : c.w ∈ S) :
    decode K S (encode S c hc) = c := by
  simp [decode, encode]

theorem encode_congr (S : Finset W) {c d : Color K W} {hc : c.w ∈ S} {hd : d.w ∈ S}
    (h : c = d) : encode S c hc = encode S d hd := by
  subst d
  rfl

end Labels

section Raw
variable [Field K] [Fintype K] [AddCommGroup W]

def fallback (K : Type) [Field K] (S : Finset W) (hS : S.Nonempty) : Color K W :=
  ⟨0, 0, Classical.choose hS⟩

def assign (S : Finset W) (hS : S.Nonempty) (y : Point K W) (a : Option (E K W)) :
    Color K W :=
  if Regular y ∧ (base y).w ∈ S then base y
  else match a with
    | none => fallback K S hS
    | some e => if e.2 ∈ S then backup y e.2 else fallback K S hS

theorem assign_mem (S : Finset W) (hS : S.Nonempty) (y : Point K W) (a : Option (E K W)) :
    (assign S hS y a).w ∈ S := by
  have hf : (fallback K S hS).w ∈ S := Classical.choose_spec hS
  unfold assign
  split
  next h => exact h.2
  next =>
    cases a with
    | none => exact hf
    | some e =>
      dsimp only
      split
      next h => exact h
      next => exact hf

variable [DecidableEq K] [Fintype W]

def phi (S : Finset W) (hS : S.Nonempty) (w : Fin t → E K W) (B : Act K W → Bool)
    (y : Point K W) : Color K W :=
  assign S hS y ((system K W).choice (initial S B) w (.inl y))

theorem phi_mem (S : Finset W) (hS : S.Nonempty) (w : Fin t → E K W) (B : Act K W → Bool)
    (y : Point K W) : (phi S hS w B y).w ∈ S :=
  assign_mem S hS y _

theorem phi_primary (S : Finset W) (hS : S.Nonempty) (w : Fin t → E K W)
    (B : Act K W → Bool) {y : Point K W} (hy : Regular y) (hc : (base y).w ∈ S) :
    phi S hS w B y = base y := by
  simp [phi, assign, hy, hc]

/-- Every selected edge uses a reserve point and all its valid lines passed
the demand test. With no valid direction there are no hits to count. -/
theorem picked_spec {S : Finset W} {w : Fin t → E K W} {B : Act K W → Bool}
    {e : E K W} (he : e ∈ (system K W).picked (initial S B) w) :
    Regular e.1 ∧ (base e.1).w ∉ S ∧
    ∀ i, Valid e.1 i → e.2 ∈ S ∧ B (Cone.query e.1 i e.2) = true := by
  have ha := (system K W).picked_subset_active (initial S B) w he
  obtain ⟨he', hs⟩ := ((system K W).mem_active).mp ha
  change verts e ⊆ initial S B at hs
  refine ⟨mem_potential.mp he', (mem_initial.mp (hs (inl_mem_verts.mpr rfl))).2, ?_⟩
  intro i hi
  have hl := (mem_initial.mp (hs (line_mem_verts hi e.2))).2
  change e.2 ∈ S ∧ B (probe (line e.1 i e.2)) = true at hl
  rwa [probe_line] at hl

theorem phi_picked {S : Finset W} (hS : S.Nonempty) {w : Fin t → E K W}
    {B : Act K W → Bool} {e : E K W} (he : e ∈ (system K W).picked (initial S B) w)
    {i : K} (hi : Valid e.1 i) : phi S hS w B e.1 = backup e.1 e.2 := by
  have hc : (system K W).choice (initial S B) w (.inl e.1) = some e :=
    ((system K W).choice_eq_some_iff _ _ _ _).mpr ⟨he, inl_mem_verts.mpr rfl⟩
  obtain ⟨_, hp, hl⟩ := picked_spec he
  simp [phi, assign, hp, hc, (hl i hi).1]

/-- Specialize the finite system while the group is still an abstract type.
The resulting sets use the same equality decisions as the system itself. -/
abbrev matching (S : Finset W) (B : Act K W → Bool) (w : Fin t → E K W) :=
  (system K W).picked (initial S B) w

abbrev survivors (S : Finset W) (B : Act K W → Bool) (w : Fin t → E K W) :=
  (system K W).play (initial S B) w

abbrev search (w : Fin t → E K W) (y : Point K W) :=
  (system K W).deps w (.inl y)

theorem card_survivors_add_card_matching (S : Finset W) (B : Act K W → Bool)
    (w : Fin t → E K W) :
    (survivors S B w).card + (Fintype.card K - 1) * (matching S B w).card =
      (initial S B).card :=
  (system K W).card_play_add_card_picked (initial S B) w

theorem expect_search_le (t : ℕ) (y : Point K W) :
    (𝔼 w : Fin t → E K W, ((search w y).card : ℝ)) ≤
      (1 + ((Fintype.card K - 1 : ℕ) : ℝ) * Fintype.card W / Fintype.card (E K W)) ^ t := by
  let _ : Nonempty (E K W) := ⟨(⟨fun _ => false, 0, 0⟩, 0)⟩
  exact (system K W).expect_card_deps_le t (.inl y)

theorem phi_congr_of_search {S : Finset W} {hS : S.Nonempty} {w : Fin t → E K W}
    {B B' : Act K W → Bool} {y : Point K W}
    (h : ∀ v ∈ search w y, v ∈ initial S B ↔ v ∈ initial S B') :
    phi S hS w B y = phi S hS w B' y :=
  congrArg (assign S hS y) ((system K W).choice_congr _ _ _ _ h)

end Raw

section Rule
variable {H : Type} {q : ℕ} [Field K] [Fintype K] [DecidableEq K]
  [AddCommGroup H] [Fintype H] [DecidableEq H] [NeZero q]

/-- A point's initial status is known from its group label. A line needs
the single block that contains its probe. -/
def vertexQueries : V K (H × Fin q) → Finset (K × K × H)
  | .inl _ => ∅
  | .inr l => {((probe l).row, (probe l).u, (probe l).v.1)}

def queries (w : Fin t → E K (H × Fin q)) (y : Point K (H × Fin q)) : Finset (K × K × H) :=
  (search w y).biUnion vertexQueries

theorem card_queries_le (w : Fin t → E K (H × Fin q)) (y : Point K (H × Fin q)) :
    (queries w y).card ≤ (search w y).card := by
  refine card_biUnion_le.trans ?_
  have hv (v : V K (H × Fin q)) : (vertexQueries v).card ≤ 1 := by
    cases v <;> simp [vertexQueries]
  refine (sum_le_sum (fun v _ => hv v)).trans ?_
  simp

theorem phi_congr (S : Finset (H × Fin q)) (hS : S.Nonempty) (w : Fin t → E K (H × Fin q))
    (y : Point K (H × Fin q)) (T U : Table (K × K × H) q)
    (h : ∀ j ∈ queries w y, T j = U j) :
    phi S hS w (blocked T) y = phi S hS w (blocked U) y := by
  apply phi_congr_of_search
  intro v hv
  rw [mem_initial, mem_initial]
  cases v with
  | inl z => rfl
  | inr l =>
    have hj := h ((probe l).row, (probe l).u, (probe l).v.1)
      (mem_biUnion.mpr ⟨.inr l, hv, mem_singleton_self _⟩)
    simp only [live, blocked, hj]

/-- The deterministic rule uses the same history and palette at every input. -/
def rule (S : Finset (H × Fin q)) (hS : S.Nonempty) (w : Fin t → E K (H × Fin q)) :
    Rule (K × K × H) (Point K (H × Fin q)) q (Fintype.card K ^ 2 * S.card) where
  color y T := encode S (phi S hS w (blocked T) y) (phi_mem S hS w (blocked T) y)
  query := queries w
  localize y T U h := encode_congr S (phi_congr S hS w y T U h)

@[simp] theorem decode_rule_color (S : Finset (H × Fin q)) (hS : S.Nonempty)
    (w : Fin t → E K (H × Fin q)) (y : Point K (H × Fin q)) (T : Table (K × K × H) q) :
    decode K S ((rule S hS w).color y T) = phi S hS w (blocked T) y :=
  decode_encode _ _ _

theorem rule_query_card_le (S : Finset (H × Fin q)) (hS : S.Nonempty)
    (w : Fin t → E K (H × Fin q)) (y : Point K (H × Fin q)) :
    ((rule S hS w).query y).card ≤ (search w y).card :=
  card_queries_le w y

theorem expect_rule_query_le (S : Finset (H × Fin q)) (hS : S.Nonempty) (t : ℕ)
    (y : Point K (H × Fin q)) :
    (𝔼 w : Fin t → E K (H × Fin q), (((rule S hS w).query y).card : ℝ)) ≤
      (1 + ((Fintype.card K - 1 : ℕ) : ℝ) * Fintype.card (H × Fin q) /
        Fintype.card (E K (H × Fin q))) ^ t := by
  apply le_trans _ (expect_search_le t y)
  exact expect_le_expect fun w _ => Nat.cast_le.mpr (rule_query_card_le S hS w y)

theorem expect_mean_query_le (S : Finset (H × Fin q)) (hS : S.Nonempty) (t : ℕ) :
    (𝔼 w : Fin t → E K (H × Fin q), 𝔼 y, (((rule S hS w).query y).card : ℝ)) ≤
      (1 + ((Fintype.card K - 1 : ℕ) : ℝ) * Fintype.card (H × Fin q) /
        Fintype.card (E K (H × Fin q))) ^ t := by
  let _ : Nonempty (Point K (H × Fin q)) := ⟨⟨fun _ => false, 0, 0⟩⟩
  rw [expect_comm]
  exact expect_le univ_nonempty fun y _ => expect_rule_query_le S hS t y

end Rule

end ACPD.Palette
