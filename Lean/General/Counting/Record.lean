import General.Counting.RecordCount

/-!
# Counting outputs at a fixed source

The cost in missing records is charged to the destination and incoming
row. Extra records at any one report are charged to pairs of marks.
Palette injectivity suffices for the remaining reports to count as
distinct encoded outcomes.
-/

noncomputable section
namespace ADCP.General.Frame
open Finset Tests
open scoped Classical BigOperators

variable {F K 𝕂 : Type} {L t₀ t₁ r : ℕ} [Field F] [AddCommGroup K] [Module F K]
    [Field 𝕂] [Algebra F 𝕂] [Fintype K] [DecidableEq K] [NeZero L]
    [Fintype F] [DecidableEq F] [Fintype 𝕂] [DecidableEq 𝕂] [CharP F 2]
variable (g : Frame F K 𝕂) (u : Flags K 𝕂) (W₀ W : Finset 𝕂)
    (w₀ : History K 𝕂 L t₀) (w₁ : History K 𝕂 L t₁) (U : Mask (K × 𝕂) F L)

/-- The phase and unencoded color reported by one arriving action. -/
def report (X : State K 𝕂 L) (e : Action F K 𝕂 L) : Report F K 𝕂 L :=
  (e.2.1, g.paint u W₀ W w₀ w₁ U ((g.moves L).act e.1 e.2 X))

def records (X : State K 𝕂 L) : Finset (Action F K 𝕂 L) :=
  univ.filter fun e => e.2 ∈ U e.1 ∧
    g.recorded u W₀ W w₀ w₁ U (e.1.1, e.2.1) ((g.moves L).act e.1 e.2 X)
      (g.report u W₀ W w₀ w₁ U X e).2

theorem permitted_le_records (X : State K 𝕂 L) :
    (∑ j, ((U j).card : ℝ)) ≤ ((g.records u W₀ W w₀ w₁ U X).card : ℝ) +
      ∑ j : K × 𝕂, ∑ c : Token F L, g.loss u W₀ W w₀ w₁ U (j.1, c.1) ((g.moves L).act j c X) := by
  rw [← sum_ind_mem (g.records u W₀ W w₀ w₁ U X),
    Fintype.sum_prod_type (fun e => ind (e ∈ g.records u W₀ W w₀ w₁ U X)), ← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  rw [← sum_ind_mem (U j), ← sum_add_distrib]
  refine sum_le_sum fun c _ => ?_
  let Y := (g.moves L).act j c X
  let a : Dir F K := (j.1, c.1)
  have h₀ := g.loss_nonneg u W₀ W w₀ w₁ U a Y
  by_cases hp : c ∈ U j
  · refine (ind_le _).trans ?_
    by_cases hl : g.loss u W₀ W w₀ w₁ U a Y < 1
    · have he : (j, c) ∈ g.records u W₀ W w₀ w₁ U X :=
        mem_filter.mpr ⟨mem_univ _, hp, g.recorded_of_loss_lt_one u W₀ W w₀ w₁ U hl⟩
      have hi : ind ((j, c) ∈ g.records u W₀ W w₀ w₁ U X) = 1 := by simp [ind, he]
      rw [hi]
      exact le_add_of_nonneg_right h₀
    · exact (not_lt.mp hl).trans (le_add_of_nonneg_left (ind_nonneg _))
  · rw [show ind (c ∈ U j) = 0 by simp [ind, hp]]
    exact add_nonneg (ind_nonneg _) h₀

theorem records_le_reports (X : State K 𝕂 L) :
    ((g.records u W₀ W w₀ w₁ U X).card : ℝ) ≤
      (((g.records u W₀ W w₀ w₁ U X).image (g.report u W₀ W w₀ w₁ U X)).card : ℝ) +
      ∑ o, g.duplicates u X o := by
  refine g.decoded_sum u W₀ W w₀ w₁ U ?_
  intro e he
  obtain ⟨_, hp, hr⟩ := mem_filter.mp he
  exact g.recover_act u W₀ W w₀ w₁ U (e := e) hp hr

variable (hW : W₀ ⊆ W) (encode : Paint K 𝕂 L → Fin r)
    (henc : Set.InjOn encode {z | z.2.1 ∈ W}) (π : Policy F (K × 𝕂) (State K 𝕂 L) L r)
    (hc : ∀ Y, π.color Y U = encode (g.paint u W₀ W w₀ w₁ U Y))

include hW henc hc in
theorem reports_le_outcomes (X : State K 𝕂 L) :
    ((g.records u W₀ W w₀ w₁ U X).image (g.report u W₀ W w₀ w₁ U X)).card ≤
      (outcomes (g.moves L) π X U).card := by
  let S := (g.records u W₀ W w₀ w₁ U X).image (g.report u W₀ W w₀ w₁ U X)
  have hw : ∀ o ∈ S, o.2.2.1 ∈ W := by
    intro o ho
    obtain ⟨e, he, rfl⟩ := mem_image.mp ho
    exact g.recorded_mem u W₀ W w₀ w₁ U hW (mem_filter.mp he).2.2
  refine card_le_card_of_injOn (fun o => (o.1, encode o.2)) ?_ ?_
  · intro o ho
    obtain ⟨e, he, rfl⟩ := mem_image.mp ho
    simp only [Finset.mem_coe, outcomes, mem_biUnion, mem_image]
    refine ⟨e.1, mem_univ _, e.2, (mem_filter.mp he).2.1, ?_⟩
    exact Prod.ext rfl (hc _)
  · intro o ho o' ho' he
    simp only [Prod.mk.injEq] at he
    exact Prod.ext he.1 (henc (hw o ho) (hw o' ho') he.2)

include hW henc hc in
/-- The deterministic accounting inequality, before averaging over any data. -/
theorem record_bound (X : State K 𝕂 L) :
    (∑ j, ((U j).card : ℝ)) ≤ ((outcomes (g.moves L) π X U).card : ℝ) +
      (∑ j : K × 𝕂, ∑ c : Token F L, g.loss u W₀ W w₀ w₁ U (j.1, c.1) ((g.moves L).act j c X)) +
      ∑ o : Report F K 𝕂 L, g.duplicates u X o := by
  have h := g.reports_le_outcomes u W₀ W w₀ w₁ U hW encode henc π hc X
  refine (g.permitted_le_records u W₀ W w₀ w₁ U X).trans ?_
  rw [add_right_comm ((outcomes (g.moves L) π X U).card : ℝ)]
  exact add_le_add ((g.records_le_reports u W₀ W w₀ w₁ U X).trans
    (add_le_add (Nat.cast_le.mpr h) le_rfl)) le_rfl

end ADCP.General.Frame
