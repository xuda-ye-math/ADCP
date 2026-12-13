import General.Counting.RecordDecode

/-!
# Recovering the three kinds of records

The first matching forbids every mark needed for the other records.
For a proposal, the reconstructed probe is the actual permitted action.
For a backup the very same probe must be absent from the permitted table.
-/

noncomputable section
namespace ADCP.General.Frame
open Finset
open scoped Classical BigOperators

variable {F K 𝕂 : Type} {L t₀ t₁ : ℕ} [Field F] [AddCommGroup K] [Module F K]
    [Field 𝕂] [Algebra F 𝕂] [Fintype K] [DecidableEq K] [NeZero L]
    [Fintype F] [DecidableEq F] [Fintype 𝕂] [DecidableEq 𝕂]
variable (g : Frame F K 𝕂) (u : Flags K 𝕂) (W₀ W : Finset 𝕂)
    (w₀ : History K 𝕂 L t₀) (w₁ : History K 𝕂 L t₁) (U : Mask (K × 𝕂) F L)
    {X : State K 𝕂 L} {a b : Dir F K} {x : 𝕂} {s : Fin L} {z : Shade K 𝕂}

theorem decode_first (h : g.firstPick u W₀ w₀ (g.hit a X x s) = some z) :
    g.decoded u W₀ W w₀ w₁ U X (a.2, coat (g.hit a X x s) z) none (address a x s) := by
  obtain ⟨h0, _, _, hm⟩ := (g.pass_first u W₀ _ _).mp ((g.web L).pick_some_spec h).2
  obtain ⟨κ, w⟩ := z
  change κ = 0 at h0
  subst κ
  simp only [decoded, coat, sum_hit, add_sub_cancel_left, add_zero]
  simp only [hit, dirAt_add, needed]
  constructor
  · rintro b ⟨hb, he⟩
    have hu := hm a b hb.symm
    simp only [hit, joint_add_axis_left] at hu
    exact hu ((g.joint_comm b a X.2.1 w) ▸ he)
  · exact ⟨x, h, rfl⟩

theorem decode_proposed (hab : a.1 ≠ b.1) (hm : g.singleMark u (g.hit b X x s) a)
    (hp : (b.2, s) ∈ U (block b x)) :
    g.decoded u W₀ W w₀ w₁ U X (b.2, g.proposed a (g.hit b X x s)) (some a)
      (address b x s) := by
  refine ⟨g.needed_proposed u hab hm, Or.inl ?_⟩
  rw [g.probe_proposed hab]
  exact ⟨hp, rfl⟩

theorem decode_next (h : g.nextPick u W w₁ U (g.hit a X x s) = some z) :
    g.decoded u W₀ W w₀ w₁ U X (a.2, coat (g.hit a X x s) z) (some a)
      (address a x s) := by
  obtain ⟨hκ, _, hm, hp⟩ := (g.pass_next u W U _ _).mp ((g.web L).pick_some_spec h).2
  refine ⟨?_, Or.inr ⟨?_, ?_⟩⟩
  · simp only [needed, coat, hit, dirAt_offset]
    have he := hm a
    simp only [hit, joint_add_axis_left] at he
    exact ⟨(mate_fst_ne hκ a).symm, he⟩
  · rw [probe_coat]
    exact hp a
  · simp only [coat, sum_hit, add_sub_cancel_left]
    simp only [hit, add_sub_cancel_left]
    exact ⟨x, h, rfl⟩

theorem recover {C : Paint K 𝕂 L} (hp : (a.2, s) ∈ U (block a x))
    (h : g.recorded u W₀ W w₀ w₁ U a (g.hit a X x s) C) :
    ∃ tag, g.decoded u W₀ W w₀ w₁ U X (a.2, C) tag (address a x s) := by
  rcases h with ⟨z, hz, rfl⟩ | ⟨b, hab, hm, _, rfl⟩ | ⟨z, hz, rfl⟩
  · exact ⟨none, g.decode_first u W₀ W w₀ w₁ U hz⟩
  · exact ⟨some b, g.decode_proposed u W₀ W w₀ w₁ U hab.symm hm hp⟩
  · exact ⟨some a, g.decode_next u W₀ W w₀ w₁ U hz⟩

theorem recover_act [CharP F 2] {C : Paint K 𝕂 L} {e : Action F K 𝕂 L}
    (hp : e.2 ∈ U e.1) (h : g.recorded u W₀ W w₀ w₁ U (e.1.1, e.2.1)
      ((g.moves L).act e.1 e.2 X) C) :
    ∃ tag, g.decoded u W₀ W w₀ w₁ U X (e.2.1, C) tag e := by
  rw [moves_act] at h
  have he := g.recover u W₀ W w₀ w₁ U (X := X) (a := (e.1.1, e.2.1))
    (x := algebraMap F 𝕂 (e.2.1 : F) * e.1.2) (s := e.2.2) (by rw [block_mul]; exact hp) h
  rw [address_mul] at he
  exact he

end ADCP.General.Frame
