import General.Counting.RecordBase

/-!
# Decoding records at a fixed source and output

An unmarked line gives a first matching record. For all other records
the extra datum is one direction with a required mark. The permission
of a uniquely determined probe distinguishes a proposal from a backup.
-/

noncomputable section
namespace ACPD.General.Frame
open Finset
open scoped Classical BigOperators

variable {F K 𝕂 : Type} {L t t₀ t₁ : ℕ} [Field F] [AddCommGroup K] [Module F K]
    [Field 𝕂] [Algebra F 𝕂]
variable (g : Frame F K 𝕂) (u : Flags K 𝕂) (W₀ W : Finset 𝕂)
    (w₀ : History K 𝕂 L t₀) (w₁ : History K 𝕂 L t₁) (U : Mask (K × 𝕂) F L)

/-- The block and token corresponding to an action in directional coordinates. -/
def address (a : Dir F K) (x : 𝕂) (s : Fin L) : Action F K 𝕂 L := (block a x, a.2, s)

omit [AddCommGroup K] [Module F K] in
@[simp] theorem address_mul (e : Action F K 𝕂 L) :
    address (e.1.1, e.2.1) (algebraMap F 𝕂 (e.2.1 : F) * e.1.2) e.2.2 = e := by
  change address (e.1.1, e.2.1) (algebraMap F 𝕂 ((e.1.1, e.2.1).2 : F) * e.1.2) _ = _
  rw [address, block_mul]

variable [Fintype K] [DecidableEq K] [NeZero L]

/-- The unique action that could produce the indicated proposal. -/
def probe (X : State K 𝕂 L) (o : Report F K 𝕂 L) (a : Dir F K) : Action F K 𝕂 L :=
  let b := dirAt X.1 o.1 o.2.1
  address b (g.dist a b X.2.1 o.2.2.1) (o.2.2.2 - offSum X.2.2 a.1)

theorem probe_proposed {a b : Dir F K} (hab : a.1 ≠ b.1) (X : State K 𝕂 L) (x : 𝕂)
    (s : Fin L) :
    g.probe X (b.2, g.proposed a (g.hit b X x s)) a = address b x s := by
  have hd : g.dist a b X.2.1 (g.label a (X.2.1 + g.axis b x)) = x :=
    ((g.label_add_axis_eq_iff (ne_of_apply_ne Prod.fst hab)).mp rfl).symm
  simp only [probe, g.proposed_hit hab, dirAt_add, hd, add_sub_cancel_left]

/-- The probe recovered from the reported backup agrees with its table test. -/
theorem probe_coat (a : Dir F K) (X : State K 𝕂 L) (x : 𝕂) (s : Fin L) (z : Shade K 𝕂) :
    g.probe X (a.2, coat (g.hit a X x s) z) a =
      (g.capture a (g.hit a X x s) z.1 z.2, a.2, (g.hit a X x s).2.2 a.1) := by
  simp only [probe, coat, probe_short, capture_eq_block]
  simp only [hit, dirAt_offset, dist_add_axis_left, address, mate_snd]

theorem needed_proposed {a b : Dir F K} (hab : a.1 ≠ b.1) {X : State K 𝕂 L}
    {x : 𝕂} {s : Fin L} (hm : g.singleMark u (g.hit b X x s) a) :
    g.needed u X (b.2, g.proposed a (g.hit b X x s)) a := by
  have hd : g.dist a b X.2.1 (g.label a (X.2.1 + g.axis b x)) = x :=
    ((g.label_add_axis_eq_iff (ne_of_apply_ne Prod.fst hab)).mp rfl).symm
  simp only [needed, g.proposed_hit hab, dirAt_add, joint, hd]
  exact ⟨hab, hm⟩

variable [Fintype F] [DecidableEq F] [Fintype 𝕂] [DecidableEq 𝕂]

/-- A fixed line, shade and short change, with the long change still unknown. -/
def selected (P : State K 𝕂 L → Prop) (Q : Dir F K → State K 𝕂 L → Shade K 𝕂 → Prop)
    (v : History K 𝕂 L t) (X : State K 𝕂 L) (a : Dir F K) (s : Fin L)
    (z : Shade K 𝕂) (e : Action F K 𝕂 L) : Prop :=
  ∃ x, (g.web L).pick P Q v (g.hit a X x s) = some z ∧ e = address a x s

theorem selected_unique {P : State K 𝕂 L → Prop} {Q : Dir F K → State K 𝕂 L → Shade K 𝕂 → Prop}
    {v : History K 𝕂 L t} {X : State K 𝕂 L} {a : Dir F K} {s : Fin L}
    {z : Shade K 𝕂} {e e' : Action F K 𝕂 L}
    (h : g.selected P Q v X a s z e) (h' : g.selected P Q v X a s z e') : e = e' := by
  obtain ⟨x, hx, rfl⟩ := h
  obtain ⟨y, hy, rfl⟩ := h'
  have he := (g.web L).pick_inj (a := a) (g.line_hit_congr a X x y s) hx hy
  rw [(g.hit_inj a X he).1]

/-- A missing direction denotes a first matching record. In the other two
cases a direction specifies both a mark and the block to check. -/
def decoded (X : State K 𝕂 L) (o : Report F K 𝕂 L) (tag : Option (Dir F K))
    (e : Action F K 𝕂 L) : Prop :=
  let s := o.2.2.2 - ∑ k, X.2.2 k
  match tag with
  | none => (∀ a, ¬ g.needed u X o a) ∧
      g.selected (g.primary u) (g.firstLine u W₀) w₀ X
        (dirAt X.1 o.1 o.2.1) s (0, o.2.2.1) e
  | some a =>
      let p := g.probe X o a
      g.needed u X o a ∧
        ((p.2 ∈ U p.1 ∧ e = p) ∨ (p.2 ∉ U p.1 ∧
          g.selected (backup u) (g.nextLine u W U) w₁ X a s
            (o.2.1 - (X.1 + (a.2 : F) • a.1), o.2.2.1) e))

theorem decoded_unique {X : State K 𝕂 L} {o : Report F K 𝕂 L} {tag : Option (Dir F K)}
    {e e' : Action F K 𝕂 L} (h : g.decoded u W₀ W w₀ w₁ U X o tag e)
    (h' : g.decoded u W₀ W w₀ w₁ U X o tag e') : e = e' := by
  cases tag with
  | none => exact g.selected_unique h.2 h'.2
  | some a =>
    rcases h.2 with ⟨hp, rfl⟩ | ⟨hp, hs⟩ <;>
      rcases h'.2 with ⟨hp', he'⟩ | ⟨hp', hs'⟩
    · exact he'.symm
    · exact (hp' hp).elim
    · exact (hp hp').elim
    · exact g.selected_unique hs hs'

theorem decoded_pair {X : State K 𝕂 L} {o : Report F K 𝕂 L} {i j : Option (Dir F K)}
    {e e' : Action F K 𝕂 L} (hne : e ≠ e') (h : g.decoded u W₀ W w₀ w₁ U X o i e)
    (h' : g.decoded u W₀ W w₀ w₁ U X o j e') :
    ∃ a b, a ≠ b ∧ g.needed u X o a ∧ g.needed u X o b ∧
      g.decoded u W₀ W w₀ w₁ U X o (some a) e := by
  cases i <;> cases j
  · exact (hne (g.decoded_unique u W₀ W w₀ w₁ U h h')).elim
  · exact (h.1 _ h'.1).elim
  · exact (h'.1 _ h.1).elim
  · rename_i a b
    refine ⟨a, b, ?_, h.1, h'.1, h⟩
    rintro rfl
    exact hne (g.decoded_unique u W₀ W w₀ w₁ U h h')

end ACPD.General.Frame
