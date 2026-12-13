import General.Primary.Tests

/-!
# Eligibility after fixing the conditions at one live vertex

The tests can be read on the original sample without conditioning. We only
compare their result to the edge event on samples where that vertex is live.
-/

noncomputable section
namespace ACPD.General.Frame
open Finset
open scoped Classical BigOperators

variable {F K 𝕂 : Type} {L : ℕ} [Field F] [AddCommGroup K] [Module F K]
    [Field 𝕂] [Algebra F 𝕂] [Fintype K] [DecidableEq K]
variable (g : Frame F K 𝕂)

variable [Fintype F] [DecidableEq F] [DecidableEq 𝕂]
  {A B C : Type} (f : A → Prop) (b : B → Prop)
  (s : Trial K 𝕂 A B C) (W : Finset 𝕂)

omit [DecidableEq 𝕂] in
theorem pass_first_pairs (u : Flags K 𝕂) (Y : State K 𝕂 L) (z : Shade K 𝕂) :
    (g.web L).pass (g.firstLine u W) Y z ↔
      z.1 = 0 ∧ z.2 ∈ W ∧ (∀ a, ¬g.singleMark u Y a) ∧
        (∀ p ∈ pairs F K, ¬u.mark (g.duo Y z.2 p)) := by
  rw [pass_first]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · intro h p hp
    exact h p.1 p.2 (mem_pairs.mp hp).1
  · intro h a c hac
    simpa only [duo_sorted] using h _ (sorted_mem hac)

theorem firstPointTests_iff (Y : State K 𝕂 L) (z : Shade K 𝕂)
    (hy : g.primary (flags f b s) Y) (hz : z.1 = 0) (hw : z.2 ∈ W) :
    (g.web L).pass (g.firstLine (flags f b s) W) Y z ↔
      (g.firstPointTests Y z).holds (fun x => ¬f x) (fun x => ¬b x) (fun _ _ _ => True) s := by
  rw [g.pass_first_pairs W, and_iff_right hz, and_iff_right hw, and_iff_right hy.2]
  simp only [Tests.holds, firstPointTests, flags, forall_mem_image]
  simp

theorem firstLineTests_iff (a : Dir F K) (Y : State K 𝕂 L) (z : Shade K 𝕂)
    (hl : g.firstLine (flags f b s) W a (g.line a Y) z) (x : 𝕂) :
    (g.primary (flags f b s) (g.slide a Y x) ∧
      (g.web L).pass (g.firstLine (flags f b s) W) (g.slide a Y x) z) ↔
      (g.firstLineTests a Y z.2 x).holds (fun v => ¬f v) (fun v => ¬b v)
        (fun _ _ _ => True) s := by
  let Z := g.slide a Y x
  let u := flags f b s
  have hd : g.firstLine u W a Z z :=
    (g.firstLine_line u W a Z z).mp (by simpa only [Z, line_slide] using hl)
  obtain ⟨hz,hw,hsa,hda⟩ := hd
  rw [g.pass_first_pairs W, and_iff_right hz, and_iff_right hw]
  have he : (g.firstLineTests a Y z.2 x).holds (fun v => ¬f v) (fun v => ¬b v)
      (fun _ _ _ => True) s ↔
      ((∀ p ∈ away a, ¬u.mark (g.duo Z z.2 p)) ∧
       (∀ c ∈ univ.erase a, ¬g.singleMark u Z c)) ∧ ¬u.reserve (Z.1,Z.2.1) := by
    simp only [Tests.holds, firstLineTests, forall_mem_union, forall_mem_image,
      Z, u, flags, singleMark, solo]
    simp
  rw [he]
  constructor
  · rintro ⟨⟨hn,hs⟩,_,hp⟩
    exact ⟨⟨fun p h => hp p (mem_away.mp h).1, fun c _ => hs c⟩,hn⟩
  · rintro ⟨⟨hp,hs⟩,hn⟩
    have hs' (c : Dir F K) : ¬g.singleMark u Z c := by
      by_cases hc : c = a
      · exact hc.symm ▸ hsa
      · exact hs c (mem_erase.mpr ⟨hc,mem_univ _⟩)
    refine ⟨⟨hn,hs'⟩,hs',?_⟩
    intro p h
    have hne := (mem_pairs.mp h).1
    change ¬u.mark (g.duo Z z.2 p)
    by_cases h₁ : a = p.1
    · unfold duo
      rw [← h₁]
      exact hda p.2 (by rwa [h₁])
    by_cases h₂ : a = p.2
    · unfold duo
      rw [g.joint_comm, ← h₂]
      exact hda p.1 (by rw [h₂]; exact hne.symm)
    exact hp p (mem_away.mpr ⟨h,h₁,h₂⟩)

end ACPD.General.Frame
