import ADCP.Binary.Geometry
import ADCP.Packing.System
import ADCP.Binary.ConeModel

/-!
# Fixed palettes and the active vertices

We select colors by membership of the group coordinate in a fixed set.
For every incident point the backup labels run through the group. Along a
line the primary group coordinate also runs through the group. Consequently
a fixed palette suffices for the two conditional degree estimates.
-/

noncomputable section
open Cone Finset
open scoped Classical BigOperators
namespace ADCP.Palette
open ADCP.Geometry

variable {K W : Type} [Field K] [Fintype K] [DecidableEq K] [AddCommGroup W] [Fintype W]

def system (K W : Type) [Field K] [Fintype K] [DecidableEq K] [AddCommGroup W] [Fintype W] :
    Packing.System (V K W) (E K W) (Fintype.card K - 1) (Fintype.card W) where
  carrier := vertices
  eligible := potential
  edge := verts
  sub _ := verts_subset_vertices
  uniform _ := card_verts
  linear _ _ _ _ := card_inter_le_one
  degree := card_incident_le

def probe (l : Line K W) : Act K W := query (origin l) l.i l.w

omit [Fintype W] in
theorem probe_line (y : Point K W) (i : K) (w : W) :
    probe (line y i w) = query y i w := by
  change query (origin (line y i w)) i w = _
  have eq := query_vary (origin (line y i w)) i i (y.d i) w
  simp only [vary_origin, ite_true] at eq
  exact eq.symm

def live (S : Finset W) (B : Act K W → Bool) : V K W → Prop
  | .inl y => (base y).w ∉ S
  | .inr l => l.w ∈ S ∧ B (probe l) = true

def initial (S : Finset W) (B : Act K W → Bool) : Finset (V K W) :=
  vertices.filter (live S B)

theorem mem_initial {S : Finset W} {B : Act K W → Bool} {v : V K W} :
    v ∈ initial S B ↔ v ∈ vertices ∧ live S B v := mem_filter

theorem active_iff (hm : 4 ≤ Fintype.card K) {S : Finset W} {B : Act K W → Bool} {y : Point K W} {w : W} :
    (y,w) ∈ (system K W).active (initial S B) ↔
      Regular y ∧ (base y).w ∉ S ∧ w ∈ S ∧ ∀ i, Valid y i → B (query y i w) = true := by
  rw [Packing.System.mem_active]
  change (y,w) ∈ potential ∧ verts (y,w) ⊆ initial S B ↔ _
  rw [mem_potential]
  constructor
  · rintro ⟨hy,h⟩
    have hp := (mem_initial.mp (h (inl_mem_verts.mpr (rfl : y = y)))).2
    have hl (i : K) (hi : Valid y i) : w ∈ S ∧ B (query y i w) = true := by
      have := (mem_initial.mp (h (line_mem_verts hi w))).2
      change w ∈ S ∧ B (probe (line y i w)) = true at this
      rwa [probe_line] at this
    have hne : ∃ i, Valid y i := by
      have hc := card_valid_directions hy
      obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (univ.filter (Valid y)).card from hc.symm ▸
        (by omega : 0 < Fintype.card K - 2))
      exact ⟨i,(mem_filter.mp hi).2⟩
    obtain ⟨i,hi⟩ := hne
    exact ⟨hy,hp,(hl i hi).1,fun j hj => (hl j hj).2⟩
  · rintro ⟨hy,hp,hw,hb⟩
    refine ⟨hy, fun v hv => mem_initial.mpr
      ⟨verts_subset_vertices (mem_potential.mpr hy) hv, ?_⟩⟩
    cases v with
    | inl z =>
      have hz : z = y := inl_mem_verts.mp hv
      subst z
      exact hp
    | inr a =>
      obtain ⟨hi,he⟩ := inr_mem_verts.mp hv
      change a.w ∈ S ∧ B (probe a) = true
      rw [← he, probe_line]
      exact ⟨hw,hb _ hi⟩

variable {H A : Type} {q : ℕ}

def blocked (T : Table (K × K × H) q) (e : Act K (H × Fin q)) : Bool :=
  decide (e.v.2 ∉ T (e.row,e.u,e.v.1))

def sampled (K H : Type) (P : A → Finset (Fin q)) (s : K × K × H → A) :
    Act K (H × Fin q) → Bool :=
  blocked (fun j => P (s j))

end ADCP.Palette
