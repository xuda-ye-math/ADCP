import ADCP.Packing.Drift
import ADCP.Packing.History
import ADCP.Packing.Schedule

/-!
# Averaging over the offer sequence and initial live set `V₀` (Section 4)

The initial live set `V₀` is indexed by a uniform sample from a finite type.
The same random offer sequence is applied to every initial set, independently
of the initial data. Here `pop j` is the expected live count `v_j = 𝔼[|V_j|]`.
-/
noncomputable section
open Finset
open scoped BigOperators
namespace ADCP.Packing.System

variable {V E A : Type} {k N B : ℕ} [DecidableEq V] [DecidableEq E] [Fintype E]
variable [Fintype A] (G : System V E k B) (V₀ : A → Finset V)

def avg (j : ℕ) (f : Finset V → ℝ) : ℝ :=
  𝔼 w : Fin j → E, 𝔼 a, f (G.play (V₀ a) w)

/-- Expected number of live vertices `v_j = 𝔼[|V_j|]` after `j` offers. -/
def pop (j : ℕ) := G.avg V₀ j fun u => (u.card : ℝ)

theorem avg_zero (f : Finset V → ℝ) : G.avg V₀ 0 f = 𝔼 a, f (V₀ a) := by
  simp [avg, play]

theorem avg_succ (j : ℕ) (f : Finset V → ℝ) :
    G.avg V₀ (j+1) f = G.avg V₀ j fun u => 𝔼 e, f (G.step u e) := by
  unfold avg
  rw [Fintype.expect_equiv (Fin.consEquiv (fun _ : Fin (j+1) => E)).symm _
      (fun z => 𝔼 a, f (G.step (G.play (V₀ a) z.2) z.1)) (by
        intro w
        simp only [play]
        rfl)]
  rw [← univ_product_univ, expect_product, expect_comm]
  exact expect_congr rfl fun w _ => expect_comm _ _ _

theorem avg_add (j : ℕ) (f g : Finset V → ℝ) :
    G.avg V₀ j (fun u => f u + g u) = G.avg V₀ j f + G.avg V₀ j g := by
  simp only [avg, expect_add_distrib]

theorem avg_mul (j : ℕ) (c : ℝ) (f : Finset V → ℝ) :
    G.avg V₀ j (fun u => c * f u) = c * G.avg V₀ j f := by
  simp only [avg, mul_expect]

theorem avg_le (j : ℕ) {f g : Finset V → ℝ}
    (h : ∀ a u, u ⊆ V₀ a → f u ≤ g u) :
    G.avg V₀ j f ≤ G.avg V₀ j g :=
  expect_le_expect fun w _ => expect_le_expect fun a _ =>
    h a _ (G.play_subset (V₀ a) w)

theorem avg_nonneg (j : ℕ) {f : Finset V → ℝ}
    (h : ∀ u, 0 ≤ f u) : 0 ≤ G.avg V₀ j f :=
  expect_nonneg fun _ _ => expect_nonneg fun _ _ => h _

variable [Nonempty E] [Nonempty A]

theorem avg_const (j : ℕ) (x : ℝ) :
    G.avg V₀ j (fun _ => x) = x := by
  simp only [avg, Fintype.expect_const]

omit [Nonempty A] in
theorem pop_antitone : Antitone (G.pop V₀) := by
  apply antitone_nat_of_succ_le
  intro j
  unfold pop
  rw [avg_succ]
  apply avg_le
  intro a u _
  calc
    _ ≤ 𝔼 _e : E, (u.card : ℝ) := expect_le_expect fun e _ =>
      Nat.cast_le.mpr (card_le_card (G.step_subset u e))
    _ = _ := Fintype.expect_const _

theorem pop_bound (hs : ∀ a, (V₀ a).card ≤ k*N) (j : ℕ) :
    G.pop V₀ j ≤ (k:ℝ)*N := by
  calc
    _ ≤ G.avg V₀ j (fun _ => (k:ℝ)*N) := by
      apply avg_le
      intro a u hu
      exact_mod_cast (card_le_card hu).trans (hs a)
    _ = _ := G.avg_const V₀ j _

omit [Nonempty E] in
theorem sum_step_card (u : Finset V) :
    (∑ e, (G.step u e).card) + ∑ v ∈ u, G.deg u v = Fintype.card E * u.card := by
  have hc (e : E) : (G.step u e).card + (u.filter fun v => e ∈ G.inc u v).card = u.card := by
    have h : G.step u e = u.filter (fun v => e ∉ G.inc u v) := by
      ext v
      rw [mem_step_iff_not_inc, mem_filter]
    rw [h, add_comm, card_filter_add_card_filter_not]
  have hd (v : V) : G.deg u v = ∑ e : E, if e ∈ G.inc u v then 1 else 0 := by
    rw [deg, ← card_filter]
    congr 1
    ext e
    simp
  simp_rw [hd]
  rw [sum_comm (s := u), ← sum_add_distrib]
  simpa only [card_filter, sum_const, nsmul_eq_mul, card_univ, Nat.cast_id] using
    sum_congr (s₁ := univ) rfl (fun e _ => hc e)

omit [Fintype E] [Nonempty E] in
theorem degree_defect (u : Finset V) (D a : ℝ) (ha : 0 < a) (hB : 0 < B) :
    D * u.card ≤ (∑ v ∈ u, (G.deg u v : ℝ)) +
      (B / a : ℝ) * u.card + (a / B : ℝ) * G.err u D := by
  have hv (v : V) : D ≤ (G.deg u v:ℝ) + B / a + a / B * ((G.deg u v:ℝ)-D)^2 := by
    have hs := sq_nonneg ((B:ℝ) + a * ((G.deg u v:ℝ)-D))
    field_simp
    nlinarith [sq_nonneg ((B:ℝ) - a * ((G.deg u v:ℝ)-D))]
  have ht := sum_le_sum (s := u) (fun v _ => hv v)
  rw [sum_const, nsmul_eq_mul, sum_add_distrib, sum_add_distrib, sum_const, nsmul_eq_mul,
    ← mul_sum] at ht
  unfold err
  linarith

omit [Nonempty A] in
theorem pop_step (j : ℕ) (D a : ℝ) (ha : 0 < a) (hB : 0 < B) :
    (Fintype.card E : ℝ) * G.pop V₀ (j+1) + D * G.pop V₀ j ≤
      (Fintype.card E : ℝ) * G.pop V₀ j + (B/a) * G.pop V₀ j +
      (a / B) * G.avg V₀ j (fun u => G.err u D) := by
  simp only [pop, avg_succ, ← avg_mul, ← avg_add]
  apply G.avg_le
  intro i u _
  have hP : 0 < (Fintype.card E : ℝ) := by exact_mod_cast Fintype.card_pos
  rw [Fintype.expect_eq_sum_div_card, mul_div_cancel₀ _ hP.ne']
  have hcount : (∑ e, ((G.step u e).card : ℝ)) + ∑ v ∈ u, (G.deg u v:ℝ) =
      (Fintype.card E:ℝ) * u.card := by exact_mod_cast G.sum_step_card u
  linarith only [hcount, G.degree_defect u D a ha hB]

/-- Recursion for the expected quadratic potential `𝔼[Z_j]` over earlier offers. -/
theorem error_step (hs : ∀ a, (V₀ a).card ≤ k*N)
    (hk : 1 ≤ k) (hB : 0 < B)
    (hP : Fintype.card E = N*B) (hBN : B ≤ N)
    (D : ℝ) (hD : 0 ≤ D) (hD' : D ≤ B) (j : ℕ) :
    G.avg V₀ (j+1) (fun u => G.err u (D - ((k:ℝ)-1)*D^2/(N*(B:ℝ)))) ≤
      (1 + 2*(k:ℝ)/N) * G.avg V₀ j (fun u => G.err u D) + 4*(k:ℝ)^3*B := by
  have hn₀ : 0 < N := hB.trans_le hBN
  have hP₂ : B^2 ≤ Fintype.card E := by
    rw [hP, sq]
    exact Nat.mul_le_mul_right _ hBN
  rw [avg_succ]
  calc
    _ ≤ G.avg V₀ j (fun u => (1 + 2*(k:ℝ)/N) * G.err u D + 4*(k:ℝ)^3*B) := by
      apply G.avg_le
      intro i u hu
      have h := G.err_step u D hk hB hP₂ hD hD'
      rw [hP, Nat.cast_mul, show 2*(k:ℝ)*B/(N*(B:ℝ)) = 2*(k:ℝ)/N by field_simp] at h
      refine h.trans (add_le_add_right ?_ _)
      have hcard : (u.card:ℝ) ≤ (k:ℝ)*N := by exact_mod_cast (card_le_card hu).trans (hs i)
      calc
        _ ≤ 4 * (k:ℝ)^2 * B^2 * ((k:ℝ)*N) / (N*(B:ℝ)) := by gcongr
        _ = _ := by field_simp
    _ = _ := by rw [avg_add, avg_mul, avg_const]

end ADCP.Packing.System
