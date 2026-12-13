import Mixed.Surplus.Definitions
import Mixed.Product.Groups

/-!
# Choosing a reserve with little surplus

A sequence of disjoint greedy groups of prescribed mean has at least one
group with at most the average share of the total surplus. Move that group
to the end, preserving the order of the other factors.
-/

noncomputable section
namespace ADCP.Mixed.Factor

theorem energy_perm {L M : List Factor} (h : L.Perm M) : energy L = energy M :=
  (h.map second).sum_eq

theorem totalSurplus_perm {L M : List Factor} (h : L.Perm M) (r : ℝ) :
    totalSurplus L r = totalSurplus M r :=
  (h.map fun A : Factor => A.surplus r).sum_eq

theorem totalSurplus_append (L M : List Factor) (r : ℝ) :
    totalSurplus (L ++ M) r = totalSurplus L r + totalSurplus M r := by
  rw [totalSurplus, List.map_append, List.sum_append]
  rfl

/-- Extract a reserve of mean in [b,b+D] losing at most a 1/N share of
the total surplus. The sign assumption on D excludes a vacuous negative
degree bound on an empty product. -/
theorem split_surplus (L : List Factor) (r : ℝ) {D b : ℝ} {N : ℕ}
    (hL : ∀ A ∈ L, A.mean ≤ D) (hb : 0 < b) (hN : 0 < N)
    (h : (N : ℝ) * (b+D) ≤ (chain L).mean) (hD : 0 ≤ D) :
    ∃ U S : List Factor, L.Perm (U ++ S) ∧ b ≤ (chain S).mean ∧
      (chain S).mean ≤ b+D ∧ totalSurplus S r * N ≤ totalSurplus L r := by
  induction N generalizing L with
  | zero => exact (Nat.lt_irrefl 0 hN).elim
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul] at h
    have h0 : 0 ≤ (n : ℝ) * (b+D) := by positivity
    obtain ⟨P, M, rfl, hlo, hhi⟩ := take_group hL hb (by linarith only [h0, h, hD])
    by_cases hp : totalSurplus P r * (↑(n+1 : ℕ) : ℝ) ≤ totalSurplus (P ++ M) r
    · exact ⟨M, P, List.perm_append_comm, hlo, hhi, hp⟩
    rw [totalSurplus_append, Nat.cast_succ] at hp
    have hn : 0 < n := by
      by_contra! hn
      have hn' : n = 0 := Nat.eq_zero_of_le_zero hn
      rw [hn', Nat.cast_zero] at hp
      linarith only [hp, totalSurplus_nonneg M r]
    rw [mean_append] at h
    have hM : ∀ A ∈ M, A.mean ≤ D := fun A hA => hL A (List.mem_append_right P hA)
    obtain ⟨U, S, he, hs, ht, hu⟩ := ih (L := M) hM hn (by linarith only [h, hhi])
    refine ⟨P ++ U, S, ?_, hs, ht, ?_⟩
    · rw [List.append_assoc]
      exact he.append_left P
    · have hsp : totalSurplus S r ≤ totalSurplus P r :=
        le_of_mul_le_mul_right (by linarith only [hu, hp]) (Nat.cast_pos.mpr hn : 0 < (n : ℝ))
      rw [Nat.cast_succ, totalSurplus_append]
      linarith only [hu, hsp]

/-- The group may also be chosen without a sign assumption on D if
at least one factor is present. -/
theorem split_surplus_of_nonempty (L : List Factor) (r : ℝ) {D b : ℝ} {N : ℕ}
    (hL : ∀ A ∈ L, A.mean ≤ D) (hb : 0 < b) (hN : 0 < N)
    (h : (N : ℝ) * (b+D) ≤ (chain L).mean) (hne : L ≠ []) :
    ∃ U S : List Factor, L.Perm (U ++ S) ∧ b ≤ (chain S).mean ∧
      (chain S).mean ≤ b+D ∧ totalSurplus S r * N ≤ totalSurplus L r := by
  obtain ⟨A, hA⟩ := List.exists_mem_of_ne_nil L hne
  exact split_surplus L r hL hb hN h (A.mean_nonneg.trans (hL A hA))

theorem retained_surplus {L U S : List Factor} {r : ℝ} {N : ℕ}
    (he : L.Perm (U ++ S)) (hs : totalSurplus S r * N ≤ totalSurplus L r) :
    totalSurplus L r * ((N : ℝ) - 1) ≤ totalSurplus U r * N := by
  rw [totalSurplus_perm he r, totalSurplus_append] at hs ⊢
  linarith only [hs]

end ADCP.Mixed.Factor
