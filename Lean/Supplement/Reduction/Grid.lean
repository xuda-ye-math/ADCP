import Mixed.Labels.Rate

/-!
# Uniformity in the input rate

For each positive rate below one, suppose a statement holds at every
sufficiently large exponent. Rounding the rate down on one finite grid
gives a common threshold for all rates above the rounding tolerance.
-/

noncomputable section
namespace ACPD.Mixed.Reduction
open Filter Finset

/-- The exponent is chosen before the target rate. The rounded rate is
a positive rational no greater than the target. -/
theorem eventually_lower_grid {P : ℝ → ℕ → Prop} {ε : ℝ} (hε : 0 < ε)
    (hs : ∀ t : ℝ, 0 < t → t < 1 → ∀ᶠ k : ℕ in atTop, P t k) :
    ∀ᶠ k : ℕ in atTop, ∀ τ : ℝ, ε < τ → τ < 1 →
      ∃ t, RationalRate t ∧ 0 < t ∧ t ≤ τ ∧ τ - ε ≤ t ∧ P t k := by
  obtain ⟨n,hn⟩ := exists_nat_gt (1 / ε)
  have hn' : 0 < (n:ℝ) := (one_div_pos.mpr hε).trans hn
  have hn₀ := Nat.cast_pos.mp hn'
  have hsize := (div_lt_iff₀ hε).mp hn
  have hg : ∀ᶠ k : ℕ in atTop, ∀ i ∈ Ico 1 n, P ((i:ℝ) / n) k := by
    refine (eventually_all_finset (Ico 1 n) (p := fun i k => P ((i:ℝ) / n) k)).mpr ?_
    intro i hi
    obtain ⟨hi₀,hi₁⟩ := mem_Ico.mp hi
    have hp : 0 < i := hi₀
    exact hs _ (div_pos (Nat.cast_pos.mpr hp) hn')
      ((div_lt_one hn').mpr (Nat.cast_lt.mpr hi₁))
  filter_upwards [hg] with k hk
  intro τ ht ht'
  have hp : 0 < τ := hε.trans ht
  let i := ⌊(n:ℝ)*τ⌋₊
  have hi : 0 < i := Nat.floor_pos.mpr
    (hsize.le.trans (mul_le_mul_of_nonneg_left ht.le hn'.le))
  have hi' : i < n := (Nat.floor_lt (mul_nonneg hn'.le hp.le)).mpr
    (mul_lt_of_lt_one_right hn' ht')
  have hi₀ : 0 < (i:ℝ) := Nat.cast_pos.mpr hi
  refine ⟨(i:ℝ) / n, ⟨i,n,hn₀,rfl⟩, div_pos hi₀ hn', ?_, ?_,
    hk i (mem_Ico.mpr ⟨hi,hi'⟩)⟩
  · rw [div_le_iff₀ hn',mul_comm]
    exact Nat.floor_le (by positivity)
  · rw [le_div_iff₀ hn']
    have h : (n:ℝ)*τ < (i:ℝ)+1 := Nat.lt_floor_add_one _
    linarith only [h,hsize]

end ACPD.Mixed.Reduction
