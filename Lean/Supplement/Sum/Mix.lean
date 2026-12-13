import Supplement.Sum.Basic

/-!
# Rational mixtures of finite factors

Multiplicities can compensate for the two graph orders. A prescribed
rational fraction of the vertices can therefore lie in either summand.
The same construction works simultaneously for every other factor.
-/

noncomputable section
namespace ADCP.Mixed.Factor

/-- Replication leaves both degree moments and every product fraction unchanged. -/
theorem exists_copies (A : Factor) {n : ℕ} (hn : 0 < n) :
    ∃ Y : Factor, Fintype.card Y.V = n * Fintype.card A.V ∧
      Y.mean = A.mean ∧ Y.second = A.second ∧
      ∀ W : Factor, (W.box Y).frac = (W.box A).frac := by
  induction n with
  | zero => exact (lt_irrefl 0 hn).elim
  | succ n ih =>
    by_cases h : n = 0
    · subst n
      exact ⟨A, (one_mul _).symm, rfl, rfl, fun _ => rfl⟩
    obtain ⟨Z,hZ,hm,hs,hf⟩ := ih (Nat.pos_of_ne_zero h)
    refine ⟨Z.disj A, ?_, ?_, ?_, ?_⟩
    · rw [card_disj, hZ, Nat.succ_mul]
    · rw [mean_disj, hm]
      ring
    · rw [second_disj, hs]
      ring
    · intro W
      rw [frac_box_disj, hf]
      ring

private theorem share_eq {a b : ℕ} (ha : a < b) (A B X Y : Factor)
    (hx : Fintype.card X.V = (b-a) * Fintype.card B.V * Fintype.card A.V)
    (hy : Fintype.card Y.V = a * Fintype.card A.V * Fintype.card B.V) :
    X.rightShare Y = (a:ℝ) / b := by
  rw [rightShare, hx, hy]
  simp only [Nat.cast_mul, Nat.cast_sub ha.le]
  have hd : ((b:ℝ)-a) * Fintype.card B.V * Fintype.card A.V +
      a * Fintype.card A.V * Fintype.card B.V =
      (b:ℝ) * Fintype.card A.V * Fintype.card B.V := by ring
  rw [hd, mul_div_mul_right _ _ (by positivity), mul_div_mul_right _ _ (by positivity)]

/-- The second summand has the prescribed share of all vertices. -/
theorem exists_mix (A B : Factor) {t : ℚ} (ht : 0 < t) (ht' : t < 1) :
    ∃ Y : Factor, Y.mean = (1-(t:ℝ))*A.mean + (t:ℝ)*B.mean ∧
      Y.second = (1-(t:ℝ))*A.second + (t:ℝ)*B.second ∧
      ∀ W : Factor, (W.box Y).frac =
        (1-(t:ℝ))*(W.box A).frac + (t:ℝ)*(W.box B).frac := by
  let a := t.num.natAbs
  have ha : (a : ℤ) = t.num := Int.natAbs_of_nonneg (Rat.num_pos.mpr ht).le
  have hq : (t:ℝ) = (a:ℝ) / t.den := by rw [Rat.cast_def, ← ha, Int.cast_natCast]
  have hp : 0 < a := by
    have h : 0 < (a : ℤ) := ha.symm ▸ Rat.num_pos.mpr ht
    exact_mod_cast h
  have hlt : a < t.den := by
    have h : (t:ℝ) < 1 := by exact_mod_cast ht'
    rw [hq, div_lt_iff₀ (Nat.cast_pos.mpr t.den_pos), one_mul] at h
    exact_mod_cast h
  obtain ⟨X,hx,hxm,hxs,hxf⟩ := A.exists_copies
    (Nat.mul_pos (Nat.sub_pos_of_lt hlt) (Fintype.card_pos (α := B.V)))
  obtain ⟨Y,hy,hym,hys,hyf⟩ := B.exists_copies
    (Nat.mul_pos hp (Fintype.card_pos (α := A.V)))
  have hr := (share_eq hlt A B X Y hx hy).trans hq.symm
  refine ⟨X.disj Y, ?_, ?_, ?_⟩
  · rw [mean_disj, hr, hxm, hym]
  · rw [second_disj, hr, hxs, hys]
  · intro W
    rw [frac_box_disj, hr, hxf, hyf]

/-- A positive mixture of equal-mean factors fits any strictly positive
allowance for an increase in the second moment. -/
theorem exists_small_mix (A B : Factor) (h : B.mean = A.mean) {ε : ℝ} (hε : 0 < ε) :
    ∃ (Y : Factor) (b : ℝ), 0 < b ∧ Y.mean = A.mean ∧ Y.second < A.second + ε ∧
      ∀ W : Factor, (W.box Y).frac = (1-b)*(W.box A).frac + b*(W.box B).frac := by
  have hb : 0 < B.second + 1 := add_pos_of_nonneg_of_pos B.second_nonneg one_pos
  obtain ⟨t,ht,ht'⟩ := exists_rat_btwn (lt_min zero_lt_one (div_pos hε hb))
  obtain ⟨ht1,hε'⟩ := lt_min_iff.mp ht'
  obtain ⟨Y,hm,hs,hf⟩ := exists_mix A B (Rat.cast_pos.mp ht) (by exact_mod_cast ht1)
  refine ⟨Y,t,ht,?_,?_,hf⟩
  · rw [hm, h]
    ring
  · rw [hs]
    have hlt := (lt_div_iff₀ hb).mp hε'
    linarith only [hlt, ht, mul_nonneg ht.le A.second_nonneg]

end ADCP.Mixed.Factor
