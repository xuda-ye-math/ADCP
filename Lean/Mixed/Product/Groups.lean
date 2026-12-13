import Mixed.Product.Moments

/-!
# Greedy grouping by total mean degree

A prefix reaches the target mean with overshoot at most the largest
single-factor mean. We repeat this construction on the untouched suffix.
The two applications differ only in the estimate of the second moments
of the factors inside a selected group.
-/

noncomputable section
namespace ACPD.Mixed.Factor

variable {L : List Factor} {R : ℝ} {n b : ℕ}

/-- Accumulate the first group up to and including the factor at which
the running mean first reaches the positive target `t`. -/
theorem take_group {t : ℝ} (hL : ∀ A ∈ L, A.mean ≤ R)
    (ht : 0 < t) (h : t ≤ (chain L).mean) :
    ∃ U S : List Factor, L = U ++ S ∧ t ≤ (chain U).mean ∧ (chain U).mean ≤ t + R := by
  induction L generalizing t with
  | nil =>
    rw [chain, mean_unit] at h
    exact (ht.not_ge h).elim
  | cons A L ih =>
    rw [chain, mean_box] at h
    by_cases hA : t ≤ A.mean
    · refine ⟨[A], L, rfl, ?_, ?_⟩
      · rw [(chain_singleton A).mean]
        exact hA
      · rw [(chain_singleton A).mean]
        exact (hL A List.mem_cons_self).trans (le_add_of_nonneg_left ht.le)
    · have hL' : ∀ B ∈ L, B.mean ≤ R := fun B hB => hL B (List.mem_cons_of_mem _ hB)
      obtain ⟨U,S,hUS,hu,hv⟩ :=
        ih hL' (sub_pos.mpr (lt_of_not_ge hA)) (by linarith)
      refine ⟨A :: U, S, congrArg (A :: ·) hUS, ?_, ?_⟩ <;>
        rw [chain, mean_box] <;> linarith

/-- A group of mean at most twice the target has an admissible second
moment if the sum of individual second moments is at most `R` times
the group mean. -/
theorem admissible_of_energy {U : List Factor} (hRb : R ≤ (b : ℝ))
    (hlo : (b : ℝ) ≤ (chain U).mean) (hhi : (chain U).mean ≤ b + R)
    (he : energy U ≤ R * (chain U).mean) : (chain U).admissible b := by
  have hμ : (chain U).mean ≤ 2 * b := by linarith
  refine ⟨hlo, hμ, ?_⟩
  calc
    _ ≤ (chain U).mean ^ 2 + energy U := second_chain_le U
    _ ≤ (2 * (b : ℝ)) ^ 2 + b * (2 * b) := by
      have h0 := (chain U).mean_nonneg
      exact add_le_add (pow_le_pow_left₀ h0 hμ 2)
        (he.trans (mul_le_mul hRb hμ h0 (Nat.cast_nonneg b)))
    _ = _ := by ring

private theorem take_groups_aux (hR : 0 ≤ R) (hb : 0 < b) (hRb : R ≤ (b : ℝ))
    (hL : ∀ A ∈ L, A.mean ≤ R)
    (he : ∀ U, U.Sublist L → (b : ℝ) ≤ (chain U).mean → energy U ≤ R * (chain U).mean)
    (h : (n : ℝ) * (b + R) ≤ (chain L).mean) :
    ∃ T S : List Factor, T.length = n ∧ (∀ A ∈ T, A.admissible b) ∧
      (chain L).Similar ((chain T).box (chain S)) ∧ S.IsSuffix L ∧
      (n : ℝ) * b ≤ (chain T).mean ∧ (chain T).mean ≤ (n : ℝ) * (b + R) := by
  induction n generalizing L with
  | zero =>
    exact ⟨[], L, rfl, by simp, (unit_box _).symm, List.suffix_rfl,
      by simp [chain, mean_unit], by simp [chain, mean_unit]⟩
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul] at h
    have h0 : 0 ≤ (n : ℝ) * (b + R) := by positivity
    obtain ⟨U,M,rfl,hu,hv⟩ := take_group hL (Nat.cast_pos.mpr hb) (by linarith)
    rw [mean_append] at h
    have hM := List.sublist_append_right U M
    have had := admissible_of_energy hRb hu hv (he U (List.sublist_append_left U M) hu)
    obtain ⟨T,S,hlen,hT,hsim,hsuf,hlo,hhi⟩ :=
      ih (L := M) (fun A hA => hL A (hM.subset hA))
        (fun V hV => he V (hV.trans hM)) (by linarith)
    refine ⟨chain U :: T, S, by simp [hlen], ?_, ?_, hsuf.trans (List.suffix_append U M), ?_, ?_⟩
    · exact List.forall_mem_cons.mpr ⟨had, hT⟩
    · exact ((chain_append U M).trans ((Similar.refl _).box hsim)).trans (box_assoc _ _ _).symm
    · rw [chain, mean_box, Nat.cast_succ]
      linarith
    · rw [chain, mean_box, Nat.cast_succ]
      linarith

/-- Extract a prescribed positive number of groups. The unused suffix is
strictly shorter, even if some of the input factors have mean zero. -/
theorem groups (hR : 0 ≤ R) (hn : 0 < n) (hb : 0 < b) (hRb : R ≤ (b : ℝ))
    (hL : ∀ A ∈ L, A.mean ≤ R)
    (he : ∀ U, U.Sublist L → (b : ℝ) ≤ (chain U).mean → energy U ≤ R * (chain U).mean)
    (h : (n : ℝ) * (b + R) ≤ (chain L).mean) :
    ∃ T S : List Factor, T.length = n ∧ (∀ A ∈ T, A.admissible b) ∧
      (chain L).Similar ((chain T).box (chain S)) ∧ S.length < L.length ∧ S.IsSuffix L ∧
      (n : ℝ) * b ≤ (chain T).mean ∧ (chain T).mean ≤ (n : ℝ) * (b + R) ∧
      (chain L).mean = (chain T).mean + (chain S).mean := by
  obtain ⟨T,S,hlen,hT,hsim,hsuf,hlo,hhi⟩ := take_groups_aux hR hb hRb hL he h
  have hm := hsim.mean.trans (mean_box _ _)
  refine ⟨T,S,hlen,hT,hsim,?_,hsuf,hlo,hhi,hm⟩
  by_contra! hlen'
  rw [hsuf.eq_of_length_le hlen'] at hm
  have hpos : 0 < (n : ℝ) * b := by positivity
  linarith

/-- Under a global second-moment bound, Cauchy–Schwarz bounds each
individual mean. Once a group has reached the threshold `b ≥ R`, its
energy is at most `R² ≤ R * (chain U).mean`. -/
theorem groups_of_energy (hR : 1 ≤ R) (hn : 0 < n) (hb : 0 < b)
    (hRb : R ≤ (b : ℝ)) (he : energy L ≤ R ^ 2)
    (h : (n : ℝ) * (b + R) ≤ (chain L).mean) :
    ∃ T S : List Factor, T.length = n ∧ (∀ A ∈ T, A.admissible b) ∧
      (chain L).Similar ((chain T).box (chain S)) ∧ S.length < L.length ∧
      energy S ≤ R ^ 2 ∧ S.IsSuffix L ∧
      (n : ℝ) * b ≤ (chain T).mean ∧ (chain T).mean ≤ (n : ℝ) * (b + R) ∧
      (chain L).mean = (chain T).mean + (chain S).mean := by
  have h0 : 0 ≤ R := zero_le_one.trans hR
  have hL (A) (hA : A ∈ L) : A.mean ≤ R :=
    le_of_sq_le_sq (A.mean_sq_le_second.trans ((second_le_energy hA).trans he)) h0
  have hU (U : List Factor) (hU : U.Sublist L) (hμ : (b : ℝ) ≤ (chain U).mean) :
      energy U ≤ R * (chain U).mean := by
    refine ((energy_sublist hU).trans he).trans ?_
    rw [sq]
    exact mul_le_mul_of_nonneg_left (hRb.trans hμ) h0
  obtain ⟨T,S,hlen,hT,hsim,hs,hsuf,hm⟩ := groups h0 hn hb hRb hL hU h
  exact ⟨T,S,hlen,hT,hsim,hs,(energy_sublist hsuf.sublist).trans he,hsuf,hm⟩

/-- Bounded degrees give the same grouping with overshoot `D`, regardless
of the energy of the entire product. All remaining degrees are still bounded. -/
theorem groups_of_deg_le {D : ℝ} (hD : 1 ≤ D) (hn : 0 < n) (hb : 0 < b)
    (hDb : D ≤ (b : ℝ)) (hd : ∀ A ∈ L, ∀ x, A.deg x ≤ D)
    (h : (n : ℝ) * (b + D) ≤ (chain L).mean) :
    ∃ T S : List Factor, T.length = n ∧ (∀ A ∈ T, A.admissible b) ∧
      (chain L).Similar ((chain T).box (chain S)) ∧ S.length < L.length ∧
      (∀ A ∈ S, ∀ x, A.deg x ≤ D) ∧ S.IsSuffix L ∧
      (n : ℝ) * b ≤ (chain T).mean ∧ (chain T).mean ≤ (n : ℝ) * (b + D) ∧
      (chain L).mean = (chain T).mean + (chain S).mean := by
  have hL (A) (hA : A ∈ L) : A.mean ≤ D := mean_le_of_deg_le (hd A hA)
  have hU (U : List Factor) (hU : U.Sublist L) (_ : (b : ℝ) ≤ (chain U).mean) :
      energy U ≤ D * (chain U).mean :=
    energy_le_of_deg_le fun A hA => hd A (hU.subset hA)
  obtain ⟨T,S,hlen,hT,hsim,hs,hsuf,hm⟩ := groups (zero_le_one.trans hD) hn hb hDb hL hU h
  exact ⟨T,S,hlen,hT,hsim,hs,fun A hA => hd A (hsuf.sublist.subset hA),hsuf,hm⟩

end ACPD.Mixed.Factor
