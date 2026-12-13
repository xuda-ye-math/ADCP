import Mixed

/-!
Independent semantics for finite Cartesian products. The specification through
`momentValues` uses only Mathlib objects, with no ADCP definitions.
-/

noncomputable section
namespace ADCPMixedProbe
open Finset Filter
open scoped Classical BigOperators Topology

/-- A row can have a different finite index type and different finite
nonempty alphabets in each coordinate. There are no graph restrictions. -/
structure Row where
  I : Type
  [fi : Fintype I]
  V : I → Type
  [fv : ∀ i, Fintype (V i)]
  [nv : ∀ i, Nonempty (V i)]
  G : ∀ i, SimpleGraph (V i)

attribute [instance] Row.fi Row.fv Row.nv

def degree {X : Type} (G : SimpleGraph X) (x : X) : ℝ :=
  (G.neighborSet x).ncard

/-- The union of the ordinary open neighborhoods, allowing adjacent
centers to lie in the union. -/
def gain {X : Type} [Fintype X] (G : SimpleGraph X) (r : ℝ) (S : Set X) : ℝ :=
  (({x | ∃ y ∈ S, G.Adj y x}.ncard : ℝ) - r * S.ncard) / (Fintype.card X : ℝ)

namespace Row
variable (P : Row)

abbrev Word := ∀ i, P.V i

/-- Exactly one letter differs, and every changed pair is an edge. -/
def adjacent (x y : P.Word) : Prop :=
  (∃! i, x i ≠ y i) ∧ ∀ j, x j ≠ y j → (P.G j).Adj (x j) (y j)

/-- Members cover themselves. Only words outside the set need a neighbor. -/
def dominates (S : Finset P.Word) : Prop :=
  ∀ x, x ∉ S → ∃ y ∈ S, P.adjacent x y

def candidates : Finset (Finset P.Word) := univ.filter P.dominates

theorem candidates_ne : P.candidates.Nonempty :=
  ⟨univ, mem_filter.mpr ⟨mem_univ _, fun x hx => (hx (mem_univ x)).elim⟩⟩

def gamma : ℕ := P.candidates.inf' P.candidates_ne Finset.card

theorem gamma_is_min :
    IsLeast {k : ℕ | ∃ S : Finset P.Word, P.dominates S ∧ S.card = k} P.gamma := by
  obtain ⟨S,hS,h⟩ := exists_mem_eq_inf' P.candidates_ne Finset.card
  refine ⟨⟨S,(mem_filter.mp hS).2,h.symm⟩, ?_⟩
  rintro k ⟨T,hT,rfl⟩
  exact inf'_le Finset.card (show T ∈ P.candidates from mem_filter.mpr ⟨mem_univ _,hT⟩)

/-- Total mean via twice the edge counts, with each divisor specific to its factor. -/
def mu : ℝ := ∑ i, 2 * ((P.G i).edgeSet.ncard : ℝ) / Fintype.card (P.V i)

def Q : ℝ := ∑ i, (∑ x, (degree (P.G i) x)^2) / (Fintype.card (P.V i) : ℝ)

def rho : ℝ := (1 + P.mu) * P.gamma / (Fintype.card P.Word : ℝ)

def cap (D : ℝ) : Prop := ∀ i x, degree (P.G i) x ≤ D

def excess (r : ℝ) : ℝ := ∑ i, sSup (Set.range (gain (P.G i) r))

end Row

def capValues (m D : ℝ) : Set ℝ :=
  {d | ∃ P : Row, P.mu = m ∧ P.cap D ∧ P.rho = d}

def momentValues (m R : ℝ) : Set ℝ :=
  {d | ∃ P : Row, P.mu = m ∧ P.Q ≤ R * m ∧ P.rho = d}

open ADCP ADCP.Mixed ADCP.Mixed.Factor

theorem degree_eq (A : Factor) (x : A.V) : A.deg x = degree A.G x := by
  have e : (↑(A.neighbors x) : Set A.V) = A.G.neighborSet x := by
    ext y
    simp [neighbors]
  rw [degree, ← e, Set.ncard_coe_finset]
  rfl

theorem second_eq (A : Factor) :
    A.second = (∑ x, (degree A.G x)^2) / (Fintype.card A.V : ℝ) := by
  simp only [second, Fintype.expect_eq_sum_div_card, degree_eq]

theorem surplus_eq (A : Factor) (r : ℝ) :
    A.surplus r = sSup (Set.range (gain A.G r)) := by
  have g (S : Finset A.V) : gain A.G r S =
      ((A.openSet S).card - r * S.card) / (Fintype.card A.V : ℝ) := by
    have e : {x | ∃ y ∈ (S : Set A.V), A.G.Adj y x} = (↑(A.openSet S) : Set A.V) := by
      ext x
      simp only [Set.mem_ofPred_eq, mem_coe, mem_openSet]
      exact exists_congr fun y => and_congr_right fun _ => A.G.adj_comm y x
    rw [gain, e, Set.ncard_coe_finset, Set.ncard_coe_finset]
  obtain ⟨S,hS⟩ := A.surplus_spec r
  symm
  apply IsGreatest.csSup_eq
  refine ⟨⟨S,(g S).trans hS⟩, ?_⟩
  rintro _ ⟨T,rfl⟩
  simpa only [← g, Set.coe_toFinset] using A.le_surplus r T.toFinset

namespace Row
variable (P : Row)

def factors (i : P.I) := ofGraph (P.G i)
def asList := familyList P.factors

theorem adjacent_iff (x y : P.Word) :
    P.adjacent x y ↔ (bundle P.factors).G.Adj x y := by
  constructor
  · rintro ⟨⟨i, hi, h⟩, ha⟩
    exact ⟨i, ha i hi, fun j hj => by_contra fun hne => hj (h j hne)⟩
  · rintro ⟨i,hi,h⟩
    have unique (j) (hj : x j ≠ y j) : j = i := by_contra fun hn => hj (h j hn)
    refine ⟨⟨i,hi.ne,unique⟩,fun j hj => ?_⟩
    rw [unique j hj]
    exact hi

theorem dominates_iff (S : Finset P.Word) :
    P.dominates S ↔ IsDominatingSet (bundle P.factors).G S := by
  refine Iff.trans ?_ (isDominatingSet_iff (G := (bundle P.factors).G) (S := S)).symm
  constructor
  · intro h x
    by_cases hx : x ∈ S
    · exact ⟨x,hx,Or.inl rfl⟩
    obtain ⟨y,hy,ha⟩ := h x hx
    exact ⟨y,hy,Or.inr ((P.adjacent_iff x y).mp ha)⟩
  · intro h x hx
    obtain ⟨y,hy,he|ha⟩ := h x
    · exact (hx (he.symm ▸ hy)).elim
    · exact ⟨y,hy,(P.adjacent_iff x y).mpr ha⟩

theorem gamma_eq : P.gamma = dominationNumber (bundle P.factors).G := by
  obtain ⟨S,hS,hs⟩ := P.gamma_is_min.1
  obtain ⟨T,hT,ht⟩ := dominationNumber_spec (bundle P.factors).G
  exact le_antisymm (P.gamma_is_min.2 ⟨T,(P.dominates_iff T).mpr hT,ht⟩)
    ((dominationNumber_le ((P.dominates_iff S).mp hS)).trans_eq hs)

theorem sum_mean : (∑ i, (P.factors i).mean) = P.mu := by
  simp only [mean_eq_average]
  rfl

theorem bundle_mu : (bundle P.factors).mean = P.mu :=
  (mean_bundle _).trans P.sum_mean

theorem list_mu : (chain P.asList).mean = P.mu :=
  (bundle_familyList P.factors).mean.symm.trans P.bundle_mu

theorem sum_second : (∑ i, (P.factors i).second) = P.Q := by
  simp only [second_eq]
  rfl

theorem list_Q : energy P.asList = P.Q :=
  (sum_familyList P.factors second).trans P.sum_second

theorem bundle_rho : (bundle P.factors).density = P.rho := by
  rw [Factor.density, P.bundle_mu, frac, ← P.gamma_eq, ← mul_div_assoc]
  rfl

theorem list_rho : (chain P.asList).density = P.rho :=
  (bundle_familyList P.factors).density.symm.trans P.bundle_rho

theorem list_excess (r : ℝ) : totalSurplus P.asList r = P.excess r := by
  rw [totalSurplus, asList, sum_familyList]
  simp only [surplus_eq]
  rfl

theorem factor_cap (D : ℝ) : (∀ i x, (P.factors i).deg x ≤ D) ↔ P.cap D := by
  simp only [degree_eq]
  rfl

theorem list_cap (D : ℝ) : (∀ A ∈ P.asList, ∀ x, A.deg x ≤ D) ↔ P.cap D := by
  rw [← P.factor_cap]
  constructor
  · exact fun h i => h _ (mem_familyList.mpr ⟨i,rfl⟩)
  · intro h A hA
    obtain ⟨i,rfl⟩ := mem_familyList.mp hA
    exact h i

end Row

/-- All choices of index set, alphabets and graphs follow the same threshold. -/
theorem uniform_words (D ε : ℝ) (hD : 1 ≤ D) (he : 0 < ε) :
    ∃ M : ℝ, 0 < M ∧ ∀ P : Row, P.cap D → M ≤ P.mu → |P.rho - 1| < ε := by
  obtain ⟨M,hM,h⟩ := uniform_mixed_density D ε hD he
  refine ⟨M,hM,fun P hc hm => ?_⟩
  have hu := h P.I P.factors ((P.factor_cap D).mpr hc) (hm.trans_eq P.sum_mean.symm)
  rw [P.sum_mean, ← P.gamma_eq] at hu
  rw [Row.rho, Fintype.card_pi, Nat.cast_prod]
  exact hu

/-- A sequence of arbitrary finite products, with varying dimensions, alphabets
and graphs. Only quantities defined independently above occur in the statement. -/
theorem criterion_words (P : ℕ → Row)
    (hm : Tendsto (fun n => (P n).mu) atTop atTop)
    (hc : Tendsto (fun n => (P n).mu^2 / (P n).Q - Real.log (1+(P n).mu)) atTop atTop) :
    Tendsto (fun n => (P n).rho) atTop (𝓝 1) ↔
      ∀ δ : ℝ, 0 < δ →
        Tendsto (fun n => (P n).excess ((1+δ)*(1+(P n).mu))) atTop (𝓝 0) := by
  have h := surplus_criterion_energy (L := fun n => (P n).asList) (l := atTop)
    (by simpa only [Row.list_mu] using hm)
    (by simpa only [Row.list_mu, Row.list_Q] using hc)
  simpa only [Row.list_rho, Row.list_mu, Row.list_excess] using h

#print axioms uniform_words
#print axioms criterion_words

namespace Row
/-- Convert *any* finite factor list back to the independent indexed model. -/
def fromList (L : List Factor) : Row where
  I := Fin L.length
  V := fun i => (L.get i).V
  G := fun i => (L.get i).G

variable (L : List Factor)

theorem any_dec_fin {n : ℕ} (A : Fin n → Factor) (dec : DecidableEq (Fin n)) :
    (@bundle (Fin n) _ dec A).Similar (chain (List.ofFn A)) := by
  rw [Subsingleton.elim dec (inferInstance : DecidableEq (Fin n))]
  exact bundle_fin A

theorem fromList_similar : (bundle (fromList L).factors).Similar (chain L) := by
  have h := any_dec_fin L.get (Classical.typeDecidableEq _)
  rw [List.ofFn_get] at h
  exact h

theorem fromList_mu : (fromList L).mu = (chain L).mean :=
  (fromList L).bundle_mu.symm.trans (fromList_similar L).mean

theorem fromList_rho : (fromList L).rho = (chain L).density :=
  (fromList L).bundle_rho.symm.trans (fromList_similar L).density

theorem fromList_Q : (fromList L).Q = energy L := by
  rw [← sum_second]
  change (∑ i, (second ∘ L.get) i) = _
  rw [← List.sum_ofFn, ← List.map_ofFn, List.ofFn_get]
  rfl

theorem fromList_cap (D : ℝ) :
    (fromList L).cap D ↔ ∀ A ∈ L, ∀ x, A.deg x ≤ D := by
  rw [← factor_cap]
  change (∀ i : Fin L.length, ∀ x, (L.get i).deg x ≤ D) ↔ _
  constructor
  · intro h A hA
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hA
    exact h i
  · exact fun h i => h _ (List.get_mem _ _)

theorem mu_le_Q (P : Row) : P.mu ≤ P.Q := by
  rw [← P.list_mu, ← P.list_Q, ← sub_nonneg, ← expect_wordExcess]
  exact expect_nonneg fun x _ => wordExcess_nonneg _ x

theorem mu_nonneg (P : Row) : 0 ≤ P.mu :=
  (chain P.asList).mean_nonneg.trans_eq P.list_mu

theorem gap_le_mu (P : Row) : P.mu^2 / P.Q - Real.log (1+P.mu) ≤ P.mu := by
  have hm := P.mu_nonneg
  refine le_trans (sub_le_self _ (Real.log_nonneg (by linarith))) ?_
  rcases (hm.trans P.mu_le_Q).eq_or_lt with h | h
  · rw [← h, div_zero]
    exact hm
  rw [div_le_iff₀ h, sq]
  exact mul_le_mul_of_nonneg_left P.mu_le_Q hm

end Row

theorem gap_alone (P : ℕ → Row)
    (hc : Tendsto (fun n => (P n).mu^2 / (P n).Q - Real.log (1+(P n).mu)) atTop atTop) :
    Tendsto (fun n => (P n).rho) atTop (𝓝 1) ↔
      ∀ δ : ℝ, 0 < δ →
        Tendsto (fun n => (P n).excess ((1+δ)*(1+(P n).mu))) atTop (𝓝 0) :=
  criterion_words P (tendsto_atTop_mono (fun n => (P n).gap_le_mu) hc) hc

theorem capValues_eq (m D : ℝ) : capValues m D = capRange m D := by
  ext d
  constructor
  · rintro ⟨P,hm,hc,hd⟩
    exact ⟨P.asList,P.list_mu.trans hm,(P.list_cap D).mpr hc,P.list_rho.trans hd⟩
  · rintro ⟨L,hm,hc,hd⟩
    exact ⟨Row.fromList L,(Row.fromList_mu L).trans hm,(Row.fromList_cap L D).mpr hc,
      (Row.fromList_rho L).trans hd⟩

theorem momentValues_eq (m R : ℝ) : momentValues m R = momentRange m R := by
  ext d
  constructor
  · rintro ⟨P,hm,hq,hd⟩
    exact ⟨P.asList,P.list_mu.trans hm,P.list_Q.trans_le hq,P.list_rho.trans hd⟩
  · rintro ⟨L,hm,hq,hd⟩
    exact ⟨Row.fromList L,(Row.fromList_mu L).trans hm,(Row.fromList_Q L).trans_le hq,
      (Row.fromList_rho L).trans hd⟩

/-- Rational feasibility in both directions. -/
theorem rational_mu (A : Factor) : RationalRate A.mean := by
  rw [mean_eq_average, averageDegree]
  exact ⟨2 * A.G.edgeSet.ncard, Fintype.card A.V, Fintype.card_pos, by push_cast; rfl⟩

theorem cap_nonempty_iff (m D : ℝ) (hD : 1 ≤ D) :
    (capValues m D).Nonempty ↔ ∃ a b : ℕ, 0 < b ∧ m = (a : ℝ) / b := by
  rw [capValues_eq]
  exact ⟨by rintro ⟨_,L,rfl,_⟩; exact rational_mu (chain L), fun h => Envelope.cap_ne h hD⟩

theorem moment_nonempty_iff (m R : ℝ) (hR : 1 ≤ R) :
    (momentValues m R).Nonempty ↔ ∃ a b : ℕ, 0 < b ∧ m = (a : ℝ) / b := by
  rw [momentValues_eq]
  exact ⟨by rintro ⟨_,L,rfl,_⟩; exact rational_mu (chain L), fun h => Envelope.moment_ne h hR⟩

theorem upper_words (ε : ℝ) (he : 0 < ε) :
    ∃ T : ℝ, 1 ≤ T ∧ ∀ m : ℝ, T ≤ m → (∃ a b : ℕ, 0 < b ∧ m = (a : ℝ) / b) →
      ∀ R : ℝ, 1 ≤ R →
      (1-ε)*(1+(1+m)*Real.exp (-(m/R))) ≤ sSup (capValues m ⌊R⌋₊) ∧
      sSup (capValues m ⌊R⌋₊) ≤ sSup (momentValues m R) ∧
      sSup (momentValues m R) ≤ (1+ε)*(1+(1+m)*Real.exp (-(m/R))) := by
  simpa only [capValues_eq, momentValues_eq, RationalRate, upperModel] using uniform_suprema ε he

theorem lower_words (ε : ℝ) (he : 0 < ε) :
    ∃ T : ℝ, 1 ≤ T ∧ ∀ m : ℝ, T ≤ m → (∃ a b : ℕ, 0 < b ∧ m = (a : ℝ) / b) →
      ∀ s : ℝ, 0 ≤ s →
      (1-ε)*(if s ≤ 2 then 1-s/4 else 1/s) ≤ sInf (momentValues m (1+s)) ∧
      sInf (momentValues m (1+s)) ≤ (1+ε)*(if s ≤ 2 then 1-s/4 else 1/s) := by
  simpa only [momentValues_eq, RationalRate, lowerModel] using uniform_infimum ε he

#print axioms gap_alone
#print axioms cap_nonempty_iff
#print axioms moment_nonempty_iff
#print axioms upper_words
#print axioms lower_words

/-- Convert uniformity over a range of values into direct quantification over rows. -/
theorem uniform_rows (m : ℕ → ℝ) (c : ℕ → Row → Prop) :
    UniformLimit (fun n => {d | ∃ P : Row, P.mu = m n ∧ c n P ∧ P.rho = d}) atTop ↔
      ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ P : Row,
        P.mu = m n → c n P → |P.rho-1| < ε := by
  constructor
  · intro h ε he
    obtain ⟨N,hN⟩ := eventually_atTop.mp (h ε he)
    exact ⟨N,fun n hn P hm hc => hN n hn _ ⟨P,hm,hc,rfl⟩⟩
  · intro h ε he
    obtain ⟨N,hN⟩ := h ε he
    refine eventually_atTop.mpr ⟨N,?_⟩
    rintro n hn _ ⟨P,hm,hc,rfl⟩
    exact hN n hn P hm hc

theorem cap_threshold_words (m : ℕ → ℝ) (D : ℕ → ℕ) (hm : Tendsto m atTop atTop)
    (hq : ∀ᶠ n in atTop, ∃ a b : ℕ, 0 < b ∧ m n = (a : ℝ) / b)
    (hd : ∀ᶠ n in atTop, 1 ≤ D n) :
    (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ P : Row,
      P.mu = m n → P.cap (D n) → |P.rho-1| < ε) ↔
      Tendsto (fun n => m n / D n - Real.log (1+m n)) atTop atTop := by
  have h := cap_threshold m D hm hq hd
  simp only [← capValues_eq, capValues] at h
  exact (uniform_rows m (fun n P => P.cap (D n))).symm.trans h

theorem moment_threshold_words (m s : ℕ → ℝ) (hm : Tendsto m atTop atTop)
    (hq : ∀ᶠ n in atTop, ∃ a b : ℕ, 0 < b ∧ m n = (a : ℝ) / b)
    (hs : ∀ᶠ n in atTop, 0 ≤ s n) :
    (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ P : Row,
      P.mu = m n → P.Q ≤ (1+s n)*m n → |P.rho-1| < ε) ↔ Tendsto s atTop (𝓝 0) := by
  have h := moment_threshold m s hm hq hs
  simp only [← momentValues_eq, momentValues] at h
  exact (uniform_rows m (fun n P => P.Q ≤ (1+s n)*m n)).symm.trans h

def completeRow {I : Type} [Fintype I] (q : I → ℕ) (hq : ∀ i, 0 < q i) : Row where
  I := I
  V := fun i => Fin (q i)
  nv := fun i => Fin.pos_iff_nonempty.mp (hq i)
  G := fun _ => ⊤

theorem hamming_adj {I : Type} [Fintype I] (q : I → ℕ) (hq : ∀ i, 0 < q i)
    (x y : ∀ i, Fin (q i)) :
    (completeRow q hq).adjacent x y ↔ ∃! i, x i ≠ y i :=
  ⟨fun h => h.1,fun h => ⟨h,fun _ hi => hi⟩⟩

theorem hamming_words (ε : ℝ) (he : 0 < ε) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (I : Type) [Fintype I] (q : I → ℕ) (hq : ∀ i, 0 < q i),
      (∀ i, K * ((q i : ℝ) - 1) ≤ ∑ j, ((q j : ℝ) - 1)) →
      |(1 + ∑ i, ((q i : ℝ) - 1)) * (completeRow q hq).gamma /
        (∏ i, (q i : ℝ)) - 1| < ε := by
  obtain ⟨K,hK,h⟩ := uniform_mixed_hamming_density ε he
  refine ⟨K,hK,?_⟩
  intro I fI q hq hs
  rw [Row.gamma_eq]
  exact h I q hq hs

#print axioms cap_threshold_words
#print axioms moment_threshold_words
#print axioms hamming_adj
#print axioms hamming_words
#print axioms ADCP.Mixed.fixed_power
#print axioms ADCP.Mixed.uniform_grid_density
#print axioms ADCP.Mixed.uniform_hamming_density
#print axioms ADCP.Mixed.varying_mixed_hamming_density
#print axioms ADCP.Mixed.uniform_mixed_density
#print axioms ADCP.Mixed.cap_supremum
#print axioms ADCP.Mixed.cap_threshold
#print axioms ADCP.Mixed.moment_supremum
#print axioms ADCP.Mixed.moment_infimum
#print axioms ADCP.Mixed.moment_threshold
#print axioms ADCP.Mixed.surplus_criterion_energy

end ADCPMixedProbe
