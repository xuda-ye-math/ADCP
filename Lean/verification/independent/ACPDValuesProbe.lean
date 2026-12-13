import Supplement

/-!
# Interpreting the density examples in a direct word model

The definitions down to `rho` do not use project-specific objects. The
conditions on the base graph use Mathlib's notions of a tree and a
connected graph. Errors in the last two results are absolute.
-/

noncomputable section
namespace ACPDValuesProbe
open Finset Filter
open scoped Classical Topology

variable {V : Type} {n : ℕ}

def step (G : SimpleGraph V) (x y : Fin n → V) : Prop :=
  (∃! i, x i ≠ y i) ∧ ∀ i, x i ≠ y i → G.Adj (x i) (y i)

def covers (G : SimpleGraph V) (S : Finset (Fin n → V)) : Prop :=
  ∀ x, x ∉ S → ∃ y ∈ S, step G x y

def lengths (G : SimpleGraph V) (n : ℕ) : Set ℕ :=
  {k | ∃ S : Finset (Fin n → V), covers G S ∧ S.card = k}

variable [Fintype V]

theorem possible (G : SimpleGraph V) (n : ℕ) : ∃ k, k ∈ lengths G n :=
  ⟨_,univ,fun x hx => (hx (mem_univ x)).elim,rfl⟩

def gamma (G : SimpleGraph V) (n : ℕ) : ℕ := Nat.find (possible G n)

theorem minimum (G : SimpleGraph V) (n : ℕ) : IsLeast (lengths G n) (gamma G n) :=
  ⟨Nat.find_spec (possible G n),fun _ hk => Nat.find_min' (possible G n) hk⟩

def rho (G : SimpleGraph V) (n : ℕ) : ℝ :=
  (1 + n * (2*G.edgeSet.ncard / (Fintype.card V:ℝ))) * gamma G n /
    (Fintype.card (Fin n → V):ℝ)

open ACPD ACPD.Mixed

omit [Fintype V] in
theorem step_iff (G : SimpleGraph V) (x y : Fin n → V) :
    step G x y ↔ (Power.graph G n).Adj x y := by
  constructor
  · rintro ⟨⟨i, hi, he⟩, h⟩
    exact ⟨i,h _ hi,fun j hj => by_contra fun hn => hj (he j hn)⟩
  · rintro ⟨i, h, he⟩
    refine ⟨⟨i,h.ne,fun j hj => by_contra fun hn => hj (he j hn)⟩,?_⟩
    intro j hj
    have : j = i := by_contra fun hn => hj (he j hn)
    exact this.symm ▸ h

omit [Fintype V] in
theorem feasible_iff (G : SimpleGraph V) (S : Finset (Fin n → V)) :
    covers G S ↔ IsDominatingSet (Power.graph G n) S := by
  rw [isDominatingSet_iff]
  constructor
  · intro h x
    by_cases hx : x ∈ S
    · exact ⟨x,hx,.inl rfl⟩
    obtain ⟨y,hy,hs⟩ := h x hx
    exact ⟨y,hy,.inr ((step_iff _ _ _).mp hs)⟩
  · intro h x hx
    obtain ⟨y,hy,rfl|hs⟩ := h x
    · exact (hx hy).elim
    exact ⟨y,hy,(step_iff _ _ _).mpr hs⟩

theorem gamma_eq (G : SimpleGraph V) (n : ℕ) :
    gamma G n = dominationNumber (boxPower G n) := by
  rw [Power.dominationNumber_boxPower,Power.gamma]
  apply le_antisymm
  · obtain ⟨S,hS,hs⟩ := dominationNumber_spec (Power.graph G n)
    exact (minimum G n).2 ⟨S,(feasible_iff _ _).mpr hS,hs⟩
  · obtain ⟨S,hS,hs⟩ := (minimum G n).1
    exact (dominationNumber_le ((feasible_iff _ _).mp hS)).trans_eq hs

theorem rho_eq (G : SimpleGraph V) (n : ℕ) :
    rho G n = normalizedDominationDensity G n := by
  simp only [rho, gamma_eq, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow,
    normalizedDominationDensity, averageDegree]

theorem strict {n : ℕ} (hn : 3 ≤ n) :
    gamma (⊤ : SimpleGraph (Fin 2)) n < gamma (⊤ : SimpleGraph (Fin 2)) (n+1) := by
  simp only [gamma_eq]
  exact strict_cube _ hn

theorem bridge_limit (m : ℕ → ℕ) (hm : Tendsto m atTop atTop) (c : ℝ) :
    Tendsto (fun n => rho (Bridge.joined (m n)) n) atTop (𝓝 (1+c)) ↔
      Tendsto (fun n => (m n:ℝ)/2^n) atTop (𝓝 (4*c)) := by
  simp only [rho_eq]
  exact Bridge.finite_iff hm c

theorem values (ε : ℝ) (he : 0 < ε) :
    ∃ N : ℕ, 2 ≤ N ∧ ∀ n, N ≤ n → ∀ r : ℝ, 0 ≤ r →
      ∃ (W : Type) (_ : Fintype W) (G : SimpleGraph W),
        G.Connected ∧ n ≤ Fintype.card W ∧ (r ≤ 1 → G.IsTree) ∧ |rho G n - r| < ε := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (uniform_connected_values he)
  refine ⟨max 2 N,le_max_left _ _,fun n hn r hr => ?_⟩
  obtain ⟨A,hc,hs,ht,hd⟩ := hN n (le_trans (le_max_right _ _) hn) r hr
  exact ⟨A.V,inferInstance,A.G,hc,(le_max_right _ _).trans hs,ht,by rwa [rho_eq]⟩

theorem any_sequence (r : ℕ → ℝ) (hr : ∀ n, 0 ≤ r n) :
    ∃ (W : ℕ → Type) (_ : ∀ n, Fintype (W n)) (G : ∀ n, SimpleGraph (W n)),
      (∀ n, (G n).Connected ∧ max 2 n ≤ Fintype.card (W n) ∧ (r n ≤ 1 → (G n).IsTree)) ∧
      Tendsto (fun n => rho (G n) n - r n) atTop (𝓝 0) := by
  obtain ⟨A,hg,h⟩ := prescribed_connected_values r hr
  refine ⟨fun n => (A n).V,fun n => inferInstanceAs (Fintype (A n).V),fun n => (A n).G,hg,?_⟩
  simp only [rho_eq]
  exact h

/-- Runs over undirected edges, including equal endpoint degrees. -/
def pairs (G : SimpleGraph V) (i j : ℕ) :=
  {e : Sym2 V | e ∈ G.edgeSet ∧ e.map (fun x => G.degree x) = s(i,j)}.ncard

/-- The threshold test at all nonnegative integers specifies the largest
neighbor degree, taking zero for the empty neighborhood. -/
theorem threshold (G : SimpleGraph V) (x : V) (k : ℕ) :
    (∃ y, G.Adj x y ∧ k < G.degree y) ↔ k < largestNeighbor G x := by
  simp only [largestNeighbor,Finset.lt_sup_iff,SimpleGraph.mem_neighborFinset]

theorem separation {a c : ℝ} (h : 1 < a) (h' : a < 2) (hc : 0 < c) :
    ∃ (W : ℕ → Type) (_ : ∀ n, Fintype (W n)) (G H : ∀ n, SimpleGraph (W n)),
      (∀ n, (G n).Connected ∧ (H n).Connected ∧
        (∀ x, (G n).degree x = (H n).degree x) ∧
        (∀ i j, pairs (G n) i j = pairs (H n) i j) ∧
        ∀ x k, (∃ y, (G n).Adj x y ∧ k < (G n).degree y) ↔
          (∃ y, (H n).Adj x y ∧ k < (H n).degree y)) ∧
      Tendsto (fun n => rho (G n) n) atTop (𝓝 1) ∧
      Tendsto (fun n => rho (H n) n) atTop (𝓝 (Real.exp (-c) + (1-Real.exp (-c))/a)) ∧
      Real.exp (-c) + (1-Real.exp (-c))/a < 1 := by
  obtain ⟨hg,h₁,h₂,hl⟩ := equal_degree_data h h' hc
  refine ⟨Paired.Sizes.vertices a c, fun n => inferInstanceAs (Fintype (Paired.Sizes.vertices a c n)),
    Paired.Sizes.graphs a c false, Paired.Sizes.graphs a c true, ?_, ?_, ?_, hl⟩
  · intro n
    obtain ⟨hG,hH,he⟩ := hg n
    refine ⟨hG,hH,he.degrees,he.endpoints,fun x k => ?_⟩
    rw [threshold, threshold, he.largest]
  · simp only [rho_eq]
    exact h₁
  · simp only [rho_eq]
    exact h₂

#print axioms minimum
#print axioms gamma_eq
#print axioms rho_eq
#print axioms strict
#print axioms bridge_limit
#print axioms values
#print axioms any_sequence
#print axioms separation

end ACPDValuesProbe
