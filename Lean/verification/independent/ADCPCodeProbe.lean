import Covering.Examples

/-!
# A set-theoretic test of the covering-code theorem

A code is a set of words. A word is covered if all disagreements with
a codeword occur at the same position. The minimum uses Nat.find over
set cardinalities. No graph or metric is needed to formulate the test.
-/

noncomputable section
namespace ADCPCodeProbe
open Filter
open scoped Classical Topology

variable {q n : ℕ}

def close (x y : Fin n → Fin q) : Prop :=
  ∀ i, x i ≠ y i → ∀ j, x j ≠ y j → i = j

def possible (q n k : ℕ) : Prop :=
  ∃ S : Set (Fin n → Fin q), (∀ x, ∃ y ∈ S, close x y) ∧ S.ncard = k

theorem exists_cover (q n : ℕ) : ∃ k, possible q n k :=
  ⟨_,Set.univ,fun x => ⟨x,Set.mem_univ _,fun _ hi => (hi rfl).elim⟩,rfl⟩

def least (q n : ℕ) := Nat.find (exists_cover q n)

theorem minimum (q n : ℕ) : IsLeast {k | possible q n k} (least q n) :=
  ⟨Nat.find_spec (exists_cover q n),fun _ hk => Nat.find_min' (exists_cover q n) hk⟩

theorem at_most_one (x y : Fin n → Fin q) : close x y ↔ hammingDist x y ≤ 1 := by
  simp only [hammingDist,Finset.card_le_one,Finset.mem_filter,Finset.mem_univ,true_and,close]

theorem least_eq (q n : ℕ) : least q n = ADCP.Codes.K q n 1 := by
  have hs := minimum q n
  have ht := ADCP.Codes.K_spec q n 1
  apply le_antisymm
  · obtain ⟨C,hC,hc⟩ := ht.1
    refine hs.2 ⟨(C : Set _),?_,(Set.ncard_coe_finset C).trans hc⟩
    simpa only [at_most_one,Finset.mem_coe] using hC
  · obtain ⟨S,hS,hs'⟩ := hs.1
    refine ht.2 ⟨S.toFinite.toFinset,?_,(Set.ncard_eq_toFinset_card S).symm.trans hs'⟩
    simpa only [at_most_one,Set.Finite.mem_toFinset] using hS

theorem short_word (hq : 0 < q) (hn : n ≤ 1) : least q n = 1 := by
  let z : Fin n → Fin q := fun _ => ⟨0,hq⟩
  have hs := minimum q n
  apply le_antisymm
  · refine hs.2 ⟨{z},fun _ => ⟨z,rfl,fun i _ j _ => ?_⟩,Set.ncard_singleton z⟩
    exact Fin.ext (by omega)
  · obtain ⟨S,hS,hs'⟩ := hs.1
    obtain ⟨w,hw,_⟩ := hS z
    rw [← hs']
    exact (Set.ncard_pos S.toFinite).mpr ⟨w,hw⟩

/-- On a square board the minimum is exactly the side length.
If there are fewer centers, an empty row meets an empty column. -/
theorem square (q : ℕ) : least q 2 = q := by
  have hs := minimum q 2
  apply le_antisymm
  · let f : Fin q → Fin 2 → Fin q := fun a _ => a
    have hi : Function.Injective f := fun _ _ h => congrFun h 0
    refine hs.2 ⟨Set.range f,?_,by simp [Set.ncard_range_of_injective hi]⟩
    intro x
    refine ⟨f (x 0),⟨_,rfl⟩,?_⟩
    intro i hi' j hj'
    have h₀ : i ≠ 0 := by rintro rfl; exact hi' rfl
    have h₁ : j ≠ 0 := by rintro rfl; exact hj' rfl
    exact Fin.ext (by omega)
  · obtain ⟨S,hS,hs'⟩ := hs.1
    by_contra! h
    have missing (i : Fin 2) : ∃ a : Fin q, ∀ y ∈ S, a ≠ y i := by
      by_contra! hall
      let g : (Fin 2 → Fin q) → Fin q := fun y => y i
      have hu : Set.univ ⊆ g '' S := by
        intro a _
        obtain ⟨y,hy,he⟩ := hall a
        exact ⟨y,hy,he.symm⟩
      have hh : (Set.univ : Set (Fin q)).ncard ≤ S.ncard :=
        (Set.ncard_le_ncard hu).trans (Set.ncard_image_le S.toFinite)
      rw [hs', Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin] at hh
      omega
    choose x hx using missing
    obtain ⟨y,hy,hd⟩ := hS x
    exact zero_ne_one (hd 0 (hx 0 y hy) 1 (hx 1 y hy))

theorem uniform (ε : ℝ) (he : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ q : ℕ, 2 ≤ q →
      |(1+(n:ℝ)*((q:ℝ)-1)) * least q n / (q:ℝ)^n - 1| < ε := by
  simp only [least_eq]
  exact ADCP.Codes.radius_one_uniform ε he

theorem non_prime_power (q : ℕ) (hq : 2 ≤ q) :
    ¬ IsPrimePow q →
    Tendsto (fun n : ℕ => (1+(n:ℝ)*((q:ℝ)-1)) * least q n / (q:ℝ)^n)
      atTop (𝓝 1) := by
  intro _
  simp only [least_eq]
  exact ADCP.Codes.radius_one_limit q hq

#print axioms minimum
#print axioms at_most_one
#print axioms least_eq
#print axioms short_word
#print axioms square
#print axioms uniform
#print axioms non_prime_power

end ADCPCodeProbe
