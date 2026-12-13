import Covering.Basic
import Power.Foundation.Product

/-!
# Unit balls and domination

The equality with a graph domination number is a theorem about the
metric definition of the code. The counting bound holds at every length.
-/

noncomputable section
namespace ACPD.Codes
open Finset
open scoped Classical BigOperators

theorem one_difference {I : Type*} [Fintype I] {A : I → Type*} [∀ i, DecidableEq (A i)]
    (x y : ∀ i, A i) :
    hammingDist x y = 1 ↔ ∃ i, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j := by
  rw [hammingDist,card_eq_one]
  constructor
  · rintro ⟨i,h⟩
    have he (j) : x j ≠ y j ↔ j = i := by
      simpa only [mem_filter,mem_univ,true_and,mem_singleton] using
        (show j ∈ univ.filter (fun j => x j ≠ y j) ↔ j ∈ ({i} : Finset I) by rw [h])
    exact ⟨i,(he i).mpr rfl,fun j hj => not_not.mp (mt (he j).mp hj)⟩
  · rintro ⟨i,hi,hj⟩
    refine ⟨i,?_⟩
    ext j
    simp only [mem_filter,mem_univ,true_and,mem_singleton]
    exact ⟨fun h => by_contra fun hn => h (hj j hn), fun h => h.symm ▸ hi⟩

variable {A : Type} [DecidableEq A] {n : ℕ}

theorem within_one (x y : Fin n → A) :
    hammingDist x y ≤ 1 ↔ x = y ∨ Power.Adj (⊤ : SimpleGraph A) x y := by
  change _ ↔ x = y ∨ ∃ i, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  rw [← one_difference, ← hammingDist_eq_zero]
  omega

theorem covers_iff (C : Finset (Fin n → A)) :
    Covers C 1 ↔ IsDominatingSet (Power.graph ⊤ n) C := by
  simp only [Covers, within_one,isDominatingSet_iff,Power.graph]

theorem K_one_eq_dominationNumber (q n : ℕ) :
    K q n 1 = dominationNumber (boxPower (⊤ : SimpleGraph (Fin q)) n) := by
  rw [Power.dominationNumber_boxPower,Power.gamma,dominationNumber,K,minimum]
  simp_rw [covers_iff]

variable [Fintype A]

def unitBall (x : Fin n → A) := univ.filter fun y => hammingDist x y ≤ 1

theorem card_unitBall (x : Fin n → A) :
    (unitBall x).card = 1 + n*(Fintype.card A - 1) := by
  let G := (⊤ : SimpleGraph A)
  have he : unitBall x = insert x (univ.filter (Power.Adj G x)) := by
    ext y
    simp only [unitBall,mem_filter,mem_univ,true_and,mem_insert,within_one]
    rw [eq_comm]
  have hn : x ∉ univ.filter (Power.Adj G x) := by
    intro h
    obtain ⟨i,hi,_⟩ := (mem_filter.mp h).2
    exact hi.ne rfl
  have hd (i : Fin n) [Fintype (G.neighborSet (x i))] : G.degree (x i) = Fintype.card A - 1 := by
    have h : G.neighborFinset (x i) = univ.erase (x i) := by
      ext y
      simp [G, SimpleGraph.top_adj, ne_comm]
    rw [← SimpleGraph.card_neighborFinset_eq_degree, h, card_erase_of_mem (mem_univ _),card_univ]
  rw [he,card_insert_of_notMem hn,Power.card_neighbors]
  rw [Nat.add_comm _ 1]
  congr 1
  simp [hd]

/-- Counting balls uses no disjointness assumption. -/
theorem Covers.sphere_bound {C : Finset (Fin n → A)} (hC : Covers C 1) :
    (Fintype.card A)^n ≤ (1 + n*(Fintype.card A - 1))*C.card := by
  have h : C.biUnion unitBall = univ := by
    apply eq_univ_of_forall
    intro x
    obtain ⟨y,hy,hd⟩ := hC x
    exact mem_biUnion.mpr ⟨y,hy,mem_filter.mpr ⟨mem_univ _,(hammingDist_comm y x).trans_le hd⟩⟩
  have he := card_biUnion_le (s := C) (t := unitBall)
  rw [h, card_univ, Fintype.card_fun, Fintype.card_fin] at he
  refine he.trans_eq ?_
  simp only [card_unitBall, sum_const, smul_eq_mul, mul_comm]

theorem sphere_covering_bound (q n : ℕ) :
    q^n ≤ (1 + n*(q-1))*K q n 1 := by
  obtain ⟨C,hc,he⟩ := minimum_spec (Fin q) n 1
  simpa only [he,K,Fintype.card_fin] using hc.sphere_bound

end ACPD.Codes
