import ADCP.Foundation.Graph
import ADCP.P3.Path

/-!
# Domination in Cartesian powers of the three-vertex path

The Cartesian power is a recursive box product of simple graphs. Splitting off
the first letter identifies the word model with this power. Domination is
defined independently by covering the vertex set with closed neighborhoods.
-/

noncomputable section
namespace ADCP

/-- The Cartesian power of the path on three vertices. -/
abbrev pathPower := boxPower (SimpleGraph.pathGraph 3)

theorem card_pathGraph_three_vertices : Fintype.card (Fin 3) = 3 :=
  Fintype.card_fin 3

theorem pathGraph_three_edges :
    (SimpleGraph.pathGraph 3).edgeSet = {s(0, 1), s(1, 2)} := by
  ext e
  induction e using Sym2.ind with
  | _ x y =>
    rw [SimpleGraph.mem_edgeSet, SimpleGraph.pathGraph_adj]
    fin_cases x <;> fin_cases y <;> decide

theorem ncard_pathGraph_three_edges : (SimpleGraph.pathGraph 3).edgeSet.ncard = 2 := by
  rw [pathGraph_three_edges, Set.ncard_pair (by decide)]

theorem pathGraph_three_adj (x y : Fin 3) :
    (SimpleGraph.pathGraph 3).Adj x y ↔ (x = 1 ↔ y ≠ 1) := by
  rw [SimpleGraph.pathGraph_adj]
  omega

/-- The graph whose adjacency is the single-coordinate relation of `ADCP.P3.Path`. -/
def wordGraph (n : ℕ) : SimpleGraph (Word n) where
  Adj := Adj
  symm.symm x y := by
    rintro ⟨i, hi, heq⟩
    exact ⟨i, (pathGraph_three_adj _ _).mp ((pathGraph_three_adj _ _).mpr hi).symm,
      fun j hj => (heq j hj).symm⟩
  loopless.irrefl x := by
    rintro ⟨i, hi, _⟩
    exact ((pathGraph_three_adj _ _).mpr hi).ne rfl

/-- Read a word as a nested pair, starting with its first letter. -/
def wordEquiv : (n : ℕ) → Word n ≃ BoxVertex (Fin 3) n
  | 0 => Equiv.ofUnique (Word 0) Unit
  | n + 1 => (Fin.consEquiv (fun _ : Fin (n + 1) => Fin 3)).symm.trans
      (Equiv.prodCongr (Equiv.refl _) (wordEquiv n))

private theorem adj_succ_iff {n : ℕ} (x y : Word (n + 1)) :
    Adj x y ↔
      (SimpleGraph.pathGraph 3).Adj (x 0) (y 0) ∧ Fin.tail x = Fin.tail y ∨
      Adj (Fin.tail x) (Fin.tail y) ∧ x 0 = y 0 := by
  rw [pathGraph_three_adj]
  constructor
  · rintro ⟨i, hi, heq⟩
    cases i using Fin.cases with
    | zero => exact Or.inl ⟨hi, funext fun j => heq _ j.succ_ne_zero⟩
    | succ i =>
      exact Or.inr ⟨⟨i, hi, fun j hj => heq _ (mt Fin.succ_inj.mp hj)⟩,
        heq 0 i.succ_ne_zero.symm⟩
  · rintro (⟨h, heq⟩ | ⟨⟨i, hi, heq⟩, h⟩)
    · refine ⟨0, h, ?_⟩
      exact Fin.forall_fin_succ.mpr ⟨fun hn => (hn rfl).elim, fun j _ => congrFun heq j⟩
    · refine ⟨i.succ, hi, ?_⟩
      exact Fin.forall_fin_succ.mpr ⟨fun _ => h, fun j hj => heq j (mt Fin.succ_inj.mpr hj)⟩

theorem pathPower_adj_iff (n : ℕ) (x y : Word n) :
    (pathPower n).Adj (wordEquiv n x) (wordEquiv n y) ↔ Adj x y := by
  induction n with
  | zero => simp [pathPower, boxPower, Adj]
  | succ n ih =>
    change (SimpleGraph.pathGraph 3 □ pathPower n).Adj
      (x 0, wordEquiv n (Fin.tail x)) (y 0, wordEquiv n (Fin.tail y)) ↔ Adj x y
    rw [SimpleGraph.boxProd_adj, adj_succ_iff]
    simp only [ih, Equiv.apply_eq_iff_eq]

/-- An isomorphism to the actual iterated box product, including dimension zero. -/
def wordIsoPathPower (n : ℕ) : wordGraph n ≃g pathPower n where
  toEquiv := wordEquiv n
  map_rel_iff' := pathPower_adj_iff n _ _

theorem isDominatingSet_wordGraph_iff {n : ℕ} {S : Finset (Word n)} :
    IsDominatingSet (wordGraph n) S ↔ Dominates S :=
  isDominatingSet_iff

theorem dominationNumber_wordGraph (n : ℕ) : dominationNumber (wordGraph n) = gamma n := by
  obtain ⟨S, hS, hs⟩ := gamma_spec n
  obtain ⟨T, hT, ht⟩ := dominationNumber_spec (wordGraph n)
  exact le_antisymm
    ((dominationNumber_le (isDominatingSet_wordGraph_iff.mpr hS)).trans_eq hs)
    ((gamma_le (isDominatingSet_wordGraph_iff.mp hT)).trans_eq ht)

/-- The graph-theoretic domination number agrees exactly with the word minimum. -/
theorem dominationNumber_pathPower (n : ℕ) : dominationNumber (pathPower n) = gamma n :=
  (dominationNumber_eq_of_iso (wordIsoPathPower n)).symm.trans (dominationNumber_wordGraph n)

end ADCP
