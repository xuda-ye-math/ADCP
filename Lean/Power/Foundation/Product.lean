import Power.Foundation.Basic
import Power.Foundation.Lower

/-! # Identifying the vector model with the iterated box product -/

noncomputable section
namespace ACPD.Power
variable {V : Type}

/-- Read a word as a nested pair, starting with its first letter. -/
def vecEquiv : (n : ℕ) → Vec V n ≃ BoxVertex V n
  | 0 => Equiv.ofUnique (Vec V 0) Unit
  | n + 1 => (Fin.consEquiv (fun _ : Fin (n + 1) => V)).symm.trans
      (Equiv.prodCongr (Equiv.refl _) (vecEquiv n))

variable (G : SimpleGraph V)

private theorem adj_succ_iff {n : ℕ} (x y : Vec V (n + 1)) :
    Adj G x y ↔
      G.Adj (x 0) (y 0) ∧ Fin.tail x = Fin.tail y ∨
      Adj G (Fin.tail x) (Fin.tail y) ∧ x 0 = y 0 := by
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

theorem power_adj_iff (n : ℕ) (x y : Vec V n) :
    (boxPower G n).Adj (vecEquiv n x) (vecEquiv n y) ↔ Adj G x y := by
  induction n with
  | zero => simp [boxPower, Adj]
  | succ n ih =>
    change (G □ boxPower G n).Adj
      (x 0, vecEquiv n (Fin.tail x)) (y 0, vecEquiv n (Fin.tail y)) ↔ Adj G x y
    rw [SimpleGraph.boxProd_adj, adj_succ_iff]
    simp only [ih, Equiv.apply_eq_iff_eq]

/-- An isomorphism to the actual iterated box product, including dimension zero. -/
def vecIsoBoxPower (n : ℕ) : graph G n ≃g boxPower G n where
  toEquiv := vecEquiv n
  map_rel_iff' := power_adj_iff G n _ _

variable [Fintype V]

theorem dominationNumber_boxPower (n : ℕ) : dominationNumber (boxPower G n) = gamma G n :=
  (dominationNumber_eq_of_iso (vecIsoBoxPower G n)).symm

theorem density_eq (n : ℕ) : normalizedDominationDensity G n = density G n := by
  rw [normalizedDominationDensity, dominationNumber_boxPower, density]

/-- A lower bound on the actual box product, for every finite nonempty graph. -/
theorem dominationNumber_lower [Nonempty V] (n : ℕ) :
    (Fintype.card V : ℝ)^n / (1 + Fintype.card V + n * averageDegree G) ≤
      dominationNumber (boxPower G n) := by
  rw [dominationNumber_boxPower]
  exact gamma_lower G n

end ACPD.Power
