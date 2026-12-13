import Mixed.Reserve.Demand

/-! # Choosing the reserve and controlling the repair recursion -/

noncomputable section
namespace ACPD.Mixed
open Finset
open scoped Classical BigOperators

namespace Reserve

structure Parameters (ε : ℝ) (k : ℕ) where
  θ : ℝ
  η : ℝ
  θ_pos : 0 < θ
  θ_lt : θ < 1/8
  η_pos : 0 < η
  η_le : 2*η ≤ θ
  first : 1 ≤ (1 + ε/2) * (1-4*θ)
  rest : 6*η*(1+ε) ≤ ε/2*θ
  absorb : 6*η ≤ θ^k

variable {ε : ℝ} {k : ℕ}

theorem parameters (he : 0 < ε) (k : ℕ) : Nonempty (Parameters ε k) := by
  let θ := ε / (16*(1+ε))
  let η := min (θ^k/6) (θ^2)
  have ht : 0 < θ := by unfold θ; positivity
  have heq : θ*(16*(1+ε)) = ε := div_mul_cancel₀ _ (by positivity)
  have ht' : θ < 1/8 := by
    unfold θ
    rw [div_lt_iff₀ (by positivity)]
    linarith
  have hu : η ≤ θ^2 := min_le_right _ _
  refine ⟨⟨θ,η,ht,ht',by unfold η; positivity,?_,?_,?_,?_⟩⟩
  · nlinarith only [hu,mul_lt_mul_of_pos_right ht' ht,ht]
  · nlinarith only [heq,ht,he,mul_nonneg ht.le he.le]
  · nlinarith only [mul_le_mul_of_nonneg_right hu (show 0 ≤ 1+ε by positivity),
      congrArg (· * θ) heq,mul_nonneg ht.le he.le]
  · linarith only [show η ≤ θ^k/6 from min_le_left _ _]

namespace Parameters

variable (p : Parameters ε k) {N : ℕ} {R t u : ℝ}

def factor (N : ℕ) := ((N:ℝ) / p.θ) ^ k

theorem factor_pos (hN : 0 < N) : 0 < p.factor N :=
  pow_pos (div_pos (by positivity) p.θ_pos) _

theorem tiny (ht : 0 < t)
    (h : p.θ * t ≤ N * R) : 1 ≤ p.factor N * (R/t)^k := by
  rw [factor, ← mul_pow]
  apply one_le_pow₀
  have ht' := p.θ_pos
  rw [div_mul_div_comm, le_div_iff₀ (by positivity), one_mul]
  exact h

theorem sizes (hN : 0 < N) (ht : 0 < t) (hr : 1 ≤ R)
    (h : (N:ℝ) * R ≤ p.θ*t) :
    ∃ b : ℕ, 0 < b ∧ R ≤ (b:ℝ) ∧
      (1-3*p.θ)*t ≤ N*(b:ℝ) ∧ (N:ℝ)*(b+R) ≤ (1-p.θ)*t ∧ (1-p.θ)*t ≤ t-1 := by
  have hn : 1 ≤ (N:ℝ) := by exact_mod_cast hN
  have hn' : 0 < (N:ℝ) := by positivity
  have ht' := p.θ_lt
  let x := (1-2*p.θ)*t/N
  have hx : 0 ≤ x := div_nonneg (mul_nonneg (by linarith) ht.le) hn'.le
  let b := ⌊x⌋₊
  have hlo : (1-2*p.θ)*t < (b + (1:ℝ))*N :=
    (div_lt_iff₀ hn').mp (Nat.lt_floor_add_one x)
  have hhi : (b:ℝ)*N ≤ (1-2*p.θ)*t := (le_div_iff₀ hn').mp (Nat.floor_le hx)
  have hNR := mul_le_mul_of_nonneg_left hr hn'.le
  have hlow : (1-3*p.θ)*t ≤ N*(b:ℝ) := by linarith only [hlo,h,hNR]
  have hrb : R ≤ (b:ℝ) := by
    apply le_of_mul_le_mul_left _ hn'
    linarith only [h,hlow,mul_lt_mul_of_pos_right ht' ht,ht]
  refine ⟨b,?_,hrb,hlow,?_,?_⟩
  · exact_mod_cast (show 0 < (b:ℝ) by linarith)
  · linarith only [hhi,h]
  · linarith only [h,hNR,hn]

end Parameters
end Reserve
end ACPD.Mixed
