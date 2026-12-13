import Mathlib

/-!
# Scalar bounds for the fixed-table construction

Here m is the field size, L the group order, S the palette size in that
group and N the number of states. The variables are real in this module.
-/

namespace ACPD.Estimates

/-- Credit the backup moves at a full row's expected size. A row deviation
and the one exceptional increment cost at most L + Z per matched line. -/
theorem per_table {m L N τ Z F I U M Y : ℝ}
    (hm : 4 ≤ m) (hl : 0 < L) (hn : 0 < N) (ht : 0 ≤ τ) (hz : 0 ≤ Z)
    (hsize : M ≤ N) (hcount : U + (m-1)*M = I)
    (hg : F + (m-2)*M*(τ*m*L-Z-L) ≤ Y) :
    F + τ*m*L*I - τ*m*L*U - τ*m*L*N - m*N*Z - m*N*L ≤ Y := by
  have hm' : 0 < m := by linarith
  have hcap : (m-2)*M ≤ m*N := by
    exact (mul_le_mul_of_nonneg_left hsize (by linarith : 0 ≤ m-2)).trans (by nlinarith)
  have hmain : τ*m*L * (I-U-N) ≤ τ*m*L*((m-2)*M) := by
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  linarith only [hg, hmain, mul_le_mul_of_nonneg_right hcap
    (by positivity : 0 ≤ Z+L)]

/-- A color supplies all but a fraction at most 3/m of primary
opportunities, prior to the mask test. -/
theorem first {m L N τ S X : ℝ} (hm : 4 ≤ m) (hn : 0 < N)
    (ht : 0 < τ) (ht' : τ ≤ 1) (hs : 0 ≤ S) (hs' : S ≤ L)
    (h : (1-3/m) * τ * N * m^2 * S ≤ X) :
    τ * N * m^2 * S - 3 * m * N * L ≤ X := by
  have hp : 0 < m := by linarith
  have htS : τ*S ≤ L := (mul_le_of_le_one_left hs ht').trans hs'
  have he : (1-3/m) * τ * N * m^2 * S = τ*N*m^2*S - 3*m*N*(τ*S) := by
    field_simp
  linarith only [h,he,mul_le_mul_of_nonneg_left htS (by positivity : 0 ≤ 3*m*N)]

/-- Counting just the demanded lines already gives a useful lower bound
on the size of the initial vertex set. -/
theorem initial {m L N τ S X : ℝ}
    (hm : 4 ≤ m) (hl : 0 < L) (hn : 0 < N)
    (ht : 0 < τ) (ht' : τ ≤ 1) (hs : 0 ≤ S) (hs' : S ≤ L)
    (h : (1-τ)*(S/L)*(m-2)*(1-1/m)^2*N ≤ X) :
    (1-τ)*S*m*N - 4*N*L ≤ L*X := by
  have hp : 0 < m := by linarith
  have hshape : m - 4 ≤ (m-2)*(1-1/m)^2 := by
    field_simp
    nlinarith
  have hz : 0 ≤ 1-τ := by linarith
  have hzS : (1-τ)*S ≤ L := (mul_le_of_le_one_left hs (by linarith)).trans hs'
  have he : L*((1-τ)*(S/L)*(m-2)*(1-1/m)^2*N) = (1-τ)*S*N*((m-2)*(1-1/m)^2) := by
    field_simp
  linarith only [mul_le_mul_of_nonneg_left h hl.le, he, mul_le_mul_of_nonneg_left hzS hn.le,
    mul_le_mul_of_nonneg_left hshape (show 0 ≤ (1-τ)*S*N by positivity)]

/-- Bound the sum of row shortfalls by L once the group is large. -/
theorem rows {m L q : ℝ} (hm : 4 ≤ m) (hl : 0 < L) (hq : 0 ≤ q) (hL : m^3*q ≤ L) :
    m * Real.sqrt (m * L * q) ≤ L := by
  have hp : 0 < m := by linarith
  have hh : m^2 * (m*L*q) ≤ L^2 := by
    linarith only [mul_le_mul_of_nonneg_right hL hl.le]
  apply le_of_sq_le_sq _ hl.le
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  exact hh

/-- Round the palette size down. The product of the label rate and
the sum of the two ideal contributions loses at most two group labels. -/
theorem rounding {S L τ : ℝ} (ht : 0 < τ) (ht' : τ ≤ 1)
    (hS : (1 / (1+(1-τ))) * L ≤ S+1) :
    L-2 ≤ (1+(1-τ)) * S := by
  have hp : 0 < 1+(1-τ) := by linarith
  rw [one_div, inv_mul_le_iff₀ hp] at hS
  linarith

/-- Combining the main terms. All error bounds come with slack, so we
can take the horizon constant independent of ε after choosing m. -/
theorem total {m L N τ S F I U Z Y B q ε : ℝ}
    (hm : 4 ≤ m) (hn : 0 < N) (hl : m ≤ L)
    (ht : 0 < τ) (ht' : τ ≤ 1) (hq : 0 < q) (hs : 0 ≤ S) (hs' : S ≤ L)
    (hr : (1 / (1+(1-τ))) * L ≤ S+1)
    (hF : (1-3/m) * τ * N * m^2 * S ≤ F)
    (hI : (1-τ)*(S/L)*(m-2)*(1-1/m)^2*N + (1-S/L)*(1-1/m)^2*N ≤ I)
    (hU : U ≤ N) (hZ : Z ≤ m * Real.sqrt (m*L*q)) (hrow : m^3*q ≤ L)
    (hY : F + τ*m*L*I - τ*m*L*U - τ*m*L*N - m*N*Z - m*N*L ≤ N*Y)
    (hB : 2*q*B ≤ L) (he : 16 ≤ ε*m) :
    τ*(m^2*L) - Y + 2*q*B ≤ ε*(m^2*L) := by
  have hmp : 0 < m := by linarith
  have hLp : 0 < L := hmp.trans_le hl
  have h₁ := first hm hn ht ht' hs hs' hF
  have hup : 0 ≤ 1-S/L := sub_nonneg.mpr ((div_le_one hLp).mpr hs')
  have hi' : (1-τ)*(S/L)*(m-2)*(1-1/m)^2*N ≤ I :=
    le_trans (le_add_of_nonneg_right (by positivity)) hI
  have h₂ := mul_le_mul_of_nonneg_left (initial hm hLp hn ht ht' hs hs' hi')
    (by positivity : 0 ≤ τ*m)
  have h₃ := mul_le_mul_of_nonneg_left hU (by positivity : 0 ≤ τ*m*L)
  have h₄ := mul_le_mul_of_nonneg_left (hZ.trans (rows hm hLp hq.le hrow))
    (by positivity : 0 ≤ m*N)
  have h₅ := mul_le_mul_of_nonneg_left (rounding ht ht' hr)
    (by positivity : 0 ≤ τ*N*m^2)
  have h₆ := mul_le_mul_of_nonneg_left hB hn.le
  have h₇ := mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ τ*m*N)
  have h₈ := mul_le_mul_of_nonneg_right ht' (by positivity : 0 ≤ m*L*N)
  have h₉ := mul_le_mul_of_nonneg_right hm (by positivity : 0 ≤ L*N)
  have h₁₀ := mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ m*L*N)
  apply le_of_mul_le_mul_left _ hn
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,hY,show 0 < m*L*N by positivity]

end ACPD.Estimates
