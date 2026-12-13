import Supplement.Bridge.Bounds

/-!
# Bridge graphs: cliques joined to paths (Section 9.4, Proposition 12)

Joining `K_m` by a single edge to an endpoint of `P_m` yields `G_m` satisfying
`D(G_m^{□ n}) = 1 + (1 + d̄(H)) / ((2n + 1) 2^n) + o(1)` as `m, n → ∞` at arbitrary
relative rates, where `H = G_m^{□ n}`.
-/

noncomputable section
namespace ADCP.Mixed.Bridge
open Filter
open scoped Topology

private theorem geom (k : ℕ) {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) :
    Tendsto (fun n : ℕ => ((n:ℝ)^k*(n+1)) * r^n) atTop (𝓝 0) := by
  have h := (tendsto_pow_const_mul_const_pow_of_lt_one (k+1) hr hr').add
    (tendsto_pow_const_mul_const_pow_of_lt_one k hr hr')
  simpa only [pow_succ, mul_add, mul_one, add_mul, zero_add] using h

private theorem small {b : ℝ} (hb : 1 < b) : ∃ ε : ℝ, 0 < ε ∧ (1+ε)^2 < b := by
  let ε := min (1/2:ℝ) ((b-1)/4)
  have h : 0 < ε := lt_min (by norm_num) (by linarith)
  have h₁ : ε ≤ 1/2 := min_le_left _ _
  have h₂ : ε ≤ (b-1)/4 := min_le_right _ _
  exact ⟨ε,h,by nlinarith⟩

variable {ι : Type*} {l : Filter ι} {m n : ι → ℕ}

theorem centered_limit (hm : Tendsto m l atTop) (hn : Tendsto n l atTop) :
    Tendsto (fun a => centered (m a) (n a)) l (𝓝 1) := by
  have hn' : Tendsto (fun a => (n a:ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp hn
  have hm' : Tendsto (fun a => (m a:ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp hm
  apply tendsto_order.mpr
  constructor
  · intro b hb
    have ht : Tendsto (fun a => 1 - 2/(n a:ℝ) - 8*(3/4:ℝ)^(n a)) l (𝓝 1) := by
      have h₁ := tendsto_const_nhds (x := (1:ℝ)) (f := l)
      have h₂ := tendsto_const_nhds (x := (2:ℝ)) (f := l)
      have h₃ := (tendsto_pow_atTop_nhds_zero_of_lt_one
        (by norm_num : (0:ℝ) ≤ 3/4) (by norm_num)).comp hn
      simpa using (h₁.sub (h₂.div_atTop hn')).sub (h₃.const_mul 8)
    filter_upwards [ht.eventually (lt_mem_nhds hb),hm.eventually (eventually_ge_atTop 3),
      hn.eventually (eventually_ge_atTop 1)] with a ha hm₀ hn₀
    exact lt_of_lt_of_le ha (lower_simple _ _ hm₀ hn₀)
  · intro b hb
    obtain ⟨ε,hε,hb'⟩ := small hb
    obtain ⟨B,hB⟩ := upper_simple hε
    have ht : Tendsto (fun a => (1+ε)^2 * (1+2/((m a:ℝ)-1)) +
        B*((n a+1:ℝ)*(3/4:ℝ)^(n a)) + 2*(((n a:ℝ)^2+n a)*(1/2:ℝ)^(n a))) l
        (𝓝 ((1+ε)^2)) := by
      have h₁ := tendsto_const_nhds (x := (1:ℝ)) (f := l)
      have h₂ := tendsto_const_nhds (x := (2:ℝ)) (f := l)
      have h₃ := (geom 0 (by norm_num : (0:ℝ) ≤ 3/4) (by norm_num)).comp hn
      have h₄ := (geom 1 (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).comp hn
      have h₀ : Tendsto (fun a => (m a:ℝ)-1) l atTop := by
        apply tendsto_atTop.2
        intro c
        filter_upwards [hm'.eventually (eventually_ge_atTop (c+1))] with a ha
        exact le_sub_iff_add_le.mpr ha
      have h₅ := (h₁.add (h₂.div_atTop h₀)).const_mul ((1+ε)^2)
      simpa [Function.comp_def, pow_two, mul_add] using
        (h₅.add (h₃.const_mul B)).add (h₄.const_mul 2)
    filter_upwards [ht.eventually (gt_mem_nhds hb'),hm.eventually (eventually_ge_atTop 2)]
      with a ha hma
    exact lt_of_le_of_lt (hB _ _ hma) ha

/-- With one bridge between the two parts, the extra normalized cost is
the contribution of the all-path words, up to an additive error tending
to zero. -/
theorem bridge_density (hm : Tendsto m l atTop) (hn : Tendsto n l atTop) :
    Tendsto (fun a =>
      normalizedDominationDensity (joined (m a)) (n a) -
       (1 + (n a:ℝ)*((m a:ℝ)+1)/2) / (2^(n a) * (2*(n a:ℝ)+1))) l (𝓝 1) := by
  simpa only [centered, scale, mul_div_assoc] using centered_limit hm hn

end ADCP.Mixed.Bridge
