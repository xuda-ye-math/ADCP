import ACPD.Theorem
import ACPD.GraphModel

open Filter
open scoped Topology Asymptotics
open ACPD

theorem Independent.pathPowerLimit :
    Tendsto (fun n : ℕ => (1 + (4 : ℝ) * n / 3) * dominationNumber (pathPower n) / 3^n)
      atTop (𝓝 1) := by
  simpa only [dominationNumber_pathPower] using acpd_p3

theorem Independent.pathPowerAsymptotics :
    (fun n : ℕ => (dominationNumber (pathPower n) : ℝ)) ~[atTop]
      (fun n : ℕ => (3 : ℝ)^(n + 1) / (4*n)) := by
  simpa only [dominationNumber_pathPower] using gamma_p3_asymptotic

#print axioms Independent.pathPowerLimit
#print axioms Independent.pathPowerAsymptotics
#check ACPD.pathGraph_three_edges
#check ACPD.dominationNumber_pathPower
