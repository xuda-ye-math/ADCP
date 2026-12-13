import ADCP.Theorem
import ADCP.GraphModel

open Filter
open scoped Topology Asymptotics
open ADCP

theorem Independent.pathPowerLimit :
    Tendsto (fun n : ℕ => (1 + (4 : ℝ) * n / 3) * dominationNumber (pathPower n) / 3^n)
      atTop (𝓝 1) := by
  simpa only [dominationNumber_pathPower] using adcp_p3

theorem Independent.pathPowerAsymptotics :
    (fun n : ℕ => (dominationNumber (pathPower n) : ℝ)) ~[atTop]
      (fun n : ℕ => (3 : ℝ)^(n + 1) / (4*n)) := by
  simpa only [dominationNumber_pathPower] using gamma_p3_asymptotic

#print axioms Independent.pathPowerLimit
#print axioms Independent.pathPowerAsymptotics
#check ADCP.pathGraph_three_edges
#check ADCP.dominationNumber_pathPower
