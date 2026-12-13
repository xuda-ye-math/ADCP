import Covering.Examples

/-!
# Covering codes of radius one

For arbitrary codes in the Hamming metric, `ADCP.Codes.K q n R` is
the minimum size of a radius-R cover on q letters. The theorem
`ADCP.Codes.K_one_eq_dominationNumber` identifies its value at radius
one with domination of a Cartesian power of a complete graph.

`ADCP.Codes.radius_one_limit` gives the limit for every fixed q ≥ 2.
`ADCP.Codes.radius_one_uniform` gives a threshold independent of q.
`ADCP.Codes.non_prime_power_examples` treats 6, 10 and 12 explicitly.
The conclusions concern coverings. There is no disjointness condition.
-/
