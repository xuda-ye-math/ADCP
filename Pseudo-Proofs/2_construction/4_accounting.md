---
namespace: 2_construction/4_accounting
imports:
  - 1_stars.md
  - 2_primary.md
  - 3_backup.md
---

# Arrival recovery and frozen-table count

Holding both the permitted action table $\mathcal{P}$ and the exclusion table $\mathcal{B}$ fixed across all states, we recover arrivals from their outputs and bound the expected number of distinct outputs seen from a uniform source.

---

<a id="2_construction/4_accounting::def::records"></a>`def::records` << [2_construction/1_stars::def::model](1_stars.md#2_construction/1_stars::def::model), [2_construction/2_primary::def::completion](2_primary.md#2_construction/2_primary::def::completion), [2_construction/2_primary::def::coins](2_primary.md#2_construction/2_primary::def::coins), [2_construction/3_backup::def::probe](3_backup.md#2_construction/3_backup::def::probe), [2_construction/3_backup::def::second](3_backup.md#2_construction/3_backup::def::second)

**Definition (Frozen tables and arrival records).**
Alongside $\mathcal{B}$ from [probe](3_backup.md#2_construction/3_backup::def::probe), let $\mathcal{P}$ be a random table of permitted actions disjoint from $\mathcal{B}$ ($\mathcal{P} \cap \mathcal{B} = \varnothing$). The mutually independent seed of [second](3_backup.md#2_construction/3_backup::def::second) (marks, reservations, and both offer sequences) is independent of the joint table pair $(\mathcal{P}, \mathcal{B})$, while $\mathcal{P}$ and $\mathcal{B}$ may depend on each other. Holding both tables fixed across all states, define for a source $X \in \Omega$ the frozen-table output set

$$
\widehat{U}(X) = \bigl\{\bigl(\delta, \Phi(X + \Delta_a(x, s), \mathcal{B})\bigr) : a = (i, \delta), (a, x, s) \in \mathcal{P}\bigr\}.
$$

Each permitted action $(a, x, s) \in \mathcal{P}$ produces one arrival at $Y \in \Omega$ from the source $X = Y - \Delta_a(x, s)$. Record an arrival at $Y$ in three mutually exclusive cases (classifying by the assignment rule even if the resulting color coincides with the default color):

1. *(Kind 1.)* The first matching assigned the color at $Y$.
2. *(Kind 2.)* A proposal assigned the color at the unreserved state $Y$, and the proposing direction has a different row from the incoming action.
3. *(Kind 3.)* The second matching assigned the color at $Y$.

Each record produces the output $(X, \delta, \Phi(Y, \mathcal{B}))$, so the number of distinct outputs is at most $\sum_{X \in \Omega} |\widehat{U}(X)|$.

---

<a id="2_construction/4_accounting::lem::recover"></a>`lem::recover` << [def::records](#2_construction/4_accounting::def::records), [2_construction/1_stars::def::centers](1_stars.md#2_construction/1_stars::def::centers), [2_construction/3_backup::def::probe](3_backup.md#2_construction/3_backup::def::probe), [2_construction/3_backup::def::second](3_backup.md#2_construction/3_backup::def::second), [2_construction/2_primary::def::completion](2_primary.md#2_construction/2_primary::def::completion), [2_construction/2_primary::def::coins](2_primary.md#2_construction/2_primary::def::coins), [2_construction/1_stars::def::model](1_stars.md#2_construction/1_stars::def::model)

**Lemma (Arrival recovery at a fixed output).**
Fix an output $(X, \delta, (h_*, w, s_*))$ with $X = (h_X, z_X, c_X)$ and $\delta \in F^\times$. Define the indicated row and direction by

$$
j = \frac{h_* - h_X}{\delta}, \qquad b = (j, \delta).
$$

1. At most one record of kind 1 produces this output.
2. Every record of kind 2 or kind 3 determines a direction $a = (i, \delta_a) \in \mathcal{A}$ with $i \ne j$ such that $(h_*, C_{ab}(z_X, w))$ is marked, and for each such $a$ there is at most one record of kinds 2 and 3 combined.
3. A record of kind 1, if present, cannot coexist with any record of kind 2 or kind 3 at this output.

**Proof.**

1. **Kind 1.**
   For a record of kind 1, the incoming direction must be $b$, and the accepted edge must contain the first-matching line vertex $(h_*, b, \ell_b(z_X), w)$. At most one such edge is accepted; it determines the destination's long coordinate (hence the long increment by injectivity of $A_b$ in part 1 of [incidence](1_stars.md#2_construction/1_stars::lem::incidence)), and the short increment is $s_* - \Sigma c_X$.

2. **Kinds 2 and 3.**
   For a direction $a = (i, \delta_a)$ with $i \ne j$, consider an arrival in direction $b$ at which $a$ makes the proposal $(h_*, w, s_*)$. By part 1 of [incidence](1_stars.md#2_construction/1_stars::lem::incidence) and the proposal formula in [coins](2_primary.md#2_construction/2_primary::def::coins), the arrival parameters are uniquely forced to be

   $$
   x_b = \frac{w - f_a(z_X)}{\lambda_b - \lambda_a}, \qquad
   s_b = s_* - \sum_{k \ne i} (c_X)_k,
   $$

   and [centers](1_stars.md#2_construction/1_stars::def::centers) shows that this proposal requires the mark $(h_*, C_{ab}(z_X, w))$. In kind 2, choosing $a$ as the proposing direction yields $b$ as the incoming direction and places $(b, x_b, s_b) \in \mathcal{P}$, uniquely determining the record.

   In kind 3, take $a = (i, \delta)$ to be the actual incoming direction. At the matched destination $Y = (h, z, c)$ we have $h = h_X + i\delta$, so the accepted edge uses $\kappa = h_* - h_X - i\delta \ne 0$ and $j = i + \kappa / \delta$, meaning $b = b_\kappa(a)$ in [probe](3_backup.md#2_construction/3_backup::def::probe).

   Because $z - z_X \in A_a \mathbb{K}$, we have $f_a(z) = f_a(z_X)$ and $C_{ab}(z, w) = C_{ab}(z_X, w)$. Since short coordinates outside row $i$ are unchanged, $\Sigma c = s_*$ forces $c_i = s_b$. By [probe](3_backup.md#2_construction/3_backup::def::probe), this requires the mark $(h_*, C_{ab}(z_X, w))$ and places $(b, x_b, s_b) \in \mathcal{B}$, so disjointness $\mathcal{P} \cap \mathcal{B} = \varnothing$ excludes any kind-2 record for the same $a$.

   Moreover, $h$, the full vector $c$, the line $\ell_a(z_X)$, and $(\kappa, w)$ uniquely specify a line vertex of the second matching. Its unique accepted edge fixes the long increment, while $c_i - (c_X)_i$ fixes the short increment, so the kind-3 record is unique for $a$.

3. **Exclusion of coexistence.**
   If a kind-1 record exists, its line vertex $(h_*, b, \ell_b(z_X), w)$ is initially live, so [completion](2_primary.md#2_construction/2_primary::def::completion) and the symmetry $C_{ba} = C_{ab}$ of part 2 of [incidence](1_stars.md#2_construction/1_stars::lem::incidence) forbid every mark $(h_*, C_{ab}(z_X, w))$ with $i \ne j$, excluding both kinds 2 and 3. $\blacksquare$

---

<a id="2_construction/4_accounting::lem::duplicates"></a>`lem::duplicates` << [def::records](#2_construction/4_accounting::def::records), [2_construction/2_primary::def::coins](2_primary.md#2_construction/2_primary::def::coins), [2_construction/1_stars::def::model](1_stars.md#2_construction/1_stars::def::model)

**Lemma (Expected excess of duplicate records).**
The expected number of records minus the expected number of distinct outputs, divided by $N r M L$, is at most

$$
\binom{r}{2} p^2 + \frac{r(r + 1)}{M}.
$$

**Proof.**
Fix an output $(X, \delta, (h_*, w, s_*))$ and the resulting direction $b$ of [recover](#2_construction/4_accounting::lem::recover). At a regular pair $(z_X, w)$, the mark indices $(h_*, C_{ab}(z_X, w))$ for distinct $a$ are pairwise distinct by part 1 of [exceptions](1_stars.md#2_construction/1_stars::lem::exceptions). If $l \ge 2$ records produce this output, [recover](#2_construction/4_accounting::lem::recover) implies that at least $l$ of these marks are present, so the excess $l - 1$ is bounded by the number of unordered pairs of present marks among them. By independence of marks, the expected excess is at most $\binom{r}{2} p^2$.

Enlarge the output space to allow all $w \in \mathbb{K}$, giving $N T m M L = N r M L$ possible outputs. By part 2 of [exceptions](1_stars.md#2_construction/1_stars::lem::exceptions), at most a fraction $(r + 1) / M$ of outputs have $(z_X, w)$ irregular, and each has excess at most $r$ by [recover](#2_construction/4_accounting::lem::recover), contributing at most $r(r + 1) / M$ after dividing by $N r M L$. $\blacksquare$

---

<a id="2_construction/4_accounting::thm::frozen"></a>`thm::frozen` << [def::records](#2_construction/4_accounting::def::records), [2_construction/1_stars::def::model](1_stars.md#2_construction/1_stars::def::model), [2_construction/2_primary::def::coins](2_primary.md#2_construction/2_primary::def::coins), [2_construction/2_primary::def::completion](2_primary.md#2_construction/2_primary::def::completion), [2_construction/3_backup::def::second](3_backup.md#2_construction/3_backup::def::second)

**Theorem (Frozen-table outcome count).**
Given $\xi > 0$, choose $s_0$ and $s_1$ as in [first](2_primary.md#2_construction/2_primary::prop::first) and [packing](3_backup.md#2_construction/3_backup::prop::packing). For all sufficiently large $M$ and a uniform source $X \in \Omega$ independent of the seed and $(\mathcal{P}, \mathcal{B})$,

$$
\frac{\mathbb{E}[|\widehat{U}(X)|]}{r M L}
\ge \frac{\mathbb{E}[|\mathcal{P}|]}{r M L} - T p - r p (1 - \rho) - \binom{r}{2} p^2 - 2\xi - \frac{r(p + r + 1)}{M},
$$

uniformly over $L \ge 1$ and all allowed laws of $(\mathcal{P}, \mathcal{B})$.

**Proof.**

1. **Unrecorded arrivals at unreserved and reserved states.**
   There are $N |\mathcal{P}|$ permitted arrivals in total. To bound losses at unreserved destinations, count discarded arrivals even for actions outside $\mathcal{P}$. For any fixed action, translation by its increment permutes $\Omega$, so each $(h, z)$ occurs equally often as a destination; with the incoming row fixed, [loss](2_primary.md#2_construction/2_primary::lem::loss) bounds the expected loss divided by $N$ by $\xi + T p + r p (1 - |W| / M)$, and summing over all $r M L$ actions gives the same bound after division by $N r M L$.

   Each unmatched reserved state loses at most $r M L$ arrivals, contributing at most $\xi$ in expectation after division by $N r M L$ by part 1 of [packing](3_backup.md#2_construction/3_backup::prop::packing).

2. **Subtracting duplicates and rounding.**
   Subtracting the duplicate excess bound of [duplicates](#2_construction/4_accounting::lem::duplicates), using $|W| / M \ge \rho - 1 / M$ (which adds at most $r p / M$), and averaging the distinct-output count over $X$ yields the stated inequality. $\blacksquare$
