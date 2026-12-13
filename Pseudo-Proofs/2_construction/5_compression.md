---
namespace: 2_construction/5_compression
imports:
  - ../1_base/1_products.md
  - 1_stars.md
  - 2_primary.md
  - 3_backup.md
  - 4_accounting.md
---

# Edge realization and block compression

We now connect the affine state space $\Omega$ to a Cartesian product of $J = mM$ labeled graphs, transferring the frozen-table count to an actual open-neighborhood labeling via the uniform query locality bound $C_1$.

---

<a id="2_construction/5_compression::def::labels"></a>`def::labels` << [1_base/1_products::def::system](../1_base/1_products.md#1_base/1_products::def::system), [1_base/1_products::def::seen](../1_base/1_products.md#1_base/1_products::def::seen), [2_construction/1_stars::def::model](1_stars.md#2_construction/1_stars::def::model)

**Definition (Two-part labelings).**
Write $[L] = \{1, \dots, L\}$ for a positive integer $L$. Assign to each vertex $x \in V(H)$ a pair of labels $P(x) \in F$ and $\chi(x) \in [L]$. For each nonzero field element $\delta \in F^\times$, define

$$
V_\delta(x) = \{\chi(y) : y \sim_H x, \ P(y) = P(x) + \delta\}, \qquad
u_*(P, \chi) = \mathbb{E}_x\biggl[\sum_{\delta \in F^\times} |V_\delta(x)|\biggr].
$$

Knowing the source $x$ and a neighbor's first label determines $\delta$, so the joint labeling $\psi = (P, \chi)$ on $F \times [L]$ (having $Q L$ labels) satisfies

$$
0 \le u_*(P, \chi) \le u(P, \chi) \le \bar{d}(H), \qquad
u_*(P, \chi) \le T L.
$$

Counting only nonzero changes $\delta \in F^\times$ allows recoding the second label at source and destination with independent bijections.

---

<a id="2_construction/5_compression::def::implementation"></a>`def::implementation` << [def::labels](#2_construction/5_compression::def::labels), [2_construction/1_stars::def::model](1_stars.md#2_construction/1_stars::def::model), [2_construction/2_primary::def::coins](2_primary.md#2_construction/2_primary::def::coins), [2_construction/3_backup::def::probe](3_backup.md#2_construction/3_backup::def::probe), [2_construction/3_backup::def::second](3_backup.md#2_construction/3_backup::def::second), [2_construction/4_accounting::def::records](4_accounting.md#2_construction/4_accounting::def::records), [1_base/1_products::def::system](../1_base/1_products.md#1_base/1_products::def::system)

**Definition (Product lifting and action tables).**
Consider $J = mM$ graphs $H_\nu$ indexed by $\nu = (i, v) \in K \times \mathbb{K}$, each carrying a label pair $(P_\nu, \chi_\nu)$ in $F \times [L]$ with $u_\nu = u_*(P_\nu, \chi_\nu)$, and fix deterministic numbers

$$
0 \le \tau_\nu \le \min\left(1 - \beta, \frac{u_\nu}{T L}\right).
$$

Choose mutually independent uniform scalars $\theta_\nu \in F^\times$ across all blocks $\nu$ and mutually independent uniform bijections $\pi_{\nu, a_0} : [L] \to U$ across all pairs $(\nu, a_0) \in (K \times \mathbb{K}) \times F$, with both families independent of each other. At a product word $\mathbf{x} = (x_\nu)_\nu$, set

$$
a_\nu = \theta_\nu P_\nu(x_\nu), \qquad
b_\nu = \pi_{\nu, a_\nu}\bigl(\chi_\nu(x_\nu)\bigr), \qquad
P'(\mathbf{x}) = \sum_\nu a_\nu.
$$

For $\nu = (i, v)$, let $z^{(\nu)} \in Z$ vanish outside row $i$ with entry

$$
z_i^{(\nu)} = \bigl(a_\nu v, (i a_\nu + \zeta a_\nu^2) v\bigr).
$$

Choose an independent uniform shift $\omega \in \Omega$, and define the state

$$
X = X(\mathbf{x}) = \omega + \sum_{\nu = (i, v)} \bigl(i a_\nu, z^{(\nu)}, b_\nu e_i\bigr).
$$

For $a = (i, \delta) \in \mathcal{A}$, call the action $(a, \delta v, s)$ of block $\nu = (i, v)$ available at $\mathbf{x}$ if

$$
s \in \bigl\{\pi_{\nu, a_\nu + \delta}(l) - b_\nu : l \in V_{\delta / \theta_\nu}(x_\nu)\bigr\},
$$

where $V$ is formed from $(P_\nu, \chi_\nu)$. Independently of the preceding choices and mutually independently across all actions in all blocks, draw two independent Bernoulli random variables with success probabilities

$$
p_\nu^{(1)} = \begin{cases} \tau_\nu T L / u_\nu, & u_\nu > 0, \\ 0, & u_\nu = 0, \end{cases}
\qquad \text{and} \qquad
p_\nu^{(2)} = \frac{\beta}{1 - \tau_\nu},
$$

both lying in $[0, 1]$. Place an action in $\mathcal{P}(\mathbf{x})$ if it is available and its first Bernoulli variable succeeds; place it in $\mathcal{B}(\mathbf{x})$ if it is not in $\mathcal{P}(\mathbf{x})$ and its second Bernoulli variable succeeds. With an independent seed from [second](3_backup.md#2_construction/3_backup::def::second), define

$$
\chi'(\mathbf{x}) = \Phi\bigl(X(\mathbf{x}), \mathcal{B}(\mathbf{x})\bigr),
$$

identifying $K \times W \times U$ with $[m |W| L]$ by any fixed bijection. All random choices (scalars, bijections, shift, Bernoulli variables, and seed) are mutually independent and drawn once for the entire product.

---

<a id="2_construction/5_compression::lem::realization"></a>`lem::realization` << [def::implementation](#2_construction/5_compression::def::implementation), [def::labels](#2_construction/5_compression::def::labels), [2_construction/1_stars::def::model](1_stars.md#2_construction/1_stars::def::model), [2_construction/4_accounting::def::records](4_accounting.md#2_construction/4_accounting::def::records), [2_construction/2_primary::def::coins](2_primary.md#2_construction/2_primary::def::coins)

**Lemma (Edge realization and marginal laws).**

1. For fixed random choices and input $\mathbf{x}$, every action $(a, \delta v, s) \in \mathcal{P}(\mathbf{x})$ with $a = (i, \delta)$ is realized by an edge of the product changing $P'$ by $\delta$ and $X$ by $\Delta_a(\delta v, s)$, while changing the tables $\mathcal{P}$ and $\mathcal{B}$ only in block $(i, v)$.
2. For a uniform input $\mathbf{x}$ independent of all random choices, each action in block $\nu$ belongs to $\mathcal{P}$ with probability $\tau_\nu$ and to $\mathcal{B}$ with probability $\beta$. The table pair $(\mathcal{P}, \mathcal{B})$ has mutually independent blocks and is independent of the seed, $\mathbb{E}[|\mathcal{P}|] = T L \sum_\nu \tau_\nu$, and $X$ is uniform in $\Omega$ independently of $(\mathcal{P}, \mathcal{B})$ and the seed.

**Proof.**

1. **Changes along an edge.**
   Availability supplies a neighbor in block $\nu = (i, v)$ changing $a_\nu$ by $\delta$ and $b_\nu$ by $s$. Because $\operatorname{char}(F) = 2$, the increment in $z_i^{(\nu)}$ is

   $$
   \bigl(\delta v, (i\delta + \zeta \delta^2) v\bigr) = (\delta v, \lambda_a \delta v),
   $$

   and the remaining coordinates of $X(\mathbf{x})$ change by $i\delta$ and $s e_i$, matching $\Delta_a(\delta v, s)$ in [model](1_stars.md#2_construction/1_stars::def::model). Every other block keeps both its letter and its random data unchanged, so $\mathcal{P}$ and $\mathcal{B}$ change only in block $(i, v)$.

2. **Marginal probabilities and independence.**
   For a fixed action in block $\nu$, condition on $x_\nu$, $\theta_\nu$, and $\pi_{\nu, a_\nu}$. Since $\delta \ne 0$, the bijection $\pi_{\nu, a_\nu + \delta}$ is independent and uniform, so the availability probability is $|V_{\delta / \theta_\nu}(x_\nu)| / L$. As $\theta_\nu$ varies uniformly in $F^\times$, $\delta / \theta_\nu$ is uniform in $F^\times$; averaging over $\theta_\nu$ and $x_\nu$ yields $u_\nu / (T L)$.

   Thinning by the two Bernoulli variables gives marginal probabilities $\tau_\nu$ for $\mathcal{P}$ (including when $u_\nu = 0$) and $(1 - \tau_\nu) \beta / (1 - \tau_\nu) = \beta$ for $\mathcal{B}$. Summing over the $T L$ actions per block gives $\mathbb{E}[|\mathcal{P}|] = T L \sum_\nu \tau_\nu$. Different blocks use disjoint independent coordinates and random choices, all independent of the seed; conditioning on everything except $\omega$ fixes $(\mathcal{P}, \mathcal{B})$ while making $X$ uniform in $\Omega$. $\blacksquare$

---

<a id="2_construction/5_compression::lem::transfer"></a>`lem::transfer` << [def::labels](#2_construction/5_compression::def::labels), [def::implementation](#2_construction/5_compression::def::implementation), [2_construction/4_accounting::def::records](4_accounting.md#2_construction/4_accounting::def::records), [2_construction/3_backup::def::second](3_backup.md#2_construction/3_backup::def::second), [2_construction/1_stars::def::model](1_stars.md#2_construction/1_stars::def::model)

**Lemma (Transfer from frozen to live tables).**
Let $\mathbf{x}$ be a uniform word in the product graph, independent of all random choices in [implementation](#2_construction/5_compression::def::implementation). Evaluate $\widehat{U}(X)$ at $X = X(\mathbf{x})$ using the frozen tables $\mathcal{P}(\mathbf{x}), \mathcal{B}(\mathbf{x})$ of the source word, and let $C_1$ be the query constant of [packing](3_backup.md#2_construction/3_backup::prop::packing) for the $s_1 N$ offer horizon of the second matching. Then, with the right-hand expectation taken over both the random choices and $\mathbf{x}$,

$$
\mathbb{E}[u_*(P', \chi')] \ge \mathbb{E}[|\widehat{U}(X)|] - T L C_1.
$$

**Proof.**

1. **Identifying exceptions via query sets.**
   For fixed random choices and input $\mathbf{x}$, select a realizing neighbor for each permitted action $e \in \mathcal{P}(\mathbf{x})$ by part 1 of [realization](#2_construction/5_compression::lem::realization), writing $\nu(e)$ and $\Delta(e)$ for its block and increment. At that neighbor, the true second label $\chi'$ agrees with the frozen-table value in $\widehat{U}(X)$ whenever $\nu(e) \notin \mathcal{Q}(X + \Delta(e))$, because the tables agree outside $\nu(e)$ and part 2 of [packing](3_backup.md#2_construction/3_backup::prop::packing) holds simultaneously across all tables. Distinct first-label changes $\delta$ produce distinct neighbor first labels, so each exceptional action costs at most one counted pair in [labels](#2_construction/5_compression::def::labels).

2. **Averaging exceptions over the shift and seed.**
   Count exceptions over all actions, whether permitted or not. Conditioning on everything except the shift $\omega$ fixes every $\mathcal{Q}(Y)$ while making each $X + \Delta(e)$ uniform in $\Omega$. Because each block owns $T L$ actions, the expected number of exceptions over $\omega$ is

   $$
   \frac{1}{N} \sum_{Y \in \Omega} \sum_e \mathbf{1}_{\{\nu(e) \in \mathcal{Q}(Y)\}}
   = \frac{T L}{N} \sum_{Y \in \Omega} |\mathcal{Q}(Y)|.
   $$

   Averaging over the seed bounds this by $T L C_1$ by part 2 of [packing](3_backup.md#2_construction/3_backup::prop::packing). Since $u_*(P', \chi')$ is the mean count over uniform $\mathbf{x}$, this yields the claimed bound. $\blacksquare$

---

<a id="2_construction/5_compression::thm::step"></a>`thm::step` << [def::labels](#2_construction/5_compression::def::labels), [def::implementation](#2_construction/5_compression::def::implementation), [2_construction/2_primary::def::coins](2_primary.md#2_construction/2_primary::def::coins), [2_construction/1_stars::def::model](1_stars.md#2_construction/1_stars::def::model), [1_base/1_products::def::system](../1_base/1_products.md#1_base/1_products::def::system)

**Theorem (One compression step).**
Fix $Q, m$ as in [model](1_stars.md#2_construction/1_stars::def::model) and $p, \beta$ as in [coins](2_primary.md#2_construction/2_primary::def::coins). For every $\varepsilon > 0$ and every sufficiently large integer $\ell_1$, put $M = Q^{\ell_1}$ and $J = mM$. Then for every positive integer $L$, any $J$ graphs carrying label pairs $(P_\nu, \chi_\nu)$ in $F \times [L]$, and any rates $\tau_\nu$ in the range of [implementation](#2_construction/5_compression::def::implementation), their Cartesian product admits a label pair $(P', \chi')$ in $F \times [L']$ with $L' = m \lfloor \rho M \rfloor L$ satisfying

$$
u_*(P', \chi')
\ge T L \sum_\nu \tau_\nu - \left(T p + r p (1 - \rho) + \binom{r}{2} p^2 + \varepsilon\right) J T L.
$$

The ratio satisfies $L' / (J L) = |W| / M \le \rho$, and the threshold on $\ell_1$ is independent of $L$, the graphs, the input labels, and the rates $\tau_\nu$. Allowing individual block rates $\tau_\nu \in [0, \min(1 - \beta, u_\nu / (T L))]$ (including $\tau_\nu = 0$) lets this theorem specialize both to a uniform rate $\tau_\nu = \tau$ and to the full-rate choice $\tau_\nu = u_\nu / (T L)$ whenever all ratios $u_\nu / (T L)$ are at most $1 - \beta$.

**Proof.**
Apply [frozen](4_accounting.md#2_construction/4_accounting::thm::frozen) with $\xi < \varepsilon / 4$; its hypotheses are verified by part 2 of [realization](#2_construction/5_compression::lem::realization). Combine with [transfer](#2_construction/5_compression::lem::transfer) and divide by $J T L = r M L$ to obtain

$$
\frac{\mathbb{E}[u_*(P', \chi')]}{J T L}
\ge \frac{1}{J} \sum_\nu \tau_\nu - T p - r p (1 - \rho) - \binom{r}{2} p^2 - 2\xi - \frac{r(p + r + 1)}{M} - \frac{C_1}{J}.
$$

Since $\xi$ fixes $s_0, s_1$, and $C_1$ independently of $L, \tau_\nu, M$, taking $M = Q^{\ell_1}$ sufficiently large makes $r(p + r + 1) / M + C_1 / J < \varepsilon / 2$, so the combined error is less than $\varepsilon$. Some deterministic realization of $(P', \chi')$ attains at least this expectation. $\blacksquare$
