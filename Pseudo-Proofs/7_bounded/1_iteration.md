---
namespace: 7_bounded/1_iteration
imports:
  - ../1_base/1_products.md
  - ../2_construction/1_stars.md
  - ../2_construction/5_compression.md
---

# Alternative fixed-scale iteration

This supplementary branch provides an alternative proof of the bounded-degree limit using a fixed-scale iteration over powers of the field order $Q$ and a cube-cover repair on the suffix. Throughout this module, $\Delta \ge 1$ is a fixed upper bound on the maximum degree of each individual factor.

---

<a id="7_bounded/1_iteration::def::unit"></a>`def::unit` << [1_base/1_products::def::system](../1_base/1_products.md#1_base/1_products::def::system)

**Definition (Starting block).**
For a positive integer $B \ge \Delta$, a starting block is a Cartesian product $H$ of graphs each having maximum degree at most $\Delta$, satisfying $B \le \bar{d}(H) \le B + \Delta$. No restrictions are imposed on the factor orders.

---

<a id="7_bounded/1_iteration::lem::start"></a>`lem::start` << [def::unit](#7_bounded/1_iteration::def::unit), [2_construction/5_compression::def::labels](../2_construction/5_compression.md#2_construction/5_compression::def::labels), [1_base/1_products::def::system](../1_base/1_products.md#1_base/1_products::def::system), [2_construction/1_stars::def::model](../2_construction/1_stars.md#2_construction/1_stars::def::model)

**Lemma (Initial rate on a starting block).**
For any power $Q \ge 2$ of two and finite field $F$ of order $Q$, every starting block $H$ of parameter $B$ admits a label pair $(P, \chi)$ in $F \times [B]$ with

$$
u_*(P, \chi) \ge \left(1 - \frac{5}{Q}\right) B.
$$

**Proof.**
Assign independent uniform pairs in $F \times [B]$ to all vertices. At a vertex of degree $k$, each neighbor has the same first label with probability $1 / Q$, and each unordered pair of distinct neighbors has the same joint label with probability $1 / (Q B)$. Discarding neighbors with unchanged first label and charging repetitions to unordered pairs gives an expected contribution of at least $k - k / Q - \binom{k}{2} / (Q B)$.

The degree of a uniform vertex is a sum of independent factor degrees in $[0, \Delta]$, whose variances sum to at most $\Delta \bar{d}(H)$ because $d_i^2 \le \Delta d_i$. Hence

$$
\mathbb{E}_x[d_H(x)^2] \le \bar{d}(H)^2 + \Delta \bar{d}(H) \le 4 B^2 + 2 B^2 = 6 B^2.
$$

Since $B \le \bar{d}(H) \le 2 B$, averaging gives $\mathbb{E}[u_*(P, \chi)] \ge B - 2 B / Q - 3 B / Q = (1 - 5 / Q) B$. Some deterministic pair attains at least this expectation. $\blacksquare$

---

<a id="7_bounded/1_iteration::thm::prefix"></a>`thm::prefix` << [def::unit](#7_bounded/1_iteration::def::unit), [1_base/1_products::def::seen](../1_base/1_products.md#1_base/1_products::def::seen), [1_base/1_products::def::system](../1_base/1_products.md#1_base/1_products::def::system)

**Theorem (Prefix labeling on powers of the field order).**
Fix $0 < \eta < 1 / 20$. There is a power $Q$ of two such that, for every integer $B \ge \Delta / \eta$ and every sufficiently large integer $j$, a product of any $Q^j$ starting blocks of parameter $B$ admits an open-neighborhood labeling $\psi$ with $L_\psi$ labels satisfying

$$
B Q^j \le L_\psi \le (1 + 4\eta) B Q^j, \qquad
e(\psi) \le 6\eta B Q^j.
$$

The threshold on $j$ depends only on $B, \Delta, \eta$ and not on the choice of starting blocks.

**Proof.**

1. **Parameters and stopping step.**
   Choose $Q \ge 100 / \eta$ a power of two and let $F$ be the field of order $Q$ from [fields](../2_construction/1_stars.md#2_construction/1_stars::lem::fields). Write $T = Q - 1$ and $\beta = \eta / 2$. For a large positive integer $\ell_0$, set

   $$
   m = Q^{\ell_0}, \qquad
   \alpha = \frac{1}{m}, \qquad
   \rho = 1 - \alpha, \qquad
   p = \frac{\alpha}{\rho (m - 1) \beta} = \frac{\alpha^2}{\rho^2 \beta}.
   $$

   Then $\rho = 1 / (1 + (m - 1) p \beta)$ as in [step](../2_construction/5_compression.md#2_construction/5_compression::thm::step). Take $\ell_0$ large enough that $p < 1$, $\rho \ge 1 / 2$, and $\alpha (1 + 4\eta) \le \eta$. Let $s$ be the first positive integer with $Q \rho^s \le 1 + 4\eta$. Minimality gives

   $$
   1 + 3\eta \le Q \rho^s \le 1 + 4\eta, \qquad
   s \le 1 + \frac{\log Q}{\alpha},
   $$

   since $\rho^t \le e^{-\alpha t}$ and $\rho (1 + 4\eta) \ge 1 + 3\eta$.

2. **Uniform slack and per-step loss.**
   At each compression step take $\tau_\nu = u_\nu / (T L_t)$ in [step](../2_construction/5_compression.md#2_construction/5_compression::thm::step). After $t$ steps, a product of $n_t$ starting blocks has second-alphabet size $L_t = B n_t \rho^t$ (holding at $t = 0$ with $n_0 = 1$). When a step uses $M = Q^{\ell_1}$ with $\ell_1 > \ell_0$, the number $\rho M$ is an integer, so the new second-alphabet size is exactly $\rho J L_t$ with $n_{t + 1} = J n_t$ and $J = m M$.

   For every input to a step with $0 \le t < s$, [labels](../2_construction/5_compression.md#2_construction/5_compression::def::labels) gives $u_* \le (B + \Delta) n_t \le (1 + \eta) B n_t$, whence

   $$
   \frac{u_*}{T L_t}
   \le \frac{1 + \eta}{T \rho^t}
   \le \frac{1 + \eta}{(1 - 1 / Q)(1 + 3\eta)}
   \le 1 - \beta,
   $$

   because $(1 - 1 / Q)(1 + 3\eta) \ge 1 + 2\eta$ and $(1 - \eta / 2)(1 + 2\eta) \ge 1 + \eta$. This verifies the rate bound of [step](../2_construction/5_compression.md#2_construction/5_compression::thm::step) at every stage.

   With $r = m T = T / \alpha$ and tolerance $\varepsilon = \alpha^2$ in [step](../2_construction/5_compression.md#2_construction/5_compression::thm::step), using $p \le 4 \alpha^2 / \beta$ bounds the loss coefficient by

   $$
   T p + r p \alpha + \binom{r}{2} p^2 + \alpha^2 \le C_0 \alpha^2, \qquad
   C_0 = \frac{8 T}{\beta} + \frac{8 T^2}{\beta^2} + 1.
   $$

   Increase $\ell_0$ at the outset so that $s C_0 T \alpha^2 \le \eta$, before selecting any extension exponents.

3. **Accumulated loss.**
   At level $0$, [start](#7_bounded/1_iteration::lem::start) gives $u_* \ge (1 - \eta) B$ per starting block. At level $t + 1$, summing input estimates and subtracting at most $C_0 \alpha^2 J T L_t$ costs at most $C_0 \alpha^2 T B$ per starting block because $L_t / n_t = B \rho^t \le B$. Induction gives $u_* \ge (1 - 2\eta) B n_s$ at level $s$. Taking $\psi = (P, \chi)$ gives $L_\psi = Q L_s = Q \rho^s B n_s$ and $u(\psi) \ge u_* \ge (1 - 2\eta) B n_s$, yielding both claimed bounds by step 1.

4. **All large exponents.**
   At each of the first $s - 1$ steps, fix one sufficiently large $\ell_1 > \ell_0$ permitted by [step](../2_construction/5_compression.md#2_construction/5_compression::thm::step); the uniformity over input graphs ensures the same step applies across every group of $J$ blocks. At the final step, let $\ell_1$ range over all sufficiently large integers. Then $\log_Q n_s$ equals a fixed integer plus this final $\ell_1$ and attains every sufficiently large integer $j$, including when $s = 1$. $\blacksquare$
