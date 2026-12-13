---
namespace: 3_products/1_prefix
imports:
  - ../1_base/1_products.md
  - ../2_construction/1_stars.md
  - ../2_construction/5_compression.md
---

# Iteration to arbitrary mean degree

Because the block count $J$ in a single compression step does not depend on the second-alphabet size $L$, iterating the compression a fixed number of times yields near-tight open-neighborhood labelings for products of admissible blocks at arbitrarily large scale $b$.

---

<a id="3_products/1_prefix::def::block"></a>`def::block` << [1_base/1_products::def::system](../1_base/1_products.md#1_base/1_products::def::system)

**Definition (Admissible block).**
For a positive integer $b \ge 1$, call a graph $H$ admissible at scale $b$ if

$$
b \le \bar{d}(H) \le 2b \qquad \text{and} \qquad \mathbb{E}_x[d_H(x)^2] \le 6b^2,
$$

where $d_H(x)$ is evaluated at a uniform vertex $x \in V(H)$.

---

<a id="3_products/1_prefix::lem::initial"></a>`lem::initial` << [def::block](#3_products/1_prefix::def::block), [2_construction/1_stars::def::model](../2_construction/1_stars.md#2_construction/1_stars::def::model), [2_construction/5_compression::def::labels](../2_construction/5_compression.md#2_construction/5_compression::def::labels), [1_base/1_products::def::system](../1_base/1_products.md#1_base/1_products::def::system)

**Lemma (Initial two-part labeling).**
Let $F$ be a finite field of order $Q$ (a power of two) from [fields](../2_construction/1_stars.md#2_construction/1_stars::lem::fields), and let $b \ge 1$ be an integer. Every graph $H$ admissible at scale $b$ admits a label pair $(P, \chi)$ in $F \times [b]$ with

$$
u_*(P, \chi) \ge \left(1 - \frac{5}{Q}\right) b.
$$

**Proof.**
Assign independent uniform pairs in $F \times [b]$ to all vertices of $H$. At a vertex of degree $k$, discard neighbors having the same first label and subtract at most $\binom{j}{2}$ repetitions for each joint label occurring $j$ times among the remaining neighbors. Each neighbor is discarded with probability $1 / Q$, and each unordered pair of neighbors receives the same joint label with probability $1 / (Q b)$ before discarding. Thus the expected contribution of a vertex of degree $k$ is at least $k - k / Q - \binom{k}{2} / (Q b)$. Averaging over $x$ and applying [block](#3_products/1_prefix::def::block) gives

$$
\mathbb{E}[u_*(P, \chi)]
\ge \bar{d}(H) - \frac{\bar{d}(H)}{Q} - \frac{\mathbb{E}_x[d_H(x)^2]}{2 Q b}
\ge b - \frac{2b}{Q} - \frac{3b}{Q}
= \left(1 - \frac{5}{Q}\right) b.
$$

Some deterministic realization attains at least this expectation. $\blacksquare$

---

<a id="3_products/1_prefix::lem::reduce"></a>`lem::reduce` << [2_construction/1_stars::def::model](../2_construction/1_stars.md#2_construction/1_stars::def::model), [2_construction/5_compression::def::labels](../2_construction/5_compression.md#2_construction/5_compression::def::labels), [1_base/1_products::def::system](../1_base/1_products.md#1_base/1_products::def::system)

**Lemma (Block compression at prescribed loss).**
Fix a finite field $F$ of order $Q$ (a power of two) from [fields](../2_construction/1_stars.md#2_construction/1_stars::lem::fields) with $T = Q - 1$, together with $\sigma > 0$ and $0 < \beta < 1$. There exist positive integers $J, J'$ and a real number $0 < \alpha < 1$ with $J' \le (1 - \alpha) J$ such that the following holds.

For every integer $L \ge 1$, every $0 < \tau \le 1 - \beta$, and any $J$ graphs each carrying a label pair in $F \times [L]$ with $u_* \ge \tau T L$, their Cartesian product carries a label pair $(P', \chi')$ in $F \times [J' L]$ satisfying

$$
u_*(P', \chi') \ge (\tau - \sigma \alpha) J T L.
$$

**Proof.**

1. **Choice of parameters and extension order.**
   Take $m > 2$ to be a large power of $Q$ and set

   $$
   p = \frac{1}{(m - 1)^2}, \qquad
   \rho = \frac{1}{1 + (m - 1) p \beta}, \qquad
   \alpha = 1 - \rho = \frac{\beta}{m - 1 + \beta}.
   $$

   Since $r = m T$, we have $T p + r p (1 - \rho) + \binom{r}{2} p^2 = O_Q(m^{-2})$, whereas $\alpha = \Theta_{Q, \beta}(m^{-1})$. Choose $m$ large enough that this sum is less than $\sigma \alpha / 2$, and apply [step](../2_construction/5_compression.md#2_construction/5_compression::thm::step) with tolerance $\varepsilon = \sigma \alpha / 2$ to fix a single sufficiently large extension order $M = Q^{\ell_1}$, independently of $L$ and $\tau$.

2. **Uniform thinning and compression bound.**
   Set $J = m M$ and $J' = m \lfloor \rho M \rfloor$, so $1 \le J' \le (1 - \alpha) J$ for large $M$. Taking uniform rates $\tau_\nu = \tau$ in [implementation](../2_construction/5_compression.md#2_construction/5_compression::def::implementation) is admissible because $0 < \tau \le 1 - \beta$ and $\tau T L \le u_\nu$ for every block $\nu$. By [step](../2_construction/5_compression.md#2_construction/5_compression::thm::step), the product admits a label pair $(P', \chi')$ in $F \times [J' L]$ with $u_*(P', \chi') \ge (\tau - \sigma \alpha) J T L$. $\blacksquare$

---

<a id="3_products/1_prefix::thm::uniform"></a>`thm::uniform` << [def::block](#3_products/1_prefix::def::block), [1_base/1_products::def::system](../1_base/1_products.md#1_base/1_products::def::system), [1_base/1_products::def::seen](../1_base/1_products.md#1_base/1_products::def::seen)

**Theorem (Uniform prefix labeling).**
For every $0 < \eta < 1 / 4$, there exists an integer $N_1 \ge 1$ such that, for every integer $b \ge 1$, the Cartesian product of any $N_1$ admissible blocks at scale $b$ admits a labeling $\psi$ with $L_\psi$ labels satisfying

$$
u(\psi) \ge (1 - 2\eta) N_1 b, \qquad
L_\psi \le (1 + \eta) N_1 b.
$$

**Proof.**

1. **Parameters and inductive invariant.**
   Choose $Q \ge 8 / \eta$ to be a power of two, let $F$ have order $Q$ by [fields](../2_construction/1_stars.md#2_construction/1_stars::lem::fields), put $T = Q - 1$, $a = 1 - 2\eta$, and $\sigma = \eta / T$, and apply [reduce](#3_products/1_prefix::lem::reduce) with $\beta = \eta$ to obtain $J, J', \alpha$.

   Consider the following property for positive integers $(n, \ell)$: for every integer $b \ge 1$ and every product of $n$ admissible blocks at scale $b$, there exists a label pair $(P, \chi)$ in $F \times [\ell b]$ with

   <a id="3_products/1_prefix::ineq::induction"></a>`ineq::induction (?n)`
   $$
   u_*(P, \chi) \ge (a n + \sigma T \ell) b.
   $$

   This holds at $(n, \ell) = (1, 1)$ by [initial](#3_products/1_prefix::lem::initial), because $a + \sigma T = 1 - \eta$ and $5 / Q < \eta$.

2. **Inductive compression step.**
   Suppose [induction](#3_products/1_prefix::ineq::induction) holds at $(n, \ell)$ with $T \ell > n$, and put $\tau = a n / (T \ell) + \sigma$. Then

   $$
   0 < \tau \le a + \sigma \le 1 - \eta.
   $$

   Partitioning $J n$ admissible blocks into $J$ groups of $n$ and applying [reduce](#3_products/1_prefix::lem::reduce) with $L = \ell b$ gives a label pair in $F \times [J' \ell b]$ whose $u_*$-count is at least

   $$
   (\tau - \sigma \alpha) J T \ell b
   = \bigl(a J n + \sigma T (1 - \alpha) J \ell\bigr) b
   \ge (a J n + \sigma T J' \ell) b,
   $$

   so [induction](#3_products/1_prefix::ineq::induction) holds at $(J n, J' \ell)$.

3. **Termination and final label count.**
   Each step multiplies $T \ell / n$ by $J' / J \le 1 - \alpha$, so after finitely many steps we reach $T \ell \le n$ with a final block count $N_1 = n$ independent of $b$. Taking $\psi = (P, \chi)$ gives $u(\psi) \ge u_*(P, \chi) \ge a N_1 b$ by [labels](../2_construction/5_compression.md#2_construction/5_compression::def::labels) and [induction](#3_products/1_prefix::ineq::induction), with label count

   $$
   L_\psi = Q \ell b = \left(1 + \frac{1}{T}\right) T \ell b \le (1 + \eta) N_1 b,
   $$

   proving both bounds. $\blacksquare$
