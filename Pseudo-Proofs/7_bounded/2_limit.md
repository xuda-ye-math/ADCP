---
namespace: 7_bounded/2_limit
imports:
  - ../1_base/1_products.md
  - 1_iteration.md
---

# Alternative bounded-degree limit via cube repair

Combining the fixed-scale prefix labeling with the coarse cube cover on a suffix of mean degree at least $\theta \Lambda$ provides a self-contained second proof of the uniform bounded-degree limit.

---

<a id="7_bounded/2_limit::thm::products"></a>`thm::products` << [1_base/1_products::def::system](../1_base/1_products.md#1_base/1_products::def::system)

**Theorem (Uniform domination limit for bounded degrees).**
For each fixed real $\Delta \ge 1$ and every $\varepsilon > 0$, there exists a threshold $\Lambda_0 > 0$ such that every Cartesian product $H = G_1 \square \cdots \square G_n$ with $\Delta_{G_i} \le \Delta$ for all $i$ and $\Lambda \ge \Lambda_0$ satisfies

$$
\left|(1 + \Lambda) \frac{\gamma(H)}{\prod_{i=1}^n |V(G_i)|} - 1\right| < \varepsilon.
$$

**Proof.**
Replacing $\Delta$ by the integer $\lceil \Delta \rceil \ge 1$ preserves the degree bound $\Delta_{G_i} \le \Delta$, so we may assume $\Delta$ is a positive integer.

1. **Lower bound.**
   By part 2 of [weight](../1_base/1_products.md#1_base/1_products::lem::weight) with $A = V(H)$ and $D = \Delta$, we have $\mathcal{D}(H) \ge (1 + \Lambda) / (1 + \Lambda + \Delta)$, which tends to $1$ uniformly as $\Lambda \to \infty$.

2. **Prefix partition.**
   Fix $0 < \eta < 1 / 20$ and set $\theta = \sqrt{\eta}$. Let $Q$ be given by [prefix](1_iteration.md#7_bounded/1_iteration::thm::prefix), and fix an integer $B_*$ satisfying

   $$
   B_* - \Delta \ge \frac{\Delta}{\eta}, \qquad
   \frac{\Delta + 1}{B_*} \le \eta.
   $$

   For sufficiently large $\Lambda$, choose an integer $j \ge 0$ with

   $$
   B_* Q^j \le (1 - \theta) \Lambda < Q B_* Q^j, \qquad
   B = \left\lfloor \frac{(1 - \theta) \Lambda}{Q^j} \right\rfloor - \Delta.
   $$

   Then $B$ belongs to the fixed finite integer interval $[B_* - \Delta, Q B_*]$. Since $j \to \infty$ as $\Lambda \to \infty$, we simultaneously exceed the prefix thresholds of [prefix](1_iteration.md#7_bounded/1_iteration::thm::prefix) for all such $B$. Moreover, subtracting at most $(\Delta + 1) Q^j \le \eta (1 - \theta) \Lambda$ gives

   $$
   (1 - \theta - \eta) \Lambda \le B Q^j, \qquad
   (B + \Delta) Q^j \le (1 - \theta) \Lambda.
   $$

   Greedily collect successive factors until their average degrees sum to at least $B$, repeating $Q^j$ times. Each group has average degree in $[B, B + \Delta]$, forming $Q^j$ starting blocks<sup>[unit](1_iteration.md#7_bounded/1_iteration::def::unit)</sup> whose product we call $A$; denote the product of the remaining factors by $B'$.

3. **Repair and normalization.**
   The suffix $B'$ has total average degree at least $\theta \Lambda$, so [coarse](../1_base/1_products.md#1_base/1_products::lem::coarse) yields $g(B') \le 4 \Delta / (\theta \Lambda)$. Taking the labeling $\psi$ of $A$ from [prefix](1_iteration.md#7_bounded/1_iteration::thm::prefix) (with $L_\psi \ge B Q^j$ and $e(\psi) \le 6\eta B Q^j$) and applying [repair](../1_base/1_products.md#1_base/1_products::lem::repair) gives

   $$
   \begin{aligned}
   \mathcal{D}(H) = (1 + \Lambda) g(A \square B')
   &\le (1 + \Lambda) \left(\frac{1}{B Q^j} + 6\eta \frac{4 \Delta}{\theta \Lambda}\right) \\
   &\le (1 + \Lambda^{-1}) \left(\frac{1}{1 - \theta - \eta} + \frac{24 \Delta \eta}{\theta}\right).
   \end{aligned}
   $$

   For fixed $\Delta$, the parenthesized factor tends to $1$ as $\eta \downarrow 0$. Choosing $\eta$ sufficiently small and then $\Lambda_0$ sufficiently large completes the proof. $\blacksquare$

---

<a id="7_bounded/2_limit::cor::powers"></a>`cor::powers` << [1_base/1_products::def::system](../1_base/1_products.md#1_base/1_products::def::system)

**Corollary (Asymptotic domination of fixed graph powers).**
For every fixed finite nonempty simple graph $G$,

$$
\lim_{n \to \infty} \frac{(1 + n \bar{d}(G)) \gamma(G^{\square n})}{|V(G)|^n} = 1,
$$

and if $|E(G)| > 0$, then $\gamma(G^{\square n}) \sim |V(G)|^{n + 1} / (2 n |E(G)|)$.

**Proof.**
If $G$ is edgeless, every vertex is required and $\mathcal{D}(G^{\square n}) = 1$. Otherwise $\bar{d}(G) = 2 |E(G)| / |V(G)| > 0$; applying [products](#7_bounded/2_limit::thm::products) with $\Lambda = n \bar{d}(G)$ and $\Delta = \Delta_G$ gives the limit and leading asymptotic. $\blacksquare$

---

<a id="7_bounded/2_limit::cor::paths"></a>`cor::paths` << [1_base/1_products::def::system](../1_base/1_products.md#1_base/1_products::def::system)

**Corollary (Uniform high-dimensional grids).**
For arbitrary paths $P_{m_1}, \dots, P_{m_n}$ of orders $m_1, \dots, m_n \ge 2$, uniformly as $n \to \infty$,

$$
\gamma(P_{m_1} \square \cdots \square P_{m_n})
\sim \frac{\prod_{i=1}^n m_i}{1 + 2 \sum_{i=1}^n (1 - 1 / m_i)}
\sim \frac{\prod_{i=1}^n m_i}{2 \sum_{i=1}^n (1 - 1 / m_i)}.
$$

In particular, $\gamma(P_3^{\square n}) \sim 3^{n + 1} / (4 n)$.

**Proof.**
Each path $P_m$ has maximum degree at most $2$ and average degree $\bar{d}(P_m) = 2 (1 - 1 / m) \ge 1$, so $\Lambda \ge n$. Applying [products](#7_bounded/2_limit::thm::products) with $\Delta = 2$ gives the first asymptotic directly, and $\Lambda / (1 + \Lambda) \to 1$ uniformly yields the equivalent leading-order form. $\blacksquare$
