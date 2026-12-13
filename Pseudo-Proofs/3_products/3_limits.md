---
namespace: 3_products/3_limits
imports:
  - ../1_base/1_products.md
  - 2_repair.md
---

# Bounded-degree products, powers, grids, and mixed Hamming graphs

We establish the uniform bounded-degree limit for arbitrary Cartesian products (allowing varying factor orders, disconnected factors, and isolated vertices) and deduce its consequences for fixed graph powers, high-dimensional grids, and mixed Hamming graphs.

---

<a id="3_products/3_limits::prop::finite_cap"></a>`prop::finite_cap` << [1_base/1_products::def::system](../1_base/1_products.md#1_base/1_products::def::system)

**Proposition (Quantitative bounded-degree bounds).**
If every factor of a Cartesian product $H$ has maximum degree at most $\Delta \ge 1$, then for every $\varepsilon > 0$ and every integer $k \ge 1$,

$$
\frac{t_H}{t_H + \Delta} \le \mathcal{D}(H)
\le 1 + \varepsilon + C_{\varepsilon, k} t_H \left(\frac{\Delta}{t_H}\right)^k,
$$

where $C_{\varepsilon, k} > 0$ is the constant from [partial](2_repair.md#3_products/2_repair::thm::partial).

**Proof.**
Moving along an edge of $H$ changes only one factor degree, by at most $\Delta$, so part 2 of [weight](../1_base/1_products.md#1_base/1_products::lem::weight) with $A = V(H)$ and $D = \Delta$ gives $g(H) \ge 1 / (t_H + \Delta)$. For the upper bound, part 1 of [bounds](2_repair.md#3_products/2_repair::lem::bounds) gives the grouping hypothesis with $D = \Delta$, and applying [partial](2_repair.md#3_products/2_repair::thm::partial) with $A = H$ and $B$ the one-vertex graph with $S = V(B)$ (so $g(B; S) = \pi_B(S) = 1$) gives the upper estimate on $g(H)$. Multiplying both inequalities by $t_H$ yields the claim. $\blacksquare$

---

<a id="3_products/3_limits::thm::mixed"></a>`thm::mixed` << [1_base/1_products::def::system](../1_base/1_products.md#1_base/1_products::def::system)

**Theorem (Uniform limit for bounded-degree products).**
For each fixed $\Delta \ge 1$ and every $\varepsilon > 0$, there exists $\Lambda_0 > 0$ such that, for every Cartesian product $H = G_1 \square \cdots \square G_n$ in which each factor has maximum degree at most $\Delta$ and $\Lambda \ge \Lambda_0$,

$$
|\mathcal{D}(H) - 1| < \varepsilon.
$$

**Proof.**
Take $k = 2$ and tolerance $\varepsilon / 2$ in [finite_cap](#3_products/3_limits::prop::finite_cap). For fixed $\Delta \ge 1$, as $\Lambda \to \infty$ we have $t_H / (t_H + \Delta) \to 1$ and $C_{\varepsilon / 2, 2} \Delta^2 / t_H \to 0$ uniformly over all products with factor maximum degrees at most $\Delta$, regardless of the number and orders of the factors. Choosing $\Lambda_0$ large enough that $\Delta / (1 + \Lambda_0 + \Delta) < \varepsilon$ and $C_{\varepsilon / 2, 2} \Delta^2 / (1 + \Lambda_0) < \varepsilon / 2$ gives $|\mathcal{D}(H) - 1| < \varepsilon$ whenever $\Lambda \ge \Lambda_0$. $\blacksquare$

---

<a id="3_products/3_limits::cor::powers"></a>`cor::powers` << [1_base/1_products::def::system](../1_base/1_products.md#1_base/1_products::def::system)

**Corollary (Fixed graph powers and high-dimensional grids).**

1. For every fixed finite nonempty simple graph $G$,

   $$
   \mathcal{D}(G^{\square n}) = \frac{(1 + n \bar{d}(G)) \gamma(G^{\square n})}{|V(G)|^n} \longrightarrow 1 \qquad (n \to \infty),
   $$

   and if $|E(G)| > 0$, then

   $$
   \gamma(G^{\square n}) \sim \frac{|V(G)|^{n + 1}}{2 n |E(G)|} \qquad (n \to \infty).
   $$

2. Uniformly over all paths $P_{m_1}, \dots, P_{m_n}$ of orders $m_1, \dots, m_n \ge 2$ as $n \to \infty$,

   $$
   \gamma(P_{m_1} \square \cdots \square P_{m_n})
   \sim \frac{\prod_{i=1}^n m_i}{1 + 2 \sum_{i=1}^n (1 - 1 / m_i)}.
   $$

**Proof.**

1. **Fixed graph powers.**
   If $G$ is edgeless, then $\gamma(G^{\square n}) = |V(G)|^n$ and $\mathcal{D}(G^{\square n}) = 1$ for all $n$. Otherwise $\bar{d}(G) = 2 |E(G)| / |V(G)| > 0$, so $n \bar{d}(G) \to \infty$ while $\Delta_G$ is fixed; applying [mixed](#3_products/3_limits::thm::mixed) with $\Delta = \max(1, \Delta_G)$ gives $\mathcal{D}(G^{\square n}) \to 1$, and substituting $\bar{d}(G)$ gives the leading asymptotic since $1 + n \bar{d}(G) \sim n \bar{d}(G)$.

2. **High-dimensional grids.**
   Each path $P_{m_i}$ ($m_i \ge 2$) has maximum degree at most $2$ and average degree $2(1 - 1 / m_i) \ge 1$, so $\Lambda \ge n \to \infty$. Applying [mixed](#3_products/3_limits::thm::mixed) with $\Delta = 2$ yields the uniform asymptotic. $\blacksquare$

---

<a id="3_products/3_limits::cor::hamming"></a>`cor::hamming` << [1_base/1_products::def::system](../1_base/1_products.md#1_base/1_products::def::system)

**Corollary (Mixed Hamming graphs).**
Let $H = K_{q_1} \square \cdots \square K_{q_n}$ be a product of complete graphs ($q_i \ge 1$) and set $D = \max_{1 \le i \le n} (q_i - 1)$, with $D = 0$ for the empty product.

1. For every $\varepsilon > 0$, if $D \ge 1$, then

   $$
   1 \le \mathcal{D}(H) \le \frac{t_H}{t_H - D} \left(1 + \varepsilon + C_{\varepsilon, 2} \frac{D}{t_H - D} \cdot \frac{D}{1 + D}\right),
   $$

   where $C_{\varepsilon, 2}$ is the constant from [partial](2_repair.md#3_products/2_repair::thm::partial).
2. Along any sequence of mixed Hamming graphs with $D / t_H \to 0$, one has $\mathcal{D}(H) \to 1$.

**Proof.**

1. **Quantitative bound.**
   Every product $H = K_{q_1} \square \cdots \square K_{q_n}$ is regular of degree $t_H - 1$, so every closed neighborhood has size $t_H$ and counting gives $\mathcal{D}(H) \ge 1$.

   When $D \ge 1$, reserve one complete factor of order $1 + D$ as $B$ and let $A$ be the product of the remaining factors. Then $t_H \ge 1 + D > D$ and $t_A = t_H - D \ge 1$, every factor of $A$ has maximum degree at most $D$ (giving the grouping hypothesis by part 1 of [bounds](2_repair.md#3_products/2_repair::lem::bounds)), and $g(B) = 1 / (1 + D)$. Applying [partial](2_repair.md#3_products/2_repair::thm::partial) with $S = V(B)$ and $k = 2$ and multiplying by $t_H$ yields the displayed inequality.

2. **Asymptotic limit.**
   If $D = 0$, then $\mathcal{D}(H) = 1$ identically. Along any sequence with $D / t_H \to 0$, eventually $t_H > D$, $t_H / (t_H - D) \to 1$, and $D / (t_H - D) \to 0$, so part 1 yields $\limsup \mathcal{D}(H) \le 1 + \varepsilon$ for every $\varepsilon > 0$. Letting $\varepsilon \downarrow 0$ gives $\mathcal{D}(H) \to 1$. $\blacksquare$
