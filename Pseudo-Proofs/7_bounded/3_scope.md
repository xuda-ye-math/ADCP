---
namespace: 7_bounded/3_scope
imports:
  - ../1_base/1_products.md
  - 2_limit.md
---

# Degree tails and moment scope

Edge truncation gives the upper bound $\limsup \mathcal{D}(H) \le 1$ under a vanishing degree-tail condition. A sufficient additional condition for full convergence is that the maximum neighbor degree divided by $\bar{d}(H)$ tend to zero in probability. A simple varying-tree example shows that a uniformly bounded degree second moment alone does not prevent $\limsup \mathcal{D}(H) < 1$.

---

<a id="7_bounded/3_scope::def::tails"></a>`def::tails` << [1_base/1_products::def::system](../1_base/1_products.md#1_base/1_products::def::system)

**Definition (Degree tails and neighbor-degree jumps).**
Consider a sequence of Cartesian products $H = G_1 \square \cdots \square G_n$ with $\bar{d}(H) \to \infty$, and let $X_i$ be independent uniform vertices of $G_i$. For a threshold $D > 0$, define the degree tail sum

$$
\mathcal{T}(D) = \sum_{i=1}^n \mathbb{E}\bigl[d_{G_i}(X_i) \mathbf{1}_{\{d_{G_i}(X_i) > D\}}\bigr],
$$

and write $J_{\max}(X)$ for the maximum of $d_{G_i}(y)$ over all $1 \le i \le n$ and all neighbors $y$ of $X_i$ in $G_i$ (taking the empty maximum to be $0$).

---

<a id="7_bounded/3_scope::thm::tails"></a>`thm::tails` << [def::tails](#7_bounded/3_scope::def::tails), [1_base/1_products::def::system](../1_base/1_products.md#1_base/1_products::def::system)

**Theorem (Sufficient conditions via tails and neighbor jumps).**

1. If $\lim_{D \to \infty} \limsup_{\bar{d}(H) \to \infty} \mathcal{T}(D) / \bar{d}(H) = 0$, then $\limsup \mathcal{D}(H) \le 1$.
2. If $J_{\max}(X) / \bar{d}(H) \to 0$ in probability, then $\liminf \mathcal{D}(H) \ge 1$.

**Proof.**

1. **Edge deletion at high-degree vertices.**
   For $0 < \delta < 1 / 2$, choose a fixed integer $D \ge 1$ with $\mathcal{T}(D) \le \delta \bar{d}(H)$ eventually. In each factor $G_i$, delete every edge incident to a vertex of degree exceeding $D$, keeping all vertices intact. The spanning subgraph $H'$ obtained as the Cartesian product of the edge-deleted factors has average degree $\bar{d}(H') \ge \bar{d}(H) - 2 \mathcal{T}(D) \ge (1 - 2\delta) \bar{d}(H)$, and every dominating set of $H'$ dominates $H$. Applying [products](2_limit.md#7_bounded/2_limit::thm::products) with cap $D$ gives

   $$
   \mathcal{D}(H) \le \frac{1 + \bar{d}(H)}{1 + \bar{d}(H')} \mathcal{D}(H'), \qquad
   \limsup \mathcal{D}(H) \le \frac{1}{1 - 2\delta}.
   $$

   Letting $\delta \downarrow 0$ proves part 1.

2. **Dual weights away from large jumps.**
   Fix $\delta > 0$ and let $A$ be the set of words $\mathbf{x} \in V(H)$ with $J_{\max}(\mathbf{x}) \le \delta \bar{d}(H)$. For $\mathbf{x} \in A$ and $\mathbf{y} \in N_H[\mathbf{x}]$, moving along an edge replaces one coordinate degree by at most $\delta \bar{d}(H)$, so $d_H(\mathbf{y}) \le d_H(\mathbf{x}) + \delta \bar{d}(H)$. Applying part 2 of [weight](../1_base/1_products.md#1_base/1_products::lem::weight) gives

   $$
   \mathcal{D}(H) \ge \mathbb{P}(X \in A)^2 \frac{1 + \bar{d}(H)}{1 + \bar{d}(H) + \delta \bar{d}(H)}.
   $$

   Since $\mathbb{P}(X \in A) \to 1$, we obtain $\liminf \mathcal{D}(H) \ge 1 / (1 + \delta)$, and letting $\delta \downarrow 0$ proves part 2. $\blacksquare$

---

<a id="7_bounded/3_scope::cor::moments"></a>`cor::moments` << [def::tails](#7_bounded/3_scope::def::tails), [1_base/1_products::def::system](../1_base/1_products.md#1_base/1_products::def::system)

**Corollary (Higher-moment sufficiency).**
Assume $\bar{d}(H) \to \infty$. If there exist constants $\varepsilon > 0$ and $C > 0$ such that

$$
\sum_{i=1}^n \mathbb{E}\bigl[d_{G_i}(X_i)^{2 + \varepsilon}\bigr] \le C \bar{d}(H)
$$

eventually along the sequence, then $\mathcal{D}(H) \to 1$.

**Proof.**
For every $D > 0$, Markov's bound gives $\mathcal{T}(D) \le C \bar{d}(H) / D^{1 + \varepsilon}$. Counting in each factor the neighbors of all vertices of degree exceeding $D$ and taking a union bound also yields $\mathbb{P}(J_{\max}(X) > D) \le \mathcal{T}(D)$. Setting $D = \delta \bar{d}(H)$ gives $\mathbb{P}(J_{\max}(X) > \delta \bar{d}(H)) \le C \delta^{-1 - \varepsilon} \bar{d}(H)^{-\varepsilon} \to 0$ for every fixed $\delta > 0$. Both parts of [tails](#7_bounded/3_scope::thm::tails) now apply and yield $\mathcal{D}(H) \to 1$. $\blacksquare$

---

<a id="7_bounded/3_scope::prop::trees"></a>`prop::trees` << [1_base/1_products::def::system](../1_base/1_products.md#1_base/1_products::def::system)

**Proposition (A varying tree with bounded second moment).**
There exist trees $T_n$ with uniformly bounded degree second moment and $\bar{d}(T_n) \to 2$ such that

$$
\limsup_{n \to \infty} \mathcal{D}(T_n^{\square n}) \le \frac{1}{2} + e^{-1} < 1.
$$

**Proof.**

1. **Construction.**
   For $n \ge 2$, join the center of a star on $4 n$ vertices by a single edge to an endpoint of a disjoint path on $4 n (n - 1)$ vertices (taking $T_1 = K_2$). The resulting tree $T_n$ has $4 n^2$ vertices and average degree $2 - 2 / (4 n^2)$. Its star center has degree $4 n$ and all other vertices have degree at most $2$, so $\mathbb{E}[d_{T_n}^2] \le (4 n)^2 / (4 n^2) + 4 = 8$.

2. **Covering bound.**
   Select every word containing the star center in at least one coordinate (relative size at most $n / (4 n^2) = 1 / (4 n)$ by a union bound). Every word containing any star vertex either belongs to this set or reaches it by one coordinate move. The remaining words induce $P_{4 n (n - 1)}^{\square n}$, which we cover with a minimum dominating set:

   $$
   g(T_n^{\square n})
   \le \frac{1}{4 n} + \left(1 - \frac{1}{n}\right)^n g\bigl(P_{4 n (n - 1)}^{\square n}\bigr).
   $$

   By [paths](2_limit.md#7_bounded/2_limit::cor::paths), $g(P_{4 n (n - 1)}^{\square n}) \sim 1 / (2 n)$. Multiplying by $1 + n \bar{d}(T_n) \sim 2 n$ and using $(1 - 1 / n)^n \to e^{-1}$ yields $\limsup \mathcal{D}(T_n^{\square n}) \le 1 / 2 + e^{-1} < 1$. $\blacksquare$
