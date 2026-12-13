---
namespace: 6_examples/5_values
imports:
  - ../1_base/1_products.md
  - 2_trees.md
  - 4_bridge.md
---

# Prescribed density sequences for varying connected graphs

Combining trees with growing hubs and bridge graphs shows that allowing a connected base graph $G$ to vary with the dimension $n$ removes all restrictions on the limiting density $\mathcal{D}(G^{\square n})$.

---

<a id="6_examples/5_values::thm::values"></a>`thm::values` << [1_base/1_products::def::system](../1_base/1_products.md#1_base/1_products::def::system)

**Theorem (Prescribed density sequences for varying connected graphs).**

1. *(Uniform approximation.)* For every $\varepsilon > 0$, there exists an integer $n_0 \ge 2$ such that, for every $n \ge n_0$ and every real $r \ge 0$, there is a connected graph $G$ of order at least $n$ satisfying

   $$
   |\mathcal{D}(G^{\square n}) - r| < \varepsilon,
   $$

   and for $0 \le r \le 1$ one may take $G$ to be a tree.

2. *(Prescribed sequences.)* For every sequence of nonnegative reals $r_n \ge 0$, there exist connected graphs $G_n$ of order at least $\max(2, n)$ such that $\mathcal{D}(G_n^{\square n}) - r_n \to 0$, with $G_n$ a tree whenever $r_n \le 1$.

**Proof.**

1. **Uniform approximation.**
   We treat the intervals $[0, 1]$ and $[1, \infty)$ separately.

   - **Targets in $[0, 1]$.**
     For fixed $0 < r \le 1$, taking $a = (2 - r) / r \ge 1$ and $c = -\log(r / 2) > 0$ in [trees](2_trees.md#6_examples/2_trees::prop::trees) gives

     $$
     e^{-c} + \frac{1 - e^{-c}}{a} = \frac{r}{2} + \left(1 - \frac{r}{2}\right) \frac{r}{2 - r} = r,
     $$

     with trees of order growing quadratically in $n$. Choose an integer $k > 2 / \varepsilon$. Since the grid is finite, for all sufficiently large $n$ each grid point $1 / k, 2 / k, \dots, 1$ is approximated within $\varepsilon / 2$ by $\mathcal{D}(T^{\square n})$ for a tree $T$ of order at least $n$. Since every $r \in [0, 1]$ lies within $1 / k < \varepsilon / 2$ of one of these grid points, the triangle inequality covers all $r \in [0, 1]$ within $\varepsilon$.

   - **Targets in $[1, \infty)$.**
     For $r \ge 1$ and $n \ge 2$, define

     $$
     x = \frac{2 (r - 1) (2 n + 1) 2^n}{n}, \qquad
     m = n + \lceil x \rceil,
     $$

     and take $G = G_m$ from [bridge](4_bridge.md#6_examples/4_bridge::prop::bridge), which is connected of order $2 m \ge 2 n$. Setting $H = G_m^{\square n}$ and noting $n \le m - x < n + 1$, we have

     $$
     0 \le 1 + \frac{1 + \bar{d}(H)}{(2 n + 1) 2^n} - r
     = \frac{1 + n (m - x + 1) / 2}{(2 n + 1) 2^n}
     \le \frac{n + 2}{2^n}.
     $$

     Because the $o(1)$ error in [bridge](4_bridge.md#6_examples/4_bridge::prop::bridge) is uniform over $m \ge n$, both errors vanish uniformly in $r \ge 1$, giving a common threshold $n_0 \ge 2$ on all of $[0, \infty)$.

2. **Prescribed sequences.**
   For each $n \ge 1$, consider the infimum of $|\mathcal{D}(G^{\square n}) - r_n|$ over all connected graphs $G$ of order at least $\max(2, n)$ (restricted to trees when $r_n \le 1$; a path is always admissible, so the class is nonempty). By part 1, this infimum tends to $0$ as $n \to \infty$. Selecting at each $n$ an admissible graph $G_n$ whose error lies within $1 / (n + 1)$ of the infimum yields $\mathcal{D}(G_n^{\square n}) - r_n \to 0$. $\blacksquare$
