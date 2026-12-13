---
namespace: 6_examples/2_trees
imports:
  - ../1_base/1_products.md
  - ../3_products/2_repair.md
  - ../4_bounds/3_lower.md
  - ../4_bounds/2_upper.md
  - ../3_products/3_limits.md
---

# Trees with growing hubs

A sequence of trees can maintain a uniformly bounded degree second moment while achieving any limit density in $(0, 1]$ on its Cartesian powers.

---

<a id="6_examples/2_trees::prop::trees"></a>`prop::trees` << [1_base/1_products::def::system](../1_base/1_products.md#1_base/1_products::def::system), [3_products/2_repair::def::moments](../3_products/2_repair.md#3_products/2_repair::def::moments)

**Proposition (Trees with one growing hub).**
Fix $a, c > 0$ and choose positive integers $m \sim 2 a n$ and $N \sim n m / c$. For all sufficiently large $n$, join the center of a star on $m$ vertices by a single edge to an endpoint of a disjoint path on $N - m$ vertices. The resulting tree $T_n$ has uniformly bounded degree second moment and satisfies

$$
\mathcal{D}(T_n^{\square n}) \longrightarrow e^{-c} + (1 - e^{-c}) \min(1, 1 / a) \qquad (n \to \infty).
$$

**Proof.**

1. **Moments and typical words.**
   The star center has degree $m$ and all other vertices have degree at most $2$, so $\bar{d}(T_n) = 2 - 2 / N$ and $\mathbb{E}[d_{T_n}^2] \le 4 + m^2 / N = O_{a, c}(1)$. For $H = T_n^{\square n}$, we have $\bar{d}(H) = n (2 - 2 / N) \sim 2 n$ and $E_2(H) = O_{a, c}(n)$. Setting $h = (1 + \bar{d}(H))^{3 / 4}$ in [typical](../4_bounds/3_lower.md#4_bounds/3_lower::def::typical), the atypical fraction vanishes by part 1 of [typical_mass](../4_bounds/3_lower.md#4_bounds/3_lower::lem::typical_mass). Let $\mathcal{E}$ be the event that a uniform word has at least one letter adjacent to the star center (including the attached path endpoint), so

   $$
   \mathbb{P}(\mathcal{E}) = 1 - (1 - m / N)^n \longrightarrow 1 - e^{-c}.
   $$

2. **Lower bound.**
   Define weights $w(\mathbf{x})$ on $V(H)$ by

   $$
   w(\mathbf{x}) =
   \begin{cases}
   0, & \mathbf{x} \text{ atypical}, \\
   \dfrac{1}{1 + \bar{d}(H) + 2h}, & \mathbf{x} \text{ typical and } \mathbf{x} \notin \mathcal{E}, \\
   \min\left(\dfrac{1}{1 + \bar{d}(H) + 2h}, \dfrac{1}{m}\right), & \mathbf{x} \text{ typical and } \mathbf{x} \in \mathcal{E}.
   \end{cases}
   $$

   A center without a letter of degree exceeding $h$ covers weight at most $1$ by part 2 of [typical_mass](../4_bounds/3_lower.md#4_bounds/3_lower::lem::typical_mass). Because $m > h > 2$ eventually, any other center reaching a typical word contains exactly one star center and must change it, covering at most $m$ typical words, all lying in $\mathcal{E}$. Thus part 1 of [weight](../1_base/1_products.md#1_base/1_products::lem::weight) applies, and multiplying $\mathbb{E}[w]$ by $1 + \bar{d}(H)$ yields the lower limit since $(1 + \bar{d}(H)) / (1 + \bar{d}(H) + 2h) \to 1$ and $(1 + \bar{d}(H)) / m \to 1 / a$.

3. **Upper bound.**
   For $a \le 1$, [upper](../4_bounds/2_upper.md#4_bounds/2_upper::thm::upper) with a sufficiently large constant $R$ gives $\limsup \mathcal{D}(H) \le 1$. For $a > 1$, select every word whose first star letter (counting the center among the $m$ star vertices) is the star center, covering all words having a star letter via that first coordinate, and cover the remaining words (which induce $P_{N - m}^{\square n}$) by a minimum dominating set. Summing the geometric series gives

   $$
   g(H)
   \le \sum_{i=1}^n \left(1 - \frac{m}{N}\right)^{i - 1} \frac{1}{N} + \left(1 - \frac{m}{N}\right)^n g(P_{N - m}^{\square n})
   = \frac{1 - (1 - m / N)^n}{m} + \left(1 - \frac{m}{N}\right)^n g(P_{N - m}^{\square n}).
   $$

   Since $g(P_{N - m}^{\square n}) \sim 1 / (2 n)$ by part 2 of [powers](../3_products/3_limits.md#3_products/3_limits::cor::powers), multiplying by $1 + \bar{d}(H) \sim 2 n$ yields the matching upper limit. $\blacksquare$
