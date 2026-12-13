---
namespace: 5_criterion/1_surplus
imports:
  - ../1_base/1_products.md
  - ../3_products/2_repair.md
  - ../4_bounds/3_lower.md
---

# Factor-level open-neighborhood surplus

Under a second-moment gap excluding low-degree obstructions, the only remaining mechanism that can prevent $\mathcal{D}(H)$ from converging to $1$ is a subset of high-degree letters in individual factors whose open neighborhoods cover disproportionately many words relative to the product scale $1 + \bar{d}(H)$.

---

<a id="5_criterion/1_surplus::def::surplus"></a>`def::surplus` << [1_base/1_products::def::system](../1_base/1_products.md#1_base/1_products::def::system)

**Definition (Factor-level surplus functional).**
For $S \subseteq V(G_i)$, write $N_i(S) = \{v \in V(G_i) : v \sim_{G_i} u \text{ for some } u \in S\}$ for its open neighborhood. For real $r > 0$ and $\delta \ge 0$, define

$$
a_i(r) = \max_{S \subseteq V(G_i)} \frac{|N_i(S)| - r |S|}{|V(G_i)|}, \qquad
\mathcal{S}_H(r) = \sum_{i=1}^n a_i(r), \qquad
\mathcal{S}_\delta(H) = \mathcal{S}_H\bigl((1 + \delta)(1 + \bar{d}(H))\bigr).
$$

Each maximum exists by finiteness and lies in $[0, 1]$, by taking $S = \varnothing$ and noting $|N_i(S)| \le |V(G_i)|$. The same product scale $1 + \bar{d}(H)$ enters every summand of $\mathcal{S}_\delta(H)$.

---

<a id="5_criterion/1_surplus::prop::lower"></a>`prop::lower` << [1_base/1_products::def::system](../1_base/1_products.md#1_base/1_products::def::system), [3_products/2_repair::def::moments](../3_products/2_repair.md#3_products/2_repair::def::moments), [def::surplus](#5_criterion/1_surplus::def::surplus)

**Proposition (Counting typical words in fibers).**
For every Cartesian product $H$ and every $\delta > 0$,

$$
(1 + \delta) \mathcal{D}(H) \ge 1 - \mathcal{S}_\delta(H) - \frac{8 E_2(H)}{\delta^2 (1 + \bar{d}(H))^2}.
$$

**Proof.**

1. **Classification of centers by large letters.**
   Choose a minimum dominating set of $H$, and set $h = \delta (1 + \bar{d}(H)) / 2$ in [typical](../4_bounds/3_lower.md#4_bounds/3_lower::def::typical), so $r = (1 + \delta)(1 + \bar{d}(H)) = 1 + \bar{d}(H) + 2h$. Call a letter large if its degree exceeds $h$. By part 2 of [typical_mass](../4_bounds/3_lower.md#4_bounds/3_lower::lem::typical_mass), a center with no large letter covers at most $r$ typical words, while a center with at least two large letters covers none.

2. **Fiberwise surplus counting.**
   Group the centers having exactly one large letter by the coordinate $i$ of that letter and by the tuple of all other letters. Within one fiber, let $S \subseteq V(G_i)$ be the set of large letters occurring at these centers. Every typical word they cover lies in this fiber with its $i$th entry in $N_i(S)$, so these centers cover at most

   $$
   |N_i(S)| \le r |S| + |V(G_i)| a_i(r)
   $$

   typical words by [surplus](#5_criterion/1_surplus::def::surplus). Summing over all $|V(H)| / |V(G_i)|$ fibers and all coordinates $i$ counts each grouped center once and contributes at most $|V(H)| \mathcal{S}_\delta(H)$ beyond $r$ per center. By part 1 of [typical_mass](../4_bounds/3_lower.md#4_bounds/3_lower::lem::typical_mass),

   $$
   |V(H)| \left(1 - \frac{2 E_2(H)}{h^2}\right) \le r \gamma(H) + |V(H)| \mathcal{S}_\delta(H).
   $$

   Dividing by $|V(H)|$ and substituting $r = (1 + \delta)(1 + \bar{d}(H))$ and $h = \delta (1 + \bar{d}(H)) / 2$ yields the bound. $\blacksquare$

---

<a id="5_criterion/1_surplus::lem::split"></a>`lem::split` << [1_base/1_products::def::system](../1_base/1_products.md#1_base/1_products::def::system), [3_products/2_repair::def::moments](../3_products/2_repair.md#3_products/2_repair::def::moments), [def::surplus](#5_criterion/1_surplus::def::surplus)

**Lemma (Selecting a suffix group of small surplus).**
Let $r > 0$, and suppose $D_* \ge 0$ bounds every individual factor average degree $\bar{d}(G_i)$. Given $b > 0$ and an integer $s \ge 2$ with $s (b + D_*) \le \bar{d}(H)$, one can partition the factors into $H = A \square B$ so that

$$
b \le \bar{d}(B) \le b + D_*, \qquad
\mathcal{S}_A(r) \ge \left(1 - \frac{1}{s}\right) \mathcal{S}_H(r).
$$

**Proof.**
Form $s$ disjoint groups of factors, closing each group as soon as its average degree reaches $b$. Each group has average degree in $[b, b + D_*]$, so $s (b + D_*) \le \bar{d}(H)$ guarantees enough factors for all $s$ groups. Because each summand $a_i(r)$ is nonnegative, the surplus sums of these $s$ groups at threshold $r$ sum to at most $\mathcal{S}_H(r)$. Choosing a group with smallest surplus sum as $B$ and letting $A$ be the product of all remaining factors gives $\mathcal{S}_B(r) \le \mathcal{S}_H(r) / s$ and hence $\mathcal{S}_A(r) \ge (1 - 1 / s) \mathcal{S}_H(r)$. $\blacksquare$
