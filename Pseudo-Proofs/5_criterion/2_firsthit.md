---
namespace: 5_criterion/2_firsthit
imports:
  - ../1_base/1_products.md
  - ../3_products/2_repair.md
  - 1_surplus.md
---

# Covering by one coordinate at a time

Using the sets $S_i$ attaining the maxima in the surplus functional, we cover words at the first coordinate hitting $N_i(S_i)$ and control the degree moments of the residual product on the surviving letters.

---

<a id="5_criterion/2_firsthit::lem::residual"></a>`lem::residual` << [1_base/1_products::def::system](../1_base/1_products.md#1_base/1_products::def::system), [3_products/2_repair::def::moments](../3_products/2_repair.md#3_products/2_repair::def::moments)

**Lemma (Vertex deletion and residual subgraph).**
Suppose a graph $G$ has average degree $d$ and degree second moment $m_2$. After deleting a fraction $p < 1$ of its vertices, the remaining induced graph contains a spanning subgraph with average degree $d'$ and degree second moment $m'_2$ satisfying

$$
d' \ge d - 4\sqrt{p m_2}, \qquad m'_2 \le 2 m_2.
$$

**Proof.**
Suppose first that $p \le 1 / 2$, and keep the full induced subgraph on the surviving $(1 - p) |V(G)|$ vertices. Its sum of squared degrees does not increase while its order drops by at most a factor of $2$, giving $m'_2 \le 2 m_2$. Every deleted edge touches at least one deleted vertex, so by Cauchy–Schwarz the total degree sum falls by at most twice the sum of old degrees at deleted vertices, hence by at most $2 \sqrt{p m_2} |V(G)|$.

If $d \le 2 \sqrt{p m_2}$, then $d' \ge 0 \ge d - 2 \sqrt{p m_2}$ holds trivially. Otherwise, the remaining degree sum is at least $(d - 2 \sqrt{p m_2}) |V(G)| > 0$, so dividing by the smaller remaining order $(1 - p) |V(G)| \le |V(G)|$ gives $d' \ge d - 2 \sqrt{p m_2} \ge d - 4 \sqrt{p m_2}$.

If instead $p > 1 / 2$, take the edgeless spanning subgraph ($d' = m'_2 = 0$) and note that $d \le \sqrt{m_2} \le 4 \sqrt{p m_2}$. $\blacksquare$

---

<a id="5_criterion/2_firsthit::prop::prefix"></a>`prop::prefix` << [1_base/1_products::def::system](../1_base/1_products.md#1_base/1_products::def::system), [3_products/2_repair::def::moments](../3_products/2_repair.md#3_products/2_repair::def::moments), [3_products/2_repair::def::target](../3_products/2_repair.md#3_products/2_repair::def::target), [5_criterion/1_surplus::def::surplus](1_surplus.md#5_criterion/1_surplus::def::surplus)

**Proposition (First-hit coordinate peeling).**
Given a Cartesian product $A$ and reals $r, M > 0$, there exist a real number $\varrho$ and a product $A'$ satisfying

$$
0 \le \varrho \le \exp\bigl(-\min(M, \mathcal{S}_A(r))\bigr), \qquad
E_2(A') \le 2 E_2(A), \qquad
\bar{d}(A') \ge \bar{d}(A) - 4\sqrt{(M + 1) E_2(A)},
$$

such that for every graph $B$ and every $S \subseteq V(B)$,

$$
g(A, B; S) \le \frac{1 - \varrho}{r} + \varrho g(A', B; S).
$$

**Proof.**

1. **Factor selection.**
   For each factor $G_i$ of $A$, choose a maximizing set $S_i \subseteq V(G_i)$ in [surplus](1_surplus.md#5_criterion/1_surplus::def::surplus), and set $U_i = N_i(S_i)$ and $p_i = |U_i| / |V(G_i)|$. Then $p_i \ge a_i(r)$ and $r |S_i| / |V(G_i)| \le p_i$. Reindex the factors in an arbitrary order and process them consecutively, stopping as soon as the cumulative sum of $p_i$ reaches $M$, or when all factors are exhausted. For the processed indices,

   $$
   \min\bigl(M, \mathcal{S}_A(r)\bigr) \le \sum_i p_i \le M + 1, \qquad
   \varrho = \prod_i (1 - p_i) \le \exp\left(-\sum_i p_i\right),
   $$

   giving the upper bound on $\varrho$.

2. **Covering first hits.**
   For each processed index $i$, select all words whose earlier entries avoid $U_j$ ($j < i$) and whose $i$th entry lies in $S_i$, with remaining entries and suffix in $B$ arbitrary. Every word first hitting $U_i$ at index $i$ is covered by a move in coordinate $i$, at total relative cost at most

   $$
   \sum_i \left(\prod_{j < i} (1 - p_j)\right) \frac{|S_i|}{|V(G_i)|}
   \le \frac{1}{r} \sum_i \left(\prod_{j < i} (1 - p_j)\right) p_i
   = \frac{1 - \varrho}{r}.
   $$

   If $\varrho = 0$, every word is already covered and we set $A' = A$.

3. **Residual product.**
   If $\varrho > 0$, delete $U_i$ from each processed factor and pass to the spanning subgraph of [residual](#5_criterion/2_firsthit::lem::residual), keeping unprocessed factors unchanged. The resulting product $A'$ has order $\varrho |V(A)|$ and all its edges belong to $A$, so covering $V(A') \times S$ in $A' \square B$ covers all remaining target words at relative cost $\varrho g(A', B; S)$, giving the covering bound. By [residual](#5_criterion/2_firsthit::lem::residual), $E_2(A') \le 2 E_2(A)$, and by Cauchy–Schwarz the total loss in average degree is at most

   $$
   4 \sum_i \sqrt{p_i \mathbb{E}[d_i^2]}
   \le 4 \sqrt{E_2(A) \sum_i p_i}
   \le 4 \sqrt{(M + 1) E_2(A)},
   $$

   completing the proof. $\blacksquare$
