---
namespace: 3_products/4_connected
imports:
  - ../1_base/1_products.md
  - 3_limits.md
---

# Connected domination in bounded-degree products

Adding a single connecting layer links copies of a dominating set in one factor, extending the uniform bounded-degree limit to connected domination and generalizing Griggs's hypercube theorem<sup>[Griggs_2021](../references.md#references::ref::Griggs_2021)</sup> to every fixed connected graph.

---

<a id="3_products/4_connected::def::connected"></a>`def::connected` << [1_base/1_products::def::system](../1_base/1_products.md#1_base/1_products::def::system)

**Definition (Connected domination number).**
For a connected finite nonempty simple graph $H$, write $\gamma_c(H)$ for the minimum size of a dominating set of $H$ inducing a connected subgraph. The full vertex set $V(H)$ is always admissible, and $\gamma_c(H) \ge \gamma(H)$.

---

<a id="3_products/4_connected::lem::layer"></a>`lem::layer` << [def::connected](#3_products/4_connected::def::connected), [1_base/1_products::def::system](../1_base/1_products.md#1_base/1_products::def::system)

**Lemma (Connecting-layer bound).**
If $A$ and $B$ are connected graphs, then $A \square B$ is connected and

$$
\frac{\gamma_c(A \square B)}{|V(A \square B)|} \le g(A) + \frac{1}{|V(B)|}.
$$

**Proof.**
Any two vertices of $A \square B$ are joined by a path obtained by moving first in the $A$-coordinate and then in the $B$-coordinate, so $A \square B$ is connected. Using the connecting-layer construction of Griggs<sup>[Griggs_2021](../references.md#references::ref::Griggs_2021)</sup>, let $Z \subseteq V(A)$ be a minimum dominating set of $A$ and fix $b \in V(B)$. Take the union

$$
(Z \times V(B)) \cup (V(A) \times \{b\}).
$$

The first set dominates $A \square B$ via moves in $A$, and it induces a connected subgraph together with the second set because every connected copy $\{z\} \times V(B)$ ($z \in Z$) meets the connected layer $V(A) \times \{b\}$. Dividing the cardinality bound $|Z| |V(B)| + |V(A)|$ by $|V(A)| |V(B)|$ gives the claim. $\blacksquare$

---

<a id="3_products/4_connected::cor::limit"></a>`cor::limit` << [def::connected](#3_products/4_connected::def::connected), [1_base/1_products::def::system](../1_base/1_products.md#1_base/1_products::def::system)

**Corollary (Connected domination in bounded-degree products).**
For connected factors with a fixed common maximum degree bound $\Delta \ge 1$, uniformly as $\bar{d}(H) \to \infty$,

$$
\frac{\bigl(1 + \bar{d}(H)\bigr) \gamma_c(H)}{|V(H)|} \longrightarrow 1.
$$

In particular, $\gamma_c(G^{\square n}) \sim \gamma(G^{\square n})$ as $n \to \infty$ for every fixed connected graph $G$.

**Proof.**
A Cartesian product of connected graphs is connected by induction using [layer](#3_products/4_connected::lem::layer). Given connected factors of maximum degree at most $\Delta \ge 1$, for sufficiently large $\bar{d}(H)$ form two disjoint groups of factors, closing each as soon as its average degree reaches $\bar{d}(H)^{2 / 3}$; each group has average degree in $[\bar{d}(H)^{2 / 3}, \bar{d}(H)^{2 / 3} + \Delta]$ and therefore order at least $1 + \bar{d}(H)^{2 / 3}$.

Letting $B$ be the product of both groups leaves a remaining product $A$ with $|V(B)| \ge (1 + \bar{d}(H)^{2 / 3})^2$ and $\bar{d}(A) \ge \bar{d}(H) - 2(\bar{d}(H)^{2 / 3} + \Delta)$, so $1 + \bar{d}(A) \sim 1 + \bar{d}(H)$. By [layer](#3_products/4_connected::lem::layer) and [mixed](3_limits.md#3_products/3_limits::thm::mixed), uniformly as $\bar{d}(H) \to \infty$,

$$
\mathcal{D}(H)
\le \frac{\bigl(1 + \bar{d}(H)\bigr) \gamma_c(H)}{|V(H)|}
\le \frac{1 + \bar{d}(H)}{1 + \bar{d}(A)} \mathcal{D}(A) + \frac{1 + \bar{d}(H)}{(1 + \bar{d}(H)^{2 / 3})^2} \longrightarrow 1.
$$

For powers of a fixed connected graph $G$, if $|V(G)| = 1$ then $\gamma_c(G^{\square n}) = \gamma(G^{\square n}) = 1$; otherwise $\bar{d}(G) > 0$, so dividing the asymptotic estimates for $\gamma_c(G^{\square n})$ and $\gamma(G^{\square n})$ (using part 1 of [powers](3_limits.md#3_products/3_limits::cor::powers)) yields $\gamma_c(G^{\square n}) \sim \gamma(G^{\square n})$. $\blacksquare$
