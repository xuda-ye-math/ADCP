---
namespace: 2_construction/2_primary
imports:
  - ../1_base/2_sampling.md
  - 1_stars.md
---

# Marked lines and the first matching

Work in the finite-field model<sup>[model](1_stars.md#2_construction/1_stars::def::model)</sup> with $F$ and $m$ fixed. The first matching operates on $K \times Z$ without the short vector $c$, keeping the auxiliary hypergraph linear and applying the same color assignment across all $c \in U^K$. All asymptotic estimates below hold for sufficiently large $M$, uniformly over $L \ge 1$.

---

<a id="2_construction/2_primary::def::coins"></a>`def::coins` << [2_construction/1_stars::def::model](1_stars.md#2_construction/1_stars::def::model), [2_construction/1_stars::def::centers](1_stars.md#2_construction/1_stars::def::centers)

**Definition (Target sets, marks, reservations, and proposals).**
Fix $0 < p, \beta < 1$, and set

$$
\rho = \frac{1}{1 + (m - 1) p \beta}, \qquad
\alpha = 1 - \rho = (m - 1) \rho p \beta, \qquad
b_0 = \binom{m}{2} T^2.
$$

Choose fixed subsets $W_0 \subseteq W \subseteq \mathbb{K}$ with

$$
|W| = \lfloor \rho M \rfloor, \qquad
|W_0| = \lfloor \rho M (1 - p)^{T - 1} \rfloor,
$$

taking $M$ large enough that both sets are nonempty. The color set $K \times W \times U$ has size $m |W| L$, giving at most $\rho L$ colors per block among the $J = mM$ blocks.

Independently mark each point $(h, z_0) \in K \times \ker \Sigma_1$ with probability $p$. Independently across all $(h, z) \in K \times Z$ and independently of the marks, reserve each $(h, z)$ with probability $\alpha$; a reservation applies to all short vectors $c \in U^K$. Thus all marks and reservations form a mutually independent family.

At $(h, z)$, a direction $a = (i, \delta) \in \mathcal{A}$ makes a proposal if $(h, C_a(z))$ is marked, with proposed color at $(h, z, c)$ given by

$$
\left(h, f_a(z), \sum_{k \ne i} c_k\right).
$$

Proposals are recorded even when $f_a(z) \notin W$ or $(h, z)$ is reserved. For $z_0 \in \ker \Sigma_1$ we have $C_a(z_0) = z_0$ for every $a \in \mathcal{A}$, so the absence of proposals at $(h, z_0)$ means simply that $(h, z_0)$ is unmarked.

---

<a id="2_construction/2_primary::def::completion"></a>`def::completion` << [def::coins](#2_construction/2_primary::def::coins), [2_construction/1_stars::def::model](1_stars.md#2_construction/1_stars::def::model), [2_construction/1_stars::def::centers](1_stars.md#2_construction/1_stars::def::centers), [1_base/2_sampling::def::offers](../1_base/2_sampling.md#1_base/2_sampling::def::offers)

**Definition (First matching and assignment on unreserved points).**
Take point vertices $(h, z) \in K \times Z$ and line vertices $(h, a, \ell_a(z), w)$ for $a \in \mathcal{A}$ and $w \in W_0$. For each point $(h, z)$ and each $w \in W_0$, form a potential edge consisting of $(h, z)$ together with its $r$ line vertices, one per direction $a \in \mathcal{A}$.

A point vertex $(h, z)$ is initially live if it is unreserved and receives no proposal. A line vertex $(h, a, \ell_a(z), w)$ is initially live if no mark is placed at any of the indices

$$
(h, C_a(z)), \qquad (h, C_{ab}(z, w)) \quad \text{for all } b \in \mathcal{A} \text{ in rows different from that of } a.
$$

By part 2 of [incidence](1_stars.md#2_construction/1_stars::lem::incidence), these indices are constant along $\ell_a(z)$. An edge is eligible when all its vertices are initially live. Run the random offer procedure<sup>[offers](../1_base/2_sampling.md#1_base/2_sampling::def::offers)</sup> with size parameter $N_0$, padding parameter $b_* = 1 + r$ (padded list length $(1 + r) N_0 M$), and independent offers, stopped after $s_0 N_0$ offers for a chosen integer horizon $s_0 \ge 1$.

Fix a default color in $K \times W \times U$. On every unreserved point $(h, z)$, using the same matching and direction order for all $c \in U^K$:

1. At a matched point $(h, z)$, assign the color $(h, w, \Sigma c)$ from its accepted edge.
2. At an unreserved point with proposals, select the first proposing direction in a fixed order and assign its proposed triple if its middle entry lies in $W$.
3. Assign the default color to all remaining unreserved points.

---

<a id="2_construction/2_primary::prop::first"></a>`prop::first` << [def::completion](#2_construction/2_primary::def::completion), [def::coins](#2_construction/2_primary::def::coins), [2_construction/1_stars::def::model](1_stars.md#2_construction/1_stars::def::model), [1_base/2_sampling::def::offers](../1_base/2_sampling.md#1_base/2_sampling::def::offers)

**Proposition (Coverage of the first matching).**
For every $\xi > 0$, there is an integer $s_0 \ge 1$ depending only on $m, Q, p, \beta, \xi$ such that, for all sufficiently large $M$, the expected number of initially live points left unmatched after $s_0 N_0$ offers is at most $\xi N_0$.

**Proof.**

1. **Hypergraph parameters and target degree.**
   The hypergraph is $(r + 1)$-uniform and linear: distinct edges through $(h, z)$ have different targets $w \in W_0$ and share no line vertex, while two common line vertices determine $w$ and two lines of distinct directions, hence $(h, z)$ by part 1 of [incidence](1_stars.md#2_construction/1_stars::lem::incidence). Point and line potential degrees are $|W_0|$ and $M$, respectively, and the vertex count is at most $(1 + r) N_0$, so we take $b_* = 1 + r$ and pad the potential edge list to $(1 + r) N_0 M$ positions.

   At a regular pair $(z, w)$<sup>[regular](1_stars.md#2_construction/1_stars::def::regular)</sup>, full eligibility requires an unreserved point and exactly $r + b_0$ absent marks by part 1 of [exceptions](1_stars.md#2_construction/1_stars::lem::exceptions), since $C_{ab} = C_{ba}$. Set the target degree

   $$
   \bar{D}_0 = \rho M (1 - p)^{b_0 + T - 1}.
   $$

2. **Initial degree at a live point.**
   Consider a point $(h, z)$ with $\Sigma_1 z \ne 0$, conditioned on being live. This fixes its reservation and the absence of the $r$ single-center marks. Discard the at most $r$ irregular targets $w \in W_0$ (part 2 of [exceptions](1_stars.md#2_construction/1_stars::lem::exceptions)). Each remaining target yields an eligible edge with conditional probability $(1 - p)^{b_0}$, and the $b_0$ double-center marks for distinct targets are disjoint because their $\Sigma_2$-values equal their respective targets. Hence the regular indicators are conditionally independent with mean sum $|W_0| (1 - p)^{b_0} + O(1) = \bar{D}_0 + O(1)$, so [variance](../1_base/2_sampling.md#1_base/2_sampling::lem::variance) gives conditional squared deviation $O(M)$.

3. **Initial degree at a live line.**
   Consider a line vertex of direction $a$ with $w \ne f_a(z)$. Since at most $r$ points on the line are irregular by part 3 of [exceptions](1_stars.md#2_construction/1_stars::lem::exceptions), a regular representative exists for large $M$, and the line-liveness conditions fix exactly $1 + r - T$ distinct absent marks. Conditioned on the line being live, each regular point on it completes an eligible edge with probability

   $$
   \rho (1 - p)^{r + b_0 - (1 + r - T)} = \frac{\bar{D}_0}{M}.
   $$

   The remaining tests involve the point reservation and marks at single centers for $g \ne a$ and double centers for pairs avoiding $a$; conditioning on the line being live fixes none of these random variables. By parts 1 and 3 of [incidence](1_stars.md#2_construction/1_stars::lem::incidence), each such center varies injectively along the line, so a given regular point shares a remaining mark with at most $(r + b_0)^2$ other points on the line, while reservations are independent across points. The conditional means sum to $\bar{D}_0 + O(1)$, so [variance](../1_base/2_sampling.md#1_base/2_sampling::lem::variance) again gives conditional squared deviation $O(M)$.

4. **Application of the matching theorem.**
   Points with $\Sigma_1 z = 0$ and line vertices with $w = f_a(z)$ number at most $(1 + r) N_0 / M$ altogether by parts 2 and 3 of [exceptions](1_stars.md#2_construction/1_stars::lem::exceptions), and each contributes $O(M^2)$ to the squared error. Summing yields total expected squared error $O(N_0 M)$. Applying [packing](../1_base/2_sampling.md#1_base/2_sampling::thm::packing) with $N_0$ in place of $N$ and $c = \bar{D}_0 / M > 0$ yields $s_0$ and completes the proof. $\blacksquare$

---

<a id="2_construction/2_primary::lem::loss"></a>`lem::loss` << [def::coins](#2_construction/2_primary::def::coins), [def::completion](#2_construction/2_primary::def::completion), [2_construction/1_stars::def::model](1_stars.md#2_construction/1_stars::def::model)

**Lemma (Loss on unreserved points).**
Fix a row $j \in K$. Among the $N_0$ points of $K \times Z$, count the unreserved points that are neither matched nor assigned a proposal in $K \times W \times U$ from a row other than $j$. With $s_0$ as in [first](#2_construction/2_primary::prop::first), their expected fraction is at most

$$
\xi + T p + r p \left(1 - \frac{|W|}{M}\right).
$$

**Proof.**
Unmatched initially live points contribute at most $\xi$ in expectation by [first](#2_construction/2_primary::prop::first). The probability that some direction in row $j$ makes a proposal is at most $T p$ by a union bound. For a uniform point, each $f_a(z)$ is uniform in $\mathbb{K}$ by part 2 of [exceptions](1_stars.md#2_construction/1_stars::lem::exceptions), and each mark occurs independently with probability $p$, so summing over all $r$ directions bounds the probability of a proposal with middle entry outside $W$ by $r p (1 - |W| / M)$. These three events cover every counted point. $\blacksquare$
