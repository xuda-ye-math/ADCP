---
namespace: 2_construction/3_backup
imports:
  - ../1_base/2_sampling.md
  - 1_stars.md
  - 2_primary.md
---

# Second matching on reserved states

The second matching recycles colors from $K \times W \times U$ at reserved states via a row shift $h \mapsto h + \kappa$, testing whether the competing proposal arrival has been thinned into an exclusion table $\mathcal{B}$. All estimates below hold for sufficiently large $M$, uniformly over all integers $L \ge 1$ and all allowed within-block laws of $\mathcal{B}$.

---

<a id="2_construction/3_backup::def::probe"></a>`def::probe` << [2_construction/1_stars::def::model](1_stars.md#2_construction/1_stars::def::model), [2_construction/1_stars::def::centers](1_stars.md#2_construction/1_stars::def::centers), [2_construction/2_primary::def::coins](2_primary.md#2_construction/2_primary::def::coins)

**Definition (Exclusion table, mated directions, and line tests).**
Let $\mathcal{B}$ be a random table of excluded actions such that the subsets of $\mathcal{B}$ belonging to different blocks in [model](1_stars.md#2_construction/1_stars::def::model) are mutually independent, every action belongs to $\mathcal{B}$ with marginal probability $\beta$ from [coins](2_primary.md#2_construction/2_primary::def::coins), and $\mathcal{B}$ is independent of the marks, reservations, and offers; no independence is assumed within a single block.

For a state $Y = (h, z, c) \in \Omega$, a nonzero row shift $\kappa \in K \setminus \{0\}$, and a target $w \in W$, consider assigning to $Y$ the color

$$
(h + \kappa, w, \Sigma c) \in K \times W \times U.
$$

For each direction $a = (i, \delta) \in \mathcal{A}$, define the mated direction and long increment by

$$
b = b_\kappa(a) = (i + \kappa / \delta, \delta), \qquad
x_b = \frac{\delta}{\kappa} \bigl(w - f_a(z)\bigr).
$$

Because $\delta \in F^\times$ preserves the $F$-subspace $K$, $b$ lies in a row distinct from $i$, and $\lambda_b - \lambda_a = \kappa / \delta$, so $x_b$ agrees with [centers](1_stars.md#2_construction/1_stars::def::centers). Since $\operatorname{char}(F) = 2$, the map $b_\kappa$ is a fixed-point-free involution on $\mathcal{A}$.

The line vertex associated with $Y, a, \kappa, w$ is $(h, c, a, \ell_a(z), \kappa, w)$. It is initially live if and only if

$$
(h + \kappa, C_{ab}(z, w)) \text{ is marked} \qquad \text{and} \qquad (b, x_b, c_i) \in \mathcal{B}.
$$

Notice that the tested action has direction $b$ while its short parameter is $c_i$, the entry of $c$ in the row of $a$. Its owning block is

$$
\nu_a(Y, \kappa, w) = \left(i + \frac{\kappa}{\delta}, \frac{w - f_a(z)}{\kappa}\right).
$$

Both tests are constant along $\ell_a(z)$, because $c$ is fixed, $f_a$ is constant along $\ell_a(z)$, and $C_{ab}$ is unchanged by part 2 of [incidence](1_stars.md#2_construction/1_stars::lem::incidence).

---

<a id="2_construction/3_backup::def::second"></a>`def::second` << [def::probe](#2_construction/3_backup::def::probe), [2_construction/2_primary::def::coins](2_primary.md#2_construction/2_primary::def::coins), [2_construction/2_primary::def::completion](2_primary.md#2_construction/2_primary::def::completion), [2_construction/1_stars::def::model](1_stars.md#2_construction/1_stars::def::model), [1_base/2_sampling::def::offers](../1_base/2_sampling.md#1_base/2_sampling::def::offers)

**Definition (Second matching and coloring map).**
Take all full states $Y \in \Omega$ as point vertices and all $(h, c, a, \ell_a(z), \kappa, w)$ as line vertices. The potential edge $(Y, \kappa, w)$ consists of $Y$ and the $r$ line vertices for $a \in \mathcal{A}$. A point vertex $Y = (h, z, c)$ is initially live if $(h, z)$ is reserved, and an edge is eligible when all its vertices are initially live.

Run the random offer procedure<sup>[offers](../1_base/2_sampling.md#1_base/2_sampling::def::offers)</sup> with size parameter $N$, padding parameter $b_* = 1 + r m$ (padded list length $(1 + r m) N M$), and fresh independent offers, stopped after $s_1 N$ offers for a chosen integer horizon $s_1 \ge 1$. At a matched reserved state assign the color $(h + \kappa, w, \Sigma c)$ from its accepted edge, and at an unmatched reserved state assign the default color from [completion](2_primary.md#2_construction/2_primary::def::completion).

Together with the first matching on unreserved points, this defines a coloring map $\Phi(Y, \mathcal{B}) \in K \times W \times U$. The marks, reservations, and both offer sequences form a single mutually independent random seed, independent of $\mathcal{B}$, used simultaneously for all states $Y$ and all tables $\mathcal{B}$.

---

<a id="2_construction/3_backup::lem::pair"></a>`lem::pair` << [def::probe](#2_construction/3_backup::def::probe), [def::second](#2_construction/3_backup::def::second), [2_construction/1_stars::def::regular](1_stars.md#2_construction/1_stars::def::regular), [2_construction/1_stars::def::centers](1_stars.md#2_construction/1_stars::def::centers), [2_construction/2_primary::def::coins](2_primary.md#2_construction/2_primary::def::coins), [2_construction/1_stars::def::model](1_stars.md#2_construction/1_stars::def::model)

**Lemma (Distinct marks and blocks in a potential edge).**
When $(z, w)$ is regular, the tests for the potential edge $(Y, \kappa, w)$ involve exactly $r / 2$ distinct marks and $r$ distinct table blocks. Conditioned on $Y$ being live, the edge is eligible with probability $p^{r / 2} \beta^r$; conditioned instead on one specified line vertex being live, it is eligible with probability $\alpha p^{r / 2 - 1} \beta^{r - 1}$.

**Proof.**
Mated directions $a$ and $b_\kappa(a)$ share the same mark since $C_{ab} = C_{ba}$ by part 2 of [incidence](1_stars.md#2_construction/1_stars::lem::incidence), and distinct unordered pairs yield distinct marks by part 1 of [exceptions](1_stars.md#2_construction/1_stars::lem::exceptions). For any two distinct directions $a \ne g$, the second entries of their owning blocks $\nu_a(Y, \kappa, w)$ and $\nu_g(Y, \kappa, w)$ differ by

$$
\frac{f_g(z) - f_a(z)}{\kappa}
= \frac{(\lambda_a - \lambda_g) \Sigma_1 z}{\kappa} \ne 0,
$$

because $\Sigma_1 z \ne 0$ and the slopes are distinct. Hence all $r$ directions query distinct blocks, including within each mated pair. The reservation of $(h, z)$, the $r / 2$ distinct marks, and the $r$ distinct table blocks are mutually independent, yielding both conditional probabilities. $\blacksquare$

---

<a id="2_construction/3_backup::prop::packing"></a>`prop::packing` << [def::second](#2_construction/3_backup::def::second), [def::probe](#2_construction/3_backup::def::probe), [2_construction/1_stars::def::model](1_stars.md#2_construction/1_stars::def::model), [2_construction/2_primary::def::coins](2_primary.md#2_construction/2_primary::def::coins), [1_base/2_sampling::def::offers](../1_base/2_sampling.md#1_base/2_sampling::def::offers)

**Proposition (Coverage and query locality of the second matching).**
For every $\xi > 0$, there exist an integer $s_1 \ge 1$ and a constant $C_1 > 0$, independent of $L$ and of the joint laws within individual blocks of $\mathcal{B}$, such that for all sufficiently large $M$ (with threshold independent of $L$ and the within-block laws):

1. The expected number of unmatched reserved states after $s_1 N$ offers is at most $\xi N$.
2. For each $Y \in \Omega$ there is a set $\mathcal{Q}(Y)$ of blocks determined by the seed alone with $\mathbb{E}[|\mathcal{Q}(Y)|] \le C_1$, such that $\Phi(Y, \mathcal{B}) = \Phi(Y, \mathcal{B}')$ whenever $\mathcal{B}$ and $\mathcal{B}'$ agree on $\mathcal{Q}(Y)$.

**Proof.**

1. **Matching coverage.**
   The hypergraph is $(r + 1)$-uniform and linear: distinct edges through $Y$ have distinct pairs $(\kappa, w)$ and share no line vertex, while two common line vertices determine $(\kappa, w)$, $(h, c)$, and two intersecting lines of distinct directions, hence $Y$ by part 1 of [incidence](1_stars.md#2_construction/1_stars::lem::incidence). Point and line potential degrees are $(m - 1) |W|$ and $M$, respectively, and the vertex count is at most $(1 + r(m - 1)) N$, so we set $b_* = 1 + r m$ and pad the potential edge list to $b_* N M$ positions.

   By the balance identity $\alpha = (m - 1) \rho p \beta$ in [coins](2_primary.md#2_construction/2_primary::def::coins), the two conditional probabilities in [pair](#2_construction/3_backup::lem::pair) yield the same target degree up to rounding:

   $$
   \bar{D}_1 = (m - 1) \rho M p^{r / 2} \beta^r = M \alpha p^{r / 2 - 1} \beta^{r - 1}.
   $$

   At a live point $Y$ with $\Sigma_1 z \ne 0$, fix $\kappa \in K \setminus \{0\}$ and discard the at most $r$ irregular targets $w \in W$ (part 2 of [exceptions](1_stars.md#2_construction/1_stars::lem::exceptions)). The remaining conditional means sum to $\rho M p^{r / 2} \beta^r + O(1)$. Distinct targets use disjoint sets of marks (separated by their $\Sigma_2$-value $w$), and for each $a$ the block $\nu_a(Y, \kappa, w)$ is injective in $w$, so each regular target shares a block with at most $r^2$ others.

   By [variance](../1_base/2_sampling.md#1_base/2_sampling::lem::variance), the conditional squared error for this $\kappa$ is $O(M)$. Applying $(\sum_j x_j)^2 \le (m - 1) \sum_j x_j^2$ over the $m - 1$ choices of $\kappa$ yields conditional squared error $O(M)$ around $\bar{D}_1$.

   At a live line vertex of direction $a$ with $w \ne f_a(z)$, omit the at most $r$ irregular points on the line (part 3 of [exceptions](1_stars.md#2_construction/1_stars::lem::exceptions)). The live event supplies the mark shared by $\{a, b_\kappa(a)\}$ and the block test indexed by $a$. For any regular point on the line, all remaining tests avoid that mark and block by [pair](#2_construction/3_backup::lem::pair).

   Every remaining mark index varies injectively along the line by part 3 of [incidence](1_stars.md#2_construction/1_stars::lem::incidence), every remaining test block $\nu_g$ ($g \ne a$) varies injectively by part 1 of [incidence](1_stars.md#2_construction/1_stars::lem::incidence) and the formula for $\nu_g$, and reservations are independent across distinct $z$. Thus each regular indicator shares a remaining random input with $O_r(1)$ others, and the conditional means sum to $\bar{D}_1 + O(1)$, so [variance](../1_base/2_sampling.md#1_base/2_sampling::lem::variance) gives conditional squared deviation $O(M)$.

   There are $N / M$ points with $\Sigma_1 z = 0$ and at most $r(m - 1) N / M$ line vertices with $w = f_a(z)$, each contributing $O(M^2)$ to the squared error. Because $c$ stays fixed along every line and all vertex counts scale linearly with $L^m$, summing gives total expected squared error $O(NM)$ uniformly in $L$ and the within-block laws. Applying [packing](../1_base/2_sampling.md#1_base/2_sampling::thm::packing) with degree ratio $\bar{D}_1 / M > 0$ yields $s_1$.

2. **Query locality.**
   The first matching does not read $\mathcal{B}$. In the second matching, each potential edge queries at most $r$ blocks specified by $\nu_a(Y, \kappa, w)$ before reading $\mathcal{B}$. Applying [queries](../1_base/2_sampling.md#1_base/2_sampling::lem::queries) with $a = r$, $k = r + 1$, and $s = s_1$ produces a block set $\mathcal{Q}(Y)$ determined by the seed alone and satisfying

   $$
   \mathbb{E}[|\mathcal{Q}(Y)|] \le C_1 = \frac{r}{r + 1} \bigl(e^{(r + 1) s_1} - 1\bigr),
   $$

   uniformly over $Y$, $L$, and the within-block laws of $\mathcal{B}$. $\blacksquare$
