---
namespace: 6_examples/1_attainment
imports:
  - ../1_base/1_products.md
  - ../3_products/2_repair.md
  - ../4_bounds/4_extrema.md
---

# Nonattainment of the extremal envelopes

Because neither the number of factors nor their orders are restricted in $\mathcal{C}(\mu, D)$ and $\mathcal{M}(\mu, R)$, both the suprema and the moment-class infimum can fail to be attained.

---

<a id="6_examples/1_attainment::lem::projection"></a>`lem::projection` << [1_base/1_products::def::system](../1_base/1_products.md#1_base/1_products::def::system)

**Lemma (Normalized Clark–Suen inequality).**
For any two finite nonempty simple graphs $X$ and $Y$,

$$
g(X \square Y) \ge \frac{g(X) g(Y)}{2}.
$$

**Proof.**
We follow Clark and Suen<sup>[Clark_Suen_2000](../references.md#references::ref::Clark_Suen_2000)</sup>. Let $\{x_1, \dots, x_k\}$ be a minimum dominating set of $X$ and partition $V(X)$ into sets $P_i \subseteq N_X[x_i]$. Given a dominating set $Z$ of $X \square Y$, let $S_i$ be the projection of $Z \cap (P_i \times V(Y))$ onto $Y$, and let $T_i$ be the set of vertices in $Y$ not covered by $\bigcup_{y \in S_i} N_Y[y]$. Then

$$
\gamma(Y) \le |S_i| + |T_i|, \qquad \sum_{i=1}^k |S_i| \le |Z|.
$$

For each $y \in V(Y)$, the slice $Z \cap (V(X) \times \{y\})$ projected onto $X$, together with $\{x_i : y \notin T_i\}$, dominates $X$, so minimality of $k = \gamma(X)$ gives

$$
|\{i : y \in T_i\}| \le |Z \cap (V(X) \times \{y\})|.
$$

Summing over $y \in V(Y)$ yields $\sum_{i=1}^k |T_i| \le |Z|$, hence $k \gamma(Y) \le 2 |Z|$. Taking $Z$ minimum and dividing by $|V(X)| |V(Y)|$ proves the inequality. $\blacksquare$

---

<a id="6_examples/1_attainment::prop::supremum"></a>`prop::supremum` << [1_base/1_products::def::system](../1_base/1_products.md#1_base/1_products::def::system), [3_products/2_repair::def::moments](../3_products/2_repair.md#3_products/2_repair::def::moments), [4_bounds/4_extrema::def::families](../4_bounds/4_extrema.md#4_bounds/4_extrema::def::families)

**Proposition (Nonattainment of the suprema).**
For every positive rational $\mu$, the supremum of $\mathcal{D}$ over $\mathcal{C}(\mu, D)$ is unattained whenever $D \ge 8\mu$, and the supremum over $\mathcal{M}(\mu, R)$ is unattained whenever $\lfloor R \rfloor \ge 8\mu$.

**Proof.**

1. **Lower bound on the supremum.**
   In the second case set $D = \lfloor R \rfloor$. In either class, a single factor having a fraction $\mu / D$ of its vertices in disjoint cliques of order $D + 1$ and the rest isolated has dominating fraction $1 - \mu / (D + 1) > 7 / 8$.

2. **Strict improvement by factor splitting.**
   It suffices to show that any admissible product $H$ with $g(H) > 7 / 8$ can be strictly improved. Choose a factor $G$ having at least one edge, write $H = A \square G$, let $X$ be the subgraph of $G$ induced by its non-isolated vertices, and set

   $$
   a = \frac{|V(X)|}{|V(G)|} > 0, \qquad
   F_j = g(A \square X^{\square j}) \qquad (0 \le j \le 2).
   $$

   Placing a dominating set of $A$ at every vertex of $G$ gives $F_0 \ge g(H) > 7 / 8$. Because $X$ has no isolated vertices, a maximal independent set of $X$ and its complement both dominate $X$, so $F_1 \le g(X) \le 1 / 2$. Applying [projection](#6_examples/1_attainment::lem::projection) gives $F_2 \ge F_1 g(X) / 2 \ge F_1^2 / 2$, whence

   $$
   2 F_1 - F_2 \le 2 F_1 - \frac{F_1^2}{2} \le \frac{7}{8} < F_0.
   $$

   Form $G'$ by adding $|V(G)|$ isolated vertices to $G$, and replace $G$ by $G' \square G'$ to obtain $H'$. Each copy of $G'$ has half the average degree and half the degree second moment of $G$ with the same maximum degree, so $H'$ remains in the same class with unchanged average degree $\mu$. Splitting into disjoint components according to isolated letters gives $g(H) = (1 - a) F_0 + a F_1$, whereas

   $$
   g(H') = \left(1 - \frac{a}{2}\right)^2 F_0 + a \left(1 - \frac{a}{2}\right) F_1 + \frac{a^2}{4} F_2.
   $$

   The strict increase is $g(H') - g(H) = a^2 (F_0 - 2 F_1 + F_2) / 4 > 0$, increasing $\mathcal{D}(H)$ as well. $\blacksquare$

---

<a id="6_examples/1_attainment::lem::cube"></a>`lem::cube` << [1_base/1_products::def::system](../1_base/1_products.md#1_base/1_products::def::system)

**Lemma (Strict monotonicity of hypercube domination numbers).**
For every integer $j \ge 4$, $\gamma(Q_j) > \gamma(Q_{j - 1})$.

**Proof.**

1. **Hamming bound away from Mersenne dimensions.**
   Choose an integer $r \ge 2$ with $2^r \le j < 2^{r + 1}$. As in step 2 of [coarse](../1_base/1_products.md#1_base/1_products::lem::coarse) (Hamming's syndrome construction<sup>[Hamming_1950](../references.md#references::ref::Hamming_1950)</sup>), assigning the $2^r - 1$ nonzero vectors of $\mathbb{F}_2^r$ once each to $2^r - 1$ coordinates of $Q_{j - 1}$ and leaving the remaining coordinates free produces a dominating syndrome class of relative size at most $2^{-r}$, giving

   $$
   \gamma(Q_{j - 1}) \le 2^{j - 1 - r} \le \frac{2^j}{j + 1} \le \gamma(Q_j),
   $$

   where the middle inequality is strict unless $j = 2^{r + 1} - 1$.

2. **Base case $Q_6$.**
   In the remaining case $j = 2^{r + 1} - 1$, it suffices to show $g(Q_{2^{r + 1} - 2}) < 2^{-r}$ for all $r \ge 2$. For $r = 2$ ($Q_6$), partition the six coordinates into two triples and select all words whose ordered pair of Hamming weights belongs to

   $$
   \{(0, 1), (1, 3), (2, 0), (3, 2)\}.
   $$

   In the grid $\{0, 1, 2, 3\}^2$, these four points have pairwise Manhattan distance at least $3$ and closed neighborhoods of size $4$, covering the entire grid; every grid step is realized by a single bit flip, so the $12$ selected words dominate $Q_6$ and give $g(Q_6) \le 12 / 64 < 1 / 4$.

3. **Doubling induction.**
   Apply the doubling construction recorded by DeVivo and Hladky<sup>[DeVivo_Hladky_2024](../references.md#references::ref::DeVivo_Hladky_2024)</sup>. Writing $\pi(\mathbf{x}) \in \mathbb{F}_2$ for the parity of $\mathbf{x} \in \mathbb{F}_2^k$, a dominating set $C$ of $Q_k$ induces the subset

   $$
   \{(\mathbf{x}, \mathbf{x} + \mathbf{v}, \pi(\mathbf{x})) : \mathbf{x} \in \mathbb{F}_2^k, \ \mathbf{v} \in C\} \subseteq Q_{2k + 1}.
   $$

   Any word $(\mathbf{x}, \mathbf{y}, b)$ with $\mathbf{x} + \mathbf{y} \in C$ is covered by flipping $b$ if needed; otherwise some bit flip moves $\mathbf{x} + \mathbf{y}$ into $C$, and applying that flip in $\mathbf{y}$ when $b = \pi(\mathbf{x})$ and in $\mathbf{x}$ otherwise covers $(\mathbf{x}, \mathbf{y}, b)$. Leaving one extra coordinate free yields $g(Q_{2k + 2}) \le g(Q_k) / 2$. Iterating from $k = 6$ proves $g(Q_{2^{r + 1} - 2}) < 2^{-r}$ for all $r \ge 2$. $\blacksquare$

---

<a id="6_examples/1_attainment::prop::infimum"></a>`prop::infimum` << [1_base/1_products::def::system](../1_base/1_products.md#1_base/1_products::def::system), [3_products/2_repair::def::moments](../3_products/2_repair.md#3_products/2_repair::def::moments), [4_bounds/4_extrema::def::families](../4_bounds/4_extrema.md#4_bounds/4_extrema::def::families)

**Proposition (Budget saturation and nonattainment of the infimum).**
For every rational $\mu > 3$ and every real $R \ge 1$, any product attaining the infimum of $\mathcal{D}$ over $\mathcal{M}(\mu, R)$ must satisfy $E_2(H) = R \mu$. In particular, the infimum is unattained for every irrational $R > 1$ in this range.

**Proof.**

1. **Local factor perturbation.**
   Suppose a minimizer $H$ satisfies $E_2(H) < R \mu$. Choose an arbitrary factor $G$ of $H$ and write $H = A \square G$. We claim that for every graph $Y$ with $\bar{d}(Y) = \bar{d}(G)$,

   <a id="6_examples/1_attainment::ineq::mix"></a>`ineq::mix (?)`
   $$
   g(H) \le g(A \square Y).
   $$

   Indeed, replacing $G$ by a disjoint union of copies of $G$ and $Y$ in which a small rational fraction $b \in (0, 1)$ of vertices lie in copies of $Y$ preserves $\bar{d}(H) = \mu$ and stays within the strict budget $E_2 < R \mu$ for sufficiently small $b$, while changing the dominating fraction to $(1 - b) g(H) + b g(A \square Y)$. Minimality of $H$ proves [mix](#6_examples/1_attainment::ineq::mix).

2. **Upper bound via stars.**
   If $\bar{d}(G) \ge 2$, then for arbitrarily large orders $m$ with $\bar{d}(G) m / 2 \in \mathbb{Z}$ we can add edges between the leaves of an $m$-vertex star to form a graph $Y$ of average degree $\bar{d}(G)$ dominated by a single vertex, giving $g(A \square Y) \le 1 / m$ and contradicting [mix](#6_examples/1_attainment::ineq::mix).

   Hence $\bar{d}(G) < 2$. For all large integers $d$, taking a graph $Y$ with a fraction $b_d = \bar{d}(G) (d + 1) / (2 d) \le 1$ of vertices in disjoint $d$-leaf stars and the rest isolated has average degree $\bar{d}(G)$; covering star copies at their centers and isolated slices with optimal covers of $A$ gives, by [mix](#6_examples/1_attainment::ineq::mix),

   $$
   g(H) \le (1 - b_d) g(A) + \frac{b_d}{d + 1} \longrightarrow \left(1 - \frac{\bar{d}(G)}{2}\right) g(A).
   $$

3. **Equality on every component.**
   On each connected component $T$ of $G$, any dominating set of $A \square T$ projects onto a dominating set of $A$. Because $G$ has at least $|V(G)| - |E(G)|$ components,

   $$
   \gamma(H) \ge \bigl(|V(G)| - |E(G)|\bigr) \gamma(A) = |V(G)| \left(1 - \frac{\bar{d}(G)}{2}\right) \gamma(A).
   $$

   Equality must hold throughout, so every component $T$ of $G$ is a tree satisfying $\gamma(A \square T) = \gamma(A)$.

   Let $T$ be a component of $G$ with $|V(T)| \ge 2$. A minimum dominating set of $A \square T$ projects bijectively onto a minimum dominating set $Z$ of $A$. Every $x \notin Z$ must have at least $|V(T)|$ neighbors in $Z$ (one per letter of $T$), so $Z$ is independent; otherwise deleting one of two adjacent vertices in $Z$ would still dominate $A$.

   Consequently, for each $x \in Z$ the unique center in $\{x\} \times V(T)$ dominates the entire slice $\{x\} \times V(T)$ and must be adjacent to all other vertices of $T$. Since $\bar{d}(A) = \mu - \bar{d}(G) > 0$, some $x \notin Z$ exists, forcing every vertex of $T$ to occur as the second coordinate of a center and thus be adjacent to every other vertex of $T$; since $T$ is a tree with at least two vertices, $T = K_2$.

4. **Contradiction on a hypercube.**
   Because $G$ was arbitrary, every factor of $H$ has maximum degree at most $1$. Let $j$ be the number of factors containing an edge, so $j \ge \mu > 3$, and pick $G$ among them. We have $\gamma(A \square K_2) = \gamma(A)$, and since $\gamma(B \square K_2) \ge \gamma(B)$ on every connected component $B$ of $A$, equality holds on every component of $A$.

   One component of $A$ is $Q_{j - 1}$ (formed by taking one edge from each remaining edge-bearing factor and one vertex from each edgeless factor), yielding $\gamma(Q_j) = \gamma(Q_{j - 1})$ and contradicting [cube](#6_examples/1_attainment::lem::cube). Thus $E_2(H) = R \mu$, which is impossible for irrational $R$ because $E_2(H)$ and $\mu$ are rational. $\blacksquare$
