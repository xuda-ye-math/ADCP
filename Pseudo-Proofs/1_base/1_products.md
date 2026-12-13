---
namespace: 1_base/1_products
imports: []
---

# Degrees, labels and domination

All graphs throughout this repository are finite and simple with at least one vertex, and distributions on vertex sets are uniform. All logarithms are natural.

---

<a id="1_base/1_products::def::system"></a>`def::system`

**Definition (Products and normalization).**
For a finite nonempty simple graph $H$, write $|V(H)|$ for its order, $d_H(x)$ for the degree of $x \in V(H)$, $\bar{d}(H) = \mathbb{E}_x[d_H(x)]$ for its average degree, and $\Delta_H$ for its maximum degree. Write $x \sim_H y$ for adjacency, and $N_H[x] = \{x\} \cup \{y \in V(H) : y \sim_H x\}$ for the closed neighborhood of $x$. A dominating set meets every closed neighborhood. Put

$$
\gamma(H) = \min_{U \text{ dominating}} |U|, \qquad
g(H) = \frac{\gamma(H)}{|V(H)|}, \qquad
\mathcal{D}(H) = \bigl(1 + \bar{d}(H)\bigr) g(H).
$$

For a list of finite nonempty simple graphs $G_1, \dots, G_n$, the Cartesian product $H = G_1 \square \cdots \square G_n$ has vertex set $V(G_1) \times \cdots \times V(G_n)$, with two tuples $\mathbf{x} = (x_1, \dots, x_n)$ and $\mathbf{y} = (y_1, \dots, y_n)$ adjacent when they differ in a single coordinate and their entries there are adjacent in the corresponding factor. We write boldface letters $\mathbf{x}, \mathbf{y}$ for tuples in a Cartesian product.

The empty product ($n = 0$) is a single vertex with $\bar{d}(H) = 0$. Write $G^{\square n}$ for the $n$-fold power of $G$ (with $G^{\square 0}$ a single vertex) and $Q_n = K_2^{\square n}$ for the $n$-dimensional hypercube. Because each edge changes a unique coordinate,

$$
|V(H)| = \prod_{i=1}^n |V(G_i)|, \qquad
d_H(\mathbf{x}) = \sum_{i=1}^n d_{G_i}(x_i), \qquad
\bar{d}(H) = \sum_{i=1}^n \bar{d}(G_i).
$$

The coordinates of a uniform random tuple $\mathbf{x} \in V(H)$ are independent uniform vertices, and reordering or grouping factors preserves adjacency.

---

<a id="1_base/1_products::def::seen"></a>`def::seen` << [def::system](#1_base/1_products::def::system)

**Definition (Open-neighborhood labelings).**
For a map $\psi$ on $V(H)$ taking values in a finite set of $L_\psi \ge 1$ labels (with no proper coloring condition and unused labels permitted), define the set of labels seen in the open neighborhood of $x$, its mean size, and the mean number of missing labels by

$$
U_\psi(x) = \{\psi(y) : y \sim_H x\}, \qquad
u(\psi) = \mathbb{E}_x[|U_\psi(x)|], \qquad
e(\psi) = L_\psi - u(\psi).
$$

Always $u(\psi) \le \bar{d}(H)$, since distinct labels in $U_\psi(x)$ require distinct neighbors of $x$.

---

<a id="1_base/1_products::lem::weight"></a>`lem::weight` << [def::system](#1_base/1_products::def::system)

**Lemma (Dual counting lower bound).**

1. *(General weight bound.)* If a nonnegative weight function $w$ on $V(H)$ satisfies $\sum_{x \in N_H[y]} w(x) \le 1$ for every $y \in V(H)$, then

   $$
   g(H) \ge \mathbb{E}_x[w(x)].
   $$

2. *(Bounded degree jump.)* Suppose $A \subseteq V(H)$ and $D \ge 0$ satisfy $d_H(y) \le d_H(x) + D$ for all $x \in A$ and $y \in N_H[x]$. Then

   $$
   g(H) \ge \frac{(|A| / |V(H)|)^2}{1 + \bar{d}(H) + D}.
   $$

   In a Cartesian product of graphs each having maximum degree at most $D$, this holds with $A = V(H)$ and gives $g(H) \ge 1 / (1 + \bar{d}(H) + D)$.

**Proof.**

1. **General weight bound.**
   Let $Z \subseteq V(H)$ be a minimum dominating set. Every vertex $x \in V(H)$ lies in $N_H[y]$ for at least one $y \in Z$, so

   $$
   \sum_{x \in V(H)} w(x) \le \sum_{y \in Z} \sum_{x \in N_H[y]} w(x) \le |Z| = \gamma(H).
   $$

   Dividing both sides by $|V(H)|$ yields $g(H) \ge \mathbb{E}_x[w(x)]$.

2. **Bounded degree jump.**
   Assign weight $w(x) = 1 / (1 + d_H(x) + D)$ to each $x \in A$ and weight $0$ to all $x \notin A$. For every $y \in V(H)$ and every $x \in N_H[y] \cap A$, the hypothesis gives $1 + d_H(y) \le 1 + d_H(x) + D$, so $w(x) \le 1 / (1 + d_H(y))$ and hence $\sum_{x \in N_H[y]} w(x) \le 1$. By part 1 and Cauchy–Schwarz,

   $$
   |A|^2 \le \left(\sum_{x \in A} \frac{1}{1 + d_H(x) + D}\right) \left(\sum_{x \in A} (1 + d_H(x) + D)\right)
   \le \gamma(H) |V(H)| \bigl(1 + \bar{d}(H) + D\bigr),
   $$

   which divides to the claimed bound. In a product of factors of maximum degree at most $D$, moving along an edge changes only one factor degree, by at most $D$, so $A = V(H)$ is valid. $\blacksquare$

---

<a id="1_base/1_products::lem::coarse"></a>`lem::coarse` << [def::system](#1_base/1_products::def::system)

**Lemma (A cover on any suffix).**
If $\Delta_{G_i} \le D$ for every factor of $H$ and $\bar{d}(H) > 0$, then

$$
g(H) \le \frac{4D}{\bar{d}(H)}.
$$

**Proof.**

1. **Decompose into cubes.**
   In each factor $G_i$, choose a maximal matching. Every edge meets a matching edge, so the matching has at least $|E(G_i)| / (2D)$ edges. The probability $p_i$ that a uniform vertex belongs to a matched pair is at least $\bar{d}(G_i) / (2D)$ by the degree-sum identity. Partition each vertex set $V(G_i)$ into the matched pairs and the remaining singletons. A product of parts contains a spanning binary cube of dimension $k$, where $k$ counts its pairs.

2. **Cover a cube.**
   Choose an integer $f \ge 0$ with $2^f \le k + 1 < 2^{f+1}$. Assign the $k$ coordinates vectors in $\mathbb{F}_2^f$ including every nonzero vector at least once, and label each binary word by the sum of the vectors in coordinates carrying a $1$. Every closed neighborhood contains all $2^f$ labels because flipping a coordinate adds its assigned vector. A smallest label class dominates and has relative size at most $2^{-f} \le 2 / (k + 1)$, including when $k = 0$.

3. **Average over parts.**
   For the part containing a uniform word, the number $K$ of pairs is a sum of independent Bernoulli variables with parameters $p_i$. Put $a = \sum_{i=1}^n p_i \ge \bar{d}(H) / (2D) > 0$. Taking the union of the cube covers yields

   $$
   \begin{aligned}
   g(H) &\le 2 \mathbb{E}\left[\frac{1}{K + 1}\right]
   = 2 \int_0^1 \prod_{i=1}^n (1 - p_i + p_i y) \mathrm{d}y \\
   &\le 2 \int_0^1 e^{-a(1 - y)} \mathrm{d}y
   = 2 \frac{1 - e^{-a}}{a} \le \frac{4D}{\bar{d}(H)}.
   \end{aligned}
   $$

   The integral identity follows by integrating $y^K$ term by term over the finitely many outcomes. $\blacksquare$

---

<a id="1_base/1_products::lem::repair"></a>`lem::repair` << [def::system](#1_base/1_products::def::system), [def::seen](#1_base/1_products::def::seen)

**Lemma (Repairing the missing labels).**
Given a labeling $\psi$ of a prefix graph $A$ with $L_\psi$ labels and any suffix graph $B$,

$$
g(A \square B) \le \frac{1 + e(\psi) g(B)}{L_\psi}.
$$

**Proof.**
Fix a minimum dominating set $S \subseteq V(B)$. For each label $c$, take the union of

$$
\{x \in V(A) : \psi(x) = c\} \times V(B) \qquad \text{and} \qquad \{x \in V(A) : c \notin U_\psi(x)\} \times S.
$$

If the prefix $x$ sees $c$ in its open neighborhood, one move in $A$ reaches the first set without changing the suffix; otherwise its copy of $S$ dominates the word. Summing the two cardinalities and averaging over all $L_\psi$ labels partitions $V(A) \times V(B)$ in the first term and counts each copy of $S$ at $x$ once per label missing from $U_\psi(x)$, yielding the bound. $\blacksquare$
