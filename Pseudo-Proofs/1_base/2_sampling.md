---
namespace: 1_base/2_sampling
imports: []
---

# Random greedy matching in linear hypergraphs

We analyze a finite random greedy offer procedure on $k$-uniform linear hypergraphs, inspired by Pippenger's matching theorem<sup>[Pippenger_Spencer_1989](../references.md#references::ref::Pippenger_Spencer_1989), [Alon_Yuster_2005](../references.md#references::ref::Alon_Yuster_2005)</sup>. It accommodates an initial mean-square degree error and bounds the expected number of table blocks queried to decide the outcome at a fixed vertex. Constants hidden in order estimates depend only on the parameters declared fixed in each statement.

---

<a id="1_base/2_sampling::def::offers"></a>`def::offers`

**Definition (Random offer procedure).**
Fix positive integers $k$ and $b_*$, and let $N \ge M \ge 1$ be integers. List the at most $\Pi = b_* N M$ potential edges of a $k$-uniform linear hypergraph once each and pad the list with empty positions to length $\Pi$. Suppose there are at most $b_* N$ potential vertices, each of potential degree at most $b_* M$, and any two distinct potential edges meet in at most one vertex.

Initial data, possibly random, specify a set $V_0$ of live vertices and a set of eligible edges, every vertex of an eligible edge being initially live. At any step, an edge is active if it is eligible and all its vertices remain live.

At each step, offer an independent uniform position from the padded list, with replacement, independently of the initial data. If the offered position holds an active edge, accept it and remove all its vertices; an empty position or an inactive edge has no effect. The accepted edges form a matching. Write $V_j$ for the set of live vertices after $j$ offers and $d_j(v)$ for the number of active edges containing a live vertex $v \in V_j$.

---

<a id="1_base/2_sampling::lem::variance"></a>`lem::variance` << [def::offers](#1_base/2_sampling::def::offers)

**Lemma (Initial degree variance).**
Suppose that, conditionally on a vertex being live, its initial degree is a sum of $O(M)$ indicator variables. If discarding $O(1)$ of these indicators leaves a reduced sum with conditional mean $c M + O(1)$ in which each remaining indicator is conditionally independent of all but $O(1)$ others taken individually, then the conditional expected squared deviation of the initial degree from $c M$ is $O(M)$.

**Proof.**
In the variance expansion of the reduced sum, only $O(M)$ ordered pairs, including the diagonal, can have nonzero covariance, and each covariance has absolute value at most $1$. The difference between the full degree minus $cM$ and the centered reduced sum is $O(1)$. Applying $(x + y)^2 \le 2x^2 + 2y^2$ finishes the argument. $\blacksquare$

---

<a id="1_base/2_sampling::thm::packing"></a>`thm::packing` << [def::offers](#1_base/2_sampling::def::offers)

**Theorem (Few vertices left unmatched).**
Fix $0 < c \le b_*$, $C_0 \ge 0$, and $\xi > 0$. Suppose that

$$
\mathbb{E}\biggl[\sum_{v \in V_0} \bigl(d_0(v) - cM\bigr)^2\biggr] \le C_0 N M.
$$

Then there exist positive integers $s$ and $M_0$, depending only on $k, b_*, c, C_0, \xi$, such that $\mathbb{E}[|V_{sN}|] \le \xi N$ for all $M \ge M_0$.

**Proof.**

1. **Deterministic trajectory.**
   Compare the active degrees with the deterministic sequence

   $$
   D_0 = cM, \qquad
   u_j = \frac{(k - 1) D_j^2}{\Pi}, \qquad
   D_{j+1} = D_j - u_j.
   $$

   For sufficiently large $M$ we have $(k - 1) c M / \Pi \le 1/2$. Induction gives $0 < D_j \le cM$ and

   $$
   \frac{1}{D_{j+1}} - \frac{1}{D_j}
   = \frac{k - 1}{\Pi} \cdot \frac{1}{1 - (k - 1) D_j / \Pi}
   \le \frac{2(k - 1)}{\Pi}.
   $$

   In particular, summing from $0$ to $j - 1$ yields

   <a id="1_base/2_sampling::ineq::time"></a>`ineq::time`
   $$
   \frac{D_j}{\Pi} \ge \frac{1}{b_* N / c + 2(k - 1) j}.
   $$

2. **One offer step.**
   Condition on the initial data and the first $j$ offers, and write $\mathbb{E}_j$ for the conditional expectation. Set $x_v = d_j(v) - D_j$. For $v \in V_j$, let $\Gamma(v)$ denote the set of all other vertices belonging to active edges through $v$. Linearity implies $|\Gamma(v)| = (k - 1) d_j(v)$, and membership is symmetric: $w \in \Gamma(v)$ if and only if $v \in \Gamma(w)$.

   Let $Y_v$ count the vertices of $\Gamma(v)$ removed at offer $j + 1$, with $Y_v = 0$ if that offer is rejected. If $v$ survives, its active degree drops by exactly $Y_v$, because the active edges through $v$ are disjoint off $v$ and the accepted edge meets each of them at most once. Each $w \in \Gamma(v)$ is removed with conditional probability $d_j(w) / \Pi$, giving

   $$
   0 \le Y_v \le k, \qquad
   \Pi \mathbb{E}_j[Y_v] = \sum_{w \in \Gamma(v)} d_j(w), \qquad
   \Pi\bigl(u_j - \mathbb{E}_j[Y_v]\bigr) = -(k - 1) D_j x_v - \sum_{w \in \Gamma(v)} x_w.
   $$

   Define the quadratic potential $Z_j = \sum_{v \in V_j} (d_j(v) - D_j)^2$. For a surviving vertex the updated deviation is $x_v + u_j - Y_v$. Retaining the corresponding nonnegative squares for removed vertices as well yields

   $$
   \mathbb{E}_j[Z_{j+1}]
   \le Z_j + 2 \sum_{v \in V_j} x_v \bigl(u_j - \mathbb{E}_j[Y_v]\bigr) + \sum_{v \in V_j} \mathbb{E}_j\bigl[(u_j - Y_v)^2\bigr].
   $$

   In the middle sum, the diagonal term becomes nonpositive after multiplying by $x_v$. For the off-diagonal terms, applying $-2 x_v x_w \le x_v^2 + x_w^2$ and symmetry bounds the middle sum, including its factor of $2$, by $2(k - 1) b_* M Z_j / \Pi$. Moreover, since $N \ge M$,

   $$
   \Pi \mathbb{E}_j[Y_v^2] \le k |\Gamma(v)| b_* M = O(M^2), \qquad
   \Pi u_j^2 = O(M^4 / \Pi) = O(M^2),
   $$

   so the final sum is $O(N M^2 / \Pi) = O(M)$.

3. **Control over a fixed horizon.**
   Taking full expectations and iterating from the initial error bound gives, for every fixed integer $s \ge 1$ and $0 \le j \le sN$,

   $$
   \mathbb{E}[Z_j]
   \le \bigl(1 + 2(k - 1) / N\bigr)^j \bigl(C_0 N M + O(jM)\bigr)
   = O_s(N M).
   $$

   Each active edge is offered with probability $1 / \Pi$ and removes $k$ vertices. Setting $v_j = \mathbb{E}[|V_j|]$, Cauchy–Schwarz over vertices and then over the random data gives

   $$
   v_j - v_{j+1}
   = \frac{1}{\Pi} \mathbb{E}\biggl[\sum_{v \in V_j} d_j(v)\biggr]
   \ge \frac{D_j}{\Pi} v_j - \frac{\sqrt{b_* N \mathbb{E}[Z_j]}}{\Pi}
   = \frac{D_j}{\Pi} v_j - O_s(M^{-1/2}).
   $$

4. **Choice of stopping time.**
   Summing over $0 \le j < sN$ and using $v_j \ge v_{sN}$, $v_0 \le b_* N$, and the decreasing lower bound [time](#1_base/2_sampling::ineq::time) yields

   $$
   v_{sN} \int_0^s \frac{\mathrm{d}y}{b_* / c + 2(k - 1) y}
   \le v_{sN} \sum_{j=0}^{sN - 1} \frac{D_j}{\Pi}
   \le b_* N + O_s(N M^{-1/2}).
   $$

   The integral diverges as $s \to \infty$, including when $k = 1$. Choose $s$ so that the integral exceeds $(b_* + 1) / \xi$, and then choose $M_0$ large enough that the $O_s(N M^{-1/2})$ error is at most $N$ for all $M \ge M_0$. $\blacksquare$

---

<a id="1_base/2_sampling::lem::queries"></a>`lem::queries` << [def::offers](#1_base/2_sampling::def::offers)

**Lemma (Information queried at a vertex).**
Suppose part of the initial data is a table indexed by blocks, and the remaining initial data specify, before reading the table, at most $a$ blocks for each potential edge such that agreement of two tables on those blocks guarantees identical eligibility of that edge. The padded list of potential edges stays fixed, and the same offer sequence is applied to all tables independently of the initial data.

Fix a vertex $v$ and an integer $s \ge 1$. There exists a set $\mathcal{Q}(v)$ of blocks, determined without reading the table, such that agreement of two tables on $\mathcal{Q}(v)$ determines which edge, if any, is accepted through $v$ in $sN$ offers. Conditionally on the initial data other than the table,

$$
\mathbb{E}[|\mathcal{Q}(v)|] \le a \sum_{\ell \ge 1} k^{\ell - 1} \frac{s^\ell}{\ell!}.
$$

**Proof.**

1. **Backwards closure and simultaneous determination.**
   Construct a set of included offers as follows: start with all offers of potential edges containing $v$, and whenever an offer is included, also include every earlier offer whose potential edge meets it, repeating until closure. Retain the offer times even if an edge is offered more than once, and define $\mathcal{Q}(v)$ as the union of the block lists of all included offers.

   Proceeding in chronological order, every included offer can be evaluated from the table entries on $\mathcal{Q}(v)$ alone: an eligible edge starts with all its vertices live, whether any of them has already been removed is determined by earlier meeting offers (all of which were included), and ineligible edges are always rejected. This proves the simultaneous determination across all tables.

2. **Chain-counting expectation bound.**
   Every included offer terminates a chain of strictly decreasing times beginning with an edge through $v$ in which consecutive edges intersect. For any $\ell$ specified decreasing times, expose the offers in decreasing order of time. The first contains $v$ with probability at most $b_* M / \Pi = 1 / N$, and each subsequent offer intersects the previous edge with conditional probability at most $k b_* M / \Pi = k / N$. There are at most $(sN)^\ell / \ell!$ choices of $\ell$ decreasing times. Counting chains and charging at most $a$ blocks to each earliest offer proves the expectation bound. $\blacksquare$
