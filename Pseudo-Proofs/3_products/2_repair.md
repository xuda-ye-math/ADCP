---
namespace: 3_products/2_repair
imports:
  - ../1_base/1_products.md
  - 1_prefix.md
---

# Covering prescribed sets of suffixes

We convert open-neighborhood labelings into dominating sets for prescribed suffix targets $V(A) \times S \subseteq V(A \square B)$, iterating the prefix–suffix split to drive the remainder cost to an arbitrarily high power of $D / (1 + \bar{d}(A))$.

---

<a id="3_products/2_repair::def::moments"></a>`def::moments` << [1_base/1_products::def::system](../1_base/1_products.md#1_base/1_products::def::system)

**Definition (Factor degree moments).**
Keep track of the factor list $(G_i)_{i \in I}$ defining a Cartesian product $A$. Writing $d_i$ for the degree of a uniform random vertex in $G_i$, define

$$
E_2(A) = \sum_{i \in I} \mathbb{E}[d_i^2].
$$

By independence of the uniform coordinates,

$$
\mathbb{E}[d_A^2] = \bar{d}(A)^2 + \sum_{i \in I} \bigl(\mathbb{E}[d_i^2] - \bar{d}(G_i)^2\bigr) \le \bar{d}(A)^2 + E_2(A),
$$

where $\mathbb{E}[d_i^2] \ge \bar{d}(G_i)^2$ and $\mathbb{E}[d_i^2] \ge \bar{d}(G_i)$ hold by nonnegativity of variance and integrality of vertex degrees.

---

<a id="3_products/2_repair::def::scale"></a>`def::scale` << [1_base/1_products::def::system](../1_base/1_products.md#1_base/1_products::def::system), [def::moments](#3_products/2_repair::def::moments)

**Definition (Grouping hypothesis).**
A real parameter $D \ge 1$ satisfies the grouping hypothesis for a product $A$ with factor list $(G_i)_{i \in I}$ if $\bar{d}(G_i) \le D$ for every $i \in I$ and

$$
E_2(H') \le D \bar{d}(H')
$$

for every subproduct $H'$ of $A$ with $\bar{d}(H') \ge D$, where a subproduct uses a sublist of the given factors (retaining multiplicities at distinct indices).

---

<a id="3_products/2_repair::lem::bounds"></a>`lem::bounds` << [1_base/1_products::def::system](../1_base/1_products.md#1_base/1_products::def::system), [def::moments](#3_products/2_repair::def::moments), [def::scale](#3_products/2_repair::def::scale), [3_products/1_prefix::def::block](1_prefix.md#3_products/1_prefix::def::block)

**Lemma (Sufficient conditions and block admissibility).**

1. Either a common factor maximum degree bound $D \ge 1$ or the global second-moment bound $E_2(A) \le D^2$ with $D \ge 1$ implies the grouping hypothesis<sup>[scale](#3_products/2_repair::def::scale)</sup>.
2. If $D \ge 1$ satisfies the grouping hypothesis for $A$, $b \ge D$ is an integer, and $H'$ is a subproduct of $A$ with $b \le \bar{d}(H') \le b + D$, then $H'$ is admissible at scale $b$<sup>[block](1_prefix.md#3_products/1_prefix::def::block)</sup>.

**Proof.**

1. **Sufficient conditions.**
   If every factor has maximum degree at most $D$, then $d_i^2 \le D d_i$ pointwise, giving $\mathbb{E}[d_i^2] \le D \bar{d}(G_i)$ and hence $E_2(H') \le D \bar{d}(H')$ for every subproduct $H'$. If $E_2(A) \le D^2$, then $\bar{d}(G_i)^2 \le \mathbb{E}[d_i^2] \le D^2$ gives $\bar{d}(G_i) \le D$, and every subproduct $H'$ with $\bar{d}(H') \ge D$ satisfies $E_2(H') \le E_2(A) \le D^2 \le D \bar{d}(H')$.

2. **Admissibility of grouped subproducts.**
   Since $b \ge D$, we have $\bar{d}(H') \le b + D \le 2b$. Using [moments](#3_products/2_repair::def::moments) and the grouping hypothesis gives

   $$
   \mathbb{E}[d_{H'}^2] \le \bar{d}(H')^2 + E_2(H') \le 4b^2 + 2 D b \le 6b^2,
   $$

   so $H'$ satisfies [block](1_prefix.md#3_products/1_prefix::def::block). $\blacksquare$

---

<a id="3_products/2_repair::def::target"></a>`def::target` << [1_base/1_products::def::system](../1_base/1_products.md#1_base/1_products::def::system)

**Definition (Partial domination of suffixes).**
For a subset $S \subseteq V(B)$, write $\pi_B(S) = |S| / |V(B)|$, and let $g(B; S)$ be the minimum of $\pi_B(Z)$ over sets $Z \subseteq V(B)$ whose closed neighborhoods cover $S$, with centers allowed outside $S$. For another graph $A$, set

$$
g(A, B; S) = g(A \square B; V(A) \times S) \le g(B; S),
$$

where the inequality follows by placing an optimal cover of $S$ at every vertex of $A$.

---

<a id="3_products/2_repair::lem::recur"></a>`lem::recur` << [1_base/1_products::def::system](../1_base/1_products.md#1_base/1_products::def::system), [1_base/1_products::def::seen](../1_base/1_products.md#1_base/1_products::def::seen), [def::target](#3_products/2_repair::def::target)

**Lemma (One-step suffix repair).**
If a graph $P$ admits a labeling $\psi$ with $L_\psi$ labels, then for any graphs $A'$ and $B$ and any subset $S \subseteq V(B)$,

$$
g(P \square A', B; S)
\le \frac{\pi_B(S)}{L_\psi} + \frac{e(\psi)}{L_\psi} g(A', B; S).
$$

**Proof.**
Let $Z \subseteq V(A' \square B)$ be a minimum cover of $V(A') \times S$. For each label $c$, take the union of the two sets

$$
\{x \in V(P) : \psi(x) = c\} \times V(A') \times S
\qquad \text{and} \qquad
\{x \in V(P) : c \notin U_\psi(x)\} \times Z.
$$

Every word with last entry in $S$ whose first entry $x$ has a neighbor labeled $c$ reaches the first set by one move in $P$; every remaining target word is covered by the copy of $Z$ at $x$. As $c$ ranges over the $L_\psi$ labels, the first sets partition $V(P) \times V(A') \times S$, while the second sets count each copy of $Z$ at $x$ once per label missing from $U_\psi(x)$. Averaging the sum of their cardinalities yields the bound by [seen](../1_base/1_products.md#1_base/1_products::def::seen). $\blacksquare$

---

<a id="3_products/2_repair::thm::partial"></a>`thm::partial` << [1_base/1_products::def::system](../1_base/1_products.md#1_base/1_products::def::system), [def::moments](#3_products/2_repair::def::moments), [def::scale](#3_products/2_repair::def::scale), [def::target](#3_products/2_repair::def::target)

**Theorem (Suffix-repair covering estimate).**
For each $\varepsilon > 0$ and each integer $k \ge 1$, there exists a constant $C_{\varepsilon, k} > 0$ such that, for every product $A$ and real $D \ge 1$ satisfying the grouping hypothesis<sup>[scale](#3_products/2_repair::def::scale)</sup>, every graph $B$, and every $S \subseteq V(B)$,

$$
g(A, B; S)
\le \frac{1 + \varepsilon}{1 + \bar{d}(A)} \pi_B(S) + C_{\varepsilon, k} \left(\frac{D}{1 + \bar{d}(A)}\right)^k g(B; S).
$$

**Proof.**

1. **Choice of parameters and base case.**
   Choose $0 < \theta < 1 / 8$ and then $0 < \eta \le \theta / 2$ small enough that

   <a id="3_products/2_repair::ineq::small"></a>`ineq::small`
   $$
   (1 + \varepsilon / 2)(1 - 4\theta) \ge 1, \qquad
   6\eta (1 + \varepsilon) \le \frac{\varepsilon \theta}{2}, \qquad
   6\eta \le \theta^k.
   $$

   Let $N_1 \ge 1$ be given by [uniform](1_prefix.md#3_products/1_prefix::thm::uniform) for $\eta$, set $C_{\varepsilon, k} = (N_1 / \theta)^k$, and induct on the number of factors of $A$. If $\theta (1 + \bar{d}(A)) \le N_1 D$, then $C_{\varepsilon, k} (D / (1 + \bar{d}(A)))^k \ge 1$ and [target](#3_products/2_repair::def::target) suffices; this includes the empty product.

2. **Grouping into prefix blocks.**
   Assume $\theta (1 + \bar{d}(A)) > N_1 D$, and put $b = \lfloor (1 - 2\theta)(1 + \bar{d}(A)) / N_1 \rfloor$. Since $(1 + \bar{d}(A)) / N_1 > D / \theta$, $D \ge 1$, and $\theta < 1 / 8$, we have $b \ge D$. Using $N_1 \le N_1 D < \theta (1 + \bar{d}(A))$ gives

   $$
   (1 - 3\theta)\bigl(1 + \bar{d}(A)\bigr) \le N_1 b, \qquad
   N_1 (b + D) \le (1 - \theta)\bigl(1 + \bar{d}(A)\bigr) \le \bar{d}(A).
   $$

   Group successive factors of $A$, closing each group as soon as its average degree reaches $b$. Each group has average degree in $[b, b + D]$, so at least $N_1$ groups can be formed. Their product $P$ admits a labeling $\psi$ from [uniform](1_prefix.md#3_products/1_prefix::thm::uniform) because each group is admissible at scale $b$ by part 2 of [bounds](#3_products/2_repair::lem::bounds). The remaining factors form a strictly shorter product $A'$ inheriting the grouping hypothesis, with $1 + \bar{d}(A') = 1 + \bar{d}(A) - \bar{d}(P) \ge \theta (1 + \bar{d}(A))$.

3. **Inductive step.**
   By [uniform](1_prefix.md#3_products/1_prefix::thm::uniform) and $e(\psi) = L_\psi - u(\psi) \le 3\eta N_1 b$,

   $$
   L_\psi \ge u(\psi) \ge (1 - 2\eta) N_1 b \ge (1 - 4\theta)\bigl(1 + \bar{d}(A)\bigr), \qquad
   \frac{e(\psi)}{L_\psi} \le \frac{3\eta}{1 - 2\eta} \le 6\eta.
   $$

   Applying [recur](#3_products/2_repair::lem::recur) and the induction hypothesis on $A'$ yields

   $$
   g(A, B; S)
   \le \left(\frac{1 + \varepsilon / 2}{1 + \bar{d}(A)} + \frac{6\eta (1 + \varepsilon)}{\theta \bigl(1 + \bar{d}(A)\bigr)}\right) \pi_B(S)
       + \frac{6\eta}{\theta^k} C_{\varepsilon, k} \left(\frac{D}{1 + \bar{d}(A)}\right)^k g(B; S).
   $$

   The three inequalities in [small](#3_products/2_repair::ineq::small) complete the induction. $\blacksquare$
