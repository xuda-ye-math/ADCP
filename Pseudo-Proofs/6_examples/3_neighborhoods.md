---
namespace: 6_examples/3_neighborhoods
imports:
  - ../1_base/1_products.md
  - ../3_products/2_repair.md
  - ../4_bounds/3_lower.md
  - ../4_bounds/2_upper.md
  - ../5_criterion/1_surplus.md
  - ../5_criterion/3_test.md
---

# Slack necessity and graphs with identical degree data

We show first that the positive slack $\delta > 0$ in the factor-level surplus criterion is necessary, and then that local degree statistics alone cannot determine $\lim \mathcal{D}(G_n^{\square n})$ because neighborhood overlaps among high-degree hubs govern the surplus.

---

<a id="6_examples/3_neighborhoods::prop::slack"></a>`prop::slack` << [1_base/1_products::def::system](../1_base/1_products.md#1_base/1_products::def::system), [3_products/2_repair::def::moments](../3_products/2_repair.md#3_products/2_repair::def::moments), [5_criterion/3_test::def::gap](../5_criterion/3_test.md#5_criterion/3_test::def::gap), [5_criterion/1_surplus::def::surplus](../5_criterion/1_surplus.md#5_criterion/1_surplus::def::surplus)

**Proposition (Necessity of positive slack).**
There exists a sequence of trees $T_n$ whose powers $H = T_n^{\square n}$ satisfy the second-moment gap condition<sup>[gap](../5_criterion/3_test.md#5_criterion/3_test::def::gap)</sup> and $\mathcal{D}(H) \to 1$, while $\mathcal{S}_0(H) = \mathcal{S}_H(1 + \bar{d}(H)) \to 1$.

**Proof.**

1. **Tree construction and gap condition.**
   Set $m = \lceil 2 n + 2 \sqrt{n} \rceil$ and $N = \lceil \sqrt{n} m \rceil$. For large $n$, join the center of a star on $m$ vertices by a single edge to an endpoint of a disjoint path on $N - m$ vertices to form a tree $T_n$ (taking $T_n = K_2$ for finitely many small $n$). Its average degree is $2 - 2 / N$, its maximum degree is $m$, and its degree second moment is at most $4 + m^2 / N$. For $H = T_n^{\square n}$,

   $$
   \bar{d}(H) = n (2 - 2 / N), \qquad E_2(H) \le n (4 + m^2 / N) = O(n^{3 / 2}),
   $$

   so $\bar{d}(H)^2 / E_2(H)$ grows at least as a positive constant multiple of $\sqrt{n}$, verifying the gap condition<sup>[gap](../5_criterion/3_test.md#5_criterion/3_test::def::gap)</sup>.

2. **Positive-slack vanishing versus zero-slack surplus.**
   Because $m / (1 + \bar{d}(H)) \to 1$, for every fixed $\delta > 0$ we eventually have $m \le (1 + \delta)(1 + \bar{d}(H))$, giving $|N_i(S)| \le m |S| \le (1 + \delta)(1 + \bar{d}(H)) |S|$ and hence $\mathcal{S}_\delta(H) = 0$; therefore [criterion](../5_criterion/3_test.md#5_criterion/3_test::thm::criterion) yields $\mathcal{D}(H) \to 1$. At $\delta = 0$, removing any vertex of degree at most $2$ from a candidate set loses at most $2$ neighbors and saves $1 + \bar{d}(H) > 2$, while $m > 1 + \bar{d}(H)$ eventually. Hence the star center alone attains the maximum in [surplus](../5_criterion/1_surplus.md#5_criterion/1_surplus::def::surplus), giving

   $$
   \mathcal{S}_0(H) = \frac{n \bigl(m - 1 - \bar{d}(H)\bigr)}{N} \longrightarrow 1,
   $$

   since $m - 1 - \bar{d}(H) \sim 2 \sqrt{n}$ and $N \sim 2 n^{3 / 2}$. $\blacksquare$

---

<a id="6_examples/3_neighborhoods::prop::pairs"></a>`prop::pairs` << [1_base/1_products::def::system](../1_base/1_products.md#1_base/1_products::def::system)

**Proposition (Connected graphs with identical degree data).**
For any $1 < a < 2$ and $c > 0$, there exist sequences of connected graphs $G_n$ and $G'_n$ with identical degree sequences, identical numbers of edges between every pair of degrees, and identical joint distributions of vertex degree and maximum neighbor degree, such that

$$
\mathcal{D}(G_n^{\square n}) \longrightarrow 1, \qquad
\mathcal{D}\bigl((G'_n)^{\square n}\bigr) \longrightarrow e^{-c} + \frac{1 - e^{-c}}{a}.
$$

**Proof.**

1. **Construction.**
   Choose even $k \sim \sqrt{n}$, integer $\ell \sim a n$, and integer $N \sim n k \ell / c$ (setting $G_n = G'_n = K_2$ for finitely many small $n$).

   In both $G_n$ and $G'_n$, take $k$ hub vertices divided into two equal groups, a single vertex $z$ adjacent to all $k$ hubs, two sets $U_1, U_2$ of $\ell$ vertices each, $k \ell$ leaves, and a path on the remaining vertices joined at one endpoint to $z$ so that the total order is $N$.

   In $G_n$, join the first hub group completely to $U_1$, join the second hub group completely to $U_2$, and attach $\ell$ private leaves to each hub. In $G'_n$, join the first hub group completely to $U_1 \cup U_2$ and attach $2 \ell$ private leaves to each hub of the second group. Both graphs are connected through $z$.

2. **Degree data and moments.**
   In both graphs, every hub has degree $2 \ell + 1$, every vertex of $U_1 \cup U_2$ has degree $k / 2$, $z$ has degree $k + 1$, there are $k \ell$ hub-to-$(U_1 \cup U_2)$ edges and $k \ell$ hub-to-leaf edges, and for large $n$ the maximum neighbor degree at every vertex agrees (namely $k + 1$ at every hub, $2 \ell + 1$ at $z$, at all leaves, and at all vertices of $U_1 \cup U_2$, and identically along the path).

   In either graph, the path has $N - O(k \ell)$ vertices and there are $O(k \ell)$ other edges, so $\bar{d} \to 2$ and the degree second moment is $O(1 + (k \ell^2 + \ell k^2) / N) = O(1)$. Hence $\bar{d} \sim 2 n$ and $E_2 = O(n)$ for both powers, verifying the gap condition<sup>[gap](../5_criterion/3_test.md#5_criterion/3_test::def::gap)</sup>.

3. **Limit one for $G_n^{\square n}$.**
   For $G_n^{\square n}$ and any fixed $\delta > 0$, at threshold $r = (1 + \delta)(1 + \bar{d}(G_n^{\square n}))$ every non-hub has degree at most $r$ for large $n$ and may be omitted from a maximizing set in [surplus](../5_criterion/1_surplus.md#5_criterion/1_surplus::def::surplus). Any set of $u$ hubs has at most $2 \ell + 1 + \ell u$ neighbors; since $\ell < 1 + \bar{d}(G_n^{\square n})$ eventually,

   $$
   \mathcal{S}_\delta(G_n^{\square n}) \le \frac{n (2 \ell + 1)}{N} = o(1),
   $$

   and [criterion](../5_criterion/3_test.md#5_criterion/3_test::thm::criterion) gives $\mathcal{D}(G_n^{\square n}) \to 1$.

4. **Lower bound for $(G'_n)^{\square n}$.**
   Write $H' = (G'_n)^{\square n}$, and let $\mathcal{E}$ be the event that a uniform word has at least one letter that is a private leaf or belongs to $U_1 \cup U_2 \cup \{z\}$. A private leaf occurs with probability $1 - (1 - k \ell / N)^n \to 1 - e^{-c}$, while a letter in $U_1 \cup U_2 \cup \{z\}$ occurs with probability at most $n (2 \ell + 1) / N = o(1)$, so $\mathbb{P}(\mathcal{E}) \to 1 - e^{-c}$.

   Set $h = (1 + \bar{d}(H'))^{3 / 4}$; eventually only the hubs have degree exceeding $h$, and every typical word reached by changing a hub letter belongs to $\mathcal{E}$. Define $w(\mathbf{x})$ to be $0$ on atypical words, $1 / (1 + \bar{d}(H') + 2h)$ on typical words outside $\mathcal{E}$, and $\min(1 / (1 + \bar{d}(H') + 2h), 1 / (2 \ell + 1))$ on typical words in $\mathcal{E}$. By [typical_mass](../4_bounds/3_lower.md#4_bounds/3_lower::lem::typical_mass) and part 1 of [weight](../1_base/1_products.md#1_base/1_products::lem::weight), every closed neighborhood has total weight at most $1$, and multiplying $\mathbb{E}[w]$ by $1 + \bar{d}(H')$ yields the lower limit since $(1 + \bar{d}(H')) / (2 \ell + 1) \to 1 / a$.

5. **Upper bound for $(G'_n)^{\square n}$.**
   Cover words containing a private leaf by selecting all words with no earlier private leaf and a hub of the second group at that position, at relative cost at most

   $$
   \frac{k}{2 N} \sum_{i=1}^n \left(1 - \frac{k \ell}{N}\right)^{i - 1}
   = \frac{1 - (1 - k \ell / N)^n}{2 \ell}.
   $$

   Cover words without private leaves using a minimum dominating set of the $n$th power of the graph obtained by deleting the private leaves. Deleting $k \ell = o(N)$ vertices and edges keeps the average degree asymptotic to $2$ and the degree second moment bounded, so [upper](../4_bounds/2_upper.md#4_bounds/2_upper::thm::upper) bounds the remaining dominating fraction by $(1 + o(1)) / (2 n)$. Multiplying by $(1 - k \ell / N)^n$, adding the first cost, and scaling by $1 + \bar{d}(H') \sim 2 n$ gives the matching upper limit. $\blacksquare$
