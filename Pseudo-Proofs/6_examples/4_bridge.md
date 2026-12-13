---
namespace: 6_examples/4_bridge
imports:
  - ../1_base/1_products.md
  - ../3_products/2_repair.md
  - ../3_products/5_codes.md
  - ../5_criterion/1_surplus.md
  - ../5_criterion/3_test.md
---

# Bridge graphs and densities above one

Joining a clique to a path by a single bridge edge leaves a sparse all-path region whose domination cost can push $\mathcal{D}(H)$ arbitrarily far above $1$ even while $\mathcal{S}_0(H) = 0$ and the ratio of maximum factor degree to $1 + \bar{d}(H)$ tends to $0$.

---

<a id="6_examples/4_bridge::prop::bridge"></a>`prop::bridge` << [1_base/1_products::def::system](../1_base/1_products.md#1_base/1_products::def::system)

**Proposition (Bridge graphs).**
Join a clique on $m$ vertices by a single edge to an endpoint of a disjoint path on $m$ vertices, and denote the resulting connected graph by $G_m$. For $H = G_m^{\square n}$, as $m, n \to \infty$ at arbitrary relative rates,

$$
\mathcal{D}(H) = 1 + \frac{1 + \bar{d}(H)}{(2 n + 1) 2^n} + o(1), \qquad
\bar{d}(H) = \frac{n (m + 1)}{2}.
$$

**Proof.**

1. **Lower bound.**
   Each factor $G_m$ has $2 m$ vertices and $\binom{m}{2} + m$ edges, giving $\bar{d}(G_m) = (m + 1) / 2$ and $\bar{d}(H) = n (m + 1) / 2$. Let $Z(\mathbf{x})$ count the clique letters in a uniform word $\mathbf{x} \in V(H)$, so $Z \sim \operatorname{Bin}(n, 1 / 2)$. Assign weights

   $$
   w(\mathbf{x}) = \frac{\mathbf{1}_{\{Z(\mathbf{x}) = 0\}}}{2 n + 1} + \frac{\mathbf{1}_{\{Z(\mathbf{x}) \ge 3\}}}{1 + d_H(\mathbf{x}) + m}.
   $$

   A center with $Z \le 1$ reaches only words with $Z \le 2$: if $Z = 0$ it covers at most $2 n + 1$ words with $Z = 0$, and if $Z = 1$ it covers at most $1$ such word across the bridge edge. A center $\mathbf{y}$ with $Z(\mathbf{y}) \ge 2$ cannot reach $Z = 0$, and every word $\mathbf{x} \in N_H[\mathbf{y}]$ satisfies $d_H(\mathbf{x}) \ge d_H(\mathbf{y}) - m$ because changing one letter changes its degree by at most $m$.

   Thus $\sum_{\mathbf{x} \in N_H[\mathbf{y}]} w(\mathbf{x}) \le 1$ for every $\mathbf{y} \in V(H)$, so part 1 of [weight](../1_base/1_products.md#1_base/1_products::lem::weight) and Cauchy–Schwarz yield

   $$
   \mathcal{D}(H)
   \ge \bigl(1 + \bar{d}(H)\bigr) \mathbb{E}[w]
   \ge \frac{1 + \bar{d}(H)}{(2 n + 1) 2^n} + \frac{\bigl(1 + \bar{d}(H)\bigr) \mathbb{P}(Z \ge 3)^2}{1 + \bar{d}(H) + m}.
   $$

   Since $m / (1 + \bar{d}(H)) \le 2 / n$ and $\mathbb{P}(Z \le 2) \le 4 \mathbb{E}[2^{-Z}] = 4 (3 / 4)^n$, the second term tends to $1$ uniformly as $m, n \to \infty$.

2. **Upper bound on clique-bearing parts.**
   Partition $V(H)$ according to the set of clique coordinates. Fix $\varepsilon > 0$. By [covering](../3_products/5_codes.md#3_products/5_codes::cor::covering) and [balls](../3_products/5_codes.md#3_products/5_codes::lem::balls), there exists an integer $J \ge 1 / \varepsilon$ such that for all $j \ge J$ and all $m \ge 2$,

   $$
   g(K_m^{\square j}) \le \frac{1 + \varepsilon}{1 + j (m - 1)} \le \frac{(1 + \varepsilon)^2}{(j + 1)(m - 1)},
   $$

   where the second inequality uses $1 + j (m - 1) > j (m - 1) \ge (j + 1)(m - 1) / (1 + \varepsilon)$. Covering the clique coordinates in each part with $Z \ge J$ while holding path letters fixed yields normalized cost at most $(1 + \varepsilon)^2 (1 + \bar{d}(H)) \mathbb{E}[(Z + 1)^{-1}] / (m - 1)$. Using the binomial identity

   $$
   \mathbb{E}\left[\frac{1}{Z + 1}\right]
   = \frac{1}{2^n} \sum_{j=0}^n \frac{1}{j + 1} \binom{n}{j}
   = \frac{2 - 2^{-n}}{n + 1},
   $$

   this upper bound tends to $(1 + \varepsilon)^2$ uniformly as $m, n \to \infty$. For $1 \le Z < J$, fixing one clique letter and varying the others uses a fraction $1 / m$ of each part, contributing at most

   $$
   \frac{1 + \bar{d}(H)}{m} \mathbb{P}(Z < J) = O_J\bigl(n (3 / 4)^n\bigr) = o(1).
   $$

3. **Upper bound on the all-path part.**
   On the remaining part $Z = 0$, number the path vertices $0, \dots, m - 1$ consecutively and color by $\sum_{i=1}^n i x_i \bmod (2 n + 1)$. Every word without a path-endpoint letter sees all $2 n + 1$ residues in its closed neighborhood, so selecting a smallest color class together with all words containing an endpoint letter uses at most a fraction $1 / (2 n + 1) + 2 n / m$ of this part. The endpoint words add normalized cost at most

   $$
   \frac{2 n \bigl(1 + \bar{d}(H)\bigr)}{m 2^n} = O\left(\frac{n^2}{2^n}\right) = o(1).
   $$

   Adding the three contributions and letting $\varepsilon \downarrow 0$ yields the claimed asymptotic. $\blacksquare$

---

<a id="6_examples/4_bridge::cor::growth"></a>`cor::growth` << [1_base/1_products::def::system](../1_base/1_products.md#1_base/1_products::def::system), [3_products/2_repair::def::moments](../3_products/2_repair.md#3_products/2_repair::def::moments), [5_criterion/1_surplus::def::surplus](../5_criterion/1_surplus.md#5_criterion/1_surplus::def::surplus), [5_criterion/3_test::def::gap](../5_criterion/3_test.md#5_criterion/3_test::def::gap)

**Corollary (Failure of the gap condition with zero surplus).**
Let $m = m_n \to \infty$ and put $H = G_m^{\square n}$ as in [bridge](#6_examples/4_bridge::prop::bridge). For all $n \ge 2$ and every $\delta \ge 0$, we have $\mathcal{S}_\delta(H) = 0$. For every $c \ge 0$,

$$
\mathcal{D}(H) \longrightarrow 1 + c
\quad \Longleftrightarrow \quad
\frac{m}{2^n} \longrightarrow 4 c,
$$

and $\mathcal{D}(H) \to +\infty$ if and only if $m / 2^n \to +\infty$. Whenever $\liminf m / 2^n > 0$, the gap condition<sup>[gap](../5_criterion/3_test.md#5_criterion/3_test::def::gap)</sup> fails with $\bar{d}(H)^2 / E_2(H) - \log(1 + \bar{d}(H)) \to -\infty$.

**Proof.**

1. **Zero surplus and asymptotic equivalences.**
   For $n \ge 2$, the maximum factor degree $m$ satisfies $m \le 1 + \bar{d}(H)$, so $|N_i(S)| \le (1 + \bar{d}(H)) |S|$ in every factor and hence $\mathcal{S}_\delta(H) = 0$ for all $\delta \ge 0$. Rewriting the extra term in [bridge](#6_examples/4_bridge::prop::bridge) as

   $$
   \frac{1 + \bar{d}(H)}{(2 n + 1) 2^n}
   = \frac{n}{2 (2 n + 1)} \frac{m}{2^n} + \frac{n + 2}{2 (2 n + 1) 2^n}
   $$

   gives both equivalences because the coefficient of $m / 2^n$ tends to $1 / 4$ and the second term vanishes.

2. **Failure of the second-moment gap.**
   In $G_m$, the $m$ clique vertices have degrees $m - 1$ or $m$ while the $m$ path vertices have degrees at most $2$, so $E_2(H) \sim n m^2 / 2$ and $\bar{d}(H)^2 / E_2(H) \sim n / 2$.

   Whenever $\liminf m / 2^n > 0$, we eventually have $m \ge b 2^n$ for some $b > 0$ and thus $\log(1 + \bar{d}(H)) \ge n \log 2$ eventually. Since $\log 2 > 1 / 2$, the difference $\bar{d}(H)^2 / E_2(H) - \log(1 + \bar{d}(H))$ tends to $-\infty$. $\blacksquare$
