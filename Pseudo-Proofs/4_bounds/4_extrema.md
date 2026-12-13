---
namespace: 4_bounds/4_extrema
imports:
  - ../1_base/1_products.md
  - ../3_products/2_repair.md
  - 2_upper.md
  - 3_lower.md
  - ../3_products/3_limits.md
---

# Extremal envelopes and uniform-convergence thresholds

We determine the exact asymptotic extremal values of $\mathcal{D}(H)$ over products of prescribed average degree $\mu$ under a factor maximum degree cap $D$ or a second-moment budget $R$, and deduce the exact thresholds for uniform convergence to $1$.

---

<a id="4_bounds/4_extrema::def::families"></a>`def::families` << [1_base/1_products::def::system](../1_base/1_products.md#1_base/1_products::def::system), [3_products/2_repair::def::moments](../3_products/2_repair.md#3_products/2_repair::def::moments), [4_bounds/2_upper::def::budget](2_upper.md#4_bounds/2_upper::def::budget)

**Definition (Moment and degree-cap classes).**
For a positive rational $\mu$ and a real $R \ge 1$, let $\mathcal{M}(\mu, R)$ consist of all finite lists of graphs $H = G_1 \square \cdots \square G_n$ with average degree $\bar{d}(H) = \mu$ satisfying the second-moment budget $E_2(H) \le R \mu$. For an integer $D \ge 1$, let $\mathcal{C}(\mu, D)$ consist of the lists with average degree $\mu$ in which every factor has maximum degree at most $D$.

Since $d_i^2 \le D d_i$ under the degree cap, we have $\mathcal{C}(\mu, D) \subseteq \mathcal{M}(\mu, D)$.

---

<a id="4_bounds/4_extrema::lem::fill"></a>`lem::fill` << [1_base/1_products::def::system](../1_base/1_products.md#1_base/1_products::def::system), [3_products/2_repair::def::moments](../3_products/2_repair.md#3_products/2_repair::def::moments), [def::families](#4_bounds/4_extrema::def::families)

**Lemma (Exact mean adjustment).**
Every rational $a \ge 0$ is realized as the average degree of a list of factors of maximum degree at most $1$ satisfying $E_2(H) = a$. In particular, both $\mathcal{C}(\mu, D)$ and $\mathcal{M}(\mu, R)$ are nonempty for every positive rational $\mu$, integer $D \ge 1$, and real $R \ge 1$.

**Proof.**
Take $\lfloor a \rfloor$ single edges $K_2$ together with one factor in which a fraction $a - \lfloor a \rfloor$ of the vertices are paired in disjoint edges and the rest are isolated, using order twice a denominator of $a - \lfloor a \rfloor$. Since all vertex degrees lie in $\{0, 1\}$, we have $d_i^2 = d_i$ pointwise and thus $E_2(H) = a$. This allows adjusting any average degree exactly without increasing $E_2(H) - \bar{d}(H)$. $\blacksquare$

---

<a id="4_bounds/4_extrema::lem::cliques"></a>`lem::cliques` << [1_base/1_products::def::system](../1_base/1_products.md#1_base/1_products::def::system), [def::families](#4_bounds/4_extrema::def::families)

**Lemma (Clique-and-isolated construction).**
For every positive rational $\mu$ and integer $D \ge 1$,

$$
\sup_{H \in \mathcal{C}(\mu, D)} \mathcal{D}(H) \ge (1 + \mu) e^{-\mu / D} + \bigl(1 - e^{-\mu / D}\bigr)^2.
$$

**Proof.**
For each integer $n \ge \mu / D$, take $n$ copies of a graph having a fraction $a = \mu / (n D)$ of its vertices in disjoint cliques of order $D + 1$ and the remaining vertices isolated (order equal to $D + 1$ times a denominator of $a$ suffices). The average degree is $\mu$, and the fraction of isolated words is $z_n = (1 - a)^n$.

Since vertex degrees are constant along every edge of the product, the weights $w(\mathbf{x}) = 1 / (1 + d_H(\mathbf{x}))$ satisfy the hypothesis of part 1 of [weight](../1_base/1_products.md#1_base/1_products::lem::weight). Isolated words contribute $z_n$ to $\mathbb{E}[w]$, while on non-isolated words Cauchy–Schwarz yields a further contribution of at least $(1 - z_n)^2 / (1 + \mu)$ because the sum of $1 + d_H(\mathbf{x})$ over non-isolated words is at most $(1 + \mu) |V(H)|$. Multiplying by $1 + \mu$ gives $\mathcal{D}(H) \ge (1 + \mu) z_n + (1 - z_n)^2$, and letting $n \to \infty$ at fixed $\mu, D$ proves the lemma. $\blacksquare$

---

<a id="4_bounds/4_extrema::lem::stars"></a>`lem::stars` << [1_base/1_products::def::system](../1_base/1_products.md#1_base/1_products::def::system), [3_products/2_repair::def::moments](../3_products/2_repair.md#3_products/2_repair::def::moments), [def::families](#4_bounds/4_extrema::def::families), [4_bounds/3_lower::def::curve](3_lower.md#4_bounds/3_lower::def::curve)

**Lemma (Star construction).**
Uniformly over all reals $R \ge 1$ as $\mu \to \infty$ through positive rationals,

$$
\inf_{H \in \mathcal{M}(\mu, R)} \mathcal{D}(H) \le (1 + o(1)) f(R - 1).
$$

**Proof.**
Write $s = R - 1 \ge 0$ and assume $\mu > 2$. A star with $d$ leaves has average degree $2 d / (d + 1)$ and mean of $d_i (d_i - 1)$ equal to $d (d - 1) / (d + 1)$. Take one factor composed of disjoint $d$-leaf stars and isolated vertices, and supplement it with factors of maximum degree at most $1$ from [fill](#4_bounds/4_extrema::lem::fill) so that the average degree equals $\mu$ exactly. Since the auxiliary factors contribute $0$ to $E_2(H) - \mu$, it suffices to keep the star factor's contribution at most $s \mu$.

1. **Large excess ratio $s \ge 2$.**
   Take a single star with $d = \lfloor s \mu \rfloor$ leaves. Its contribution to $E_2(H) - \mu$ is at most $d \le s \mu$, and choosing all words with the star center in this coordinate gives

   $$
   \mathcal{D}(H) \le \frac{1 + \mu}{d + 1} \le \frac{1 + 1 / \mu}{s}.
   $$

2. **Small excess ratio $0 \le s \le 2$.**
   Set $d = \lfloor 2 \mu \rfloor$ and pick a rational $a \in [0, s / 2]$ with $s / 2 - a \le 1 / \mu$. Place a fraction $a$ of the vertices of the star factor in disjoint $d$-leaf stars and leave the rest isolated, using order $d + 1$ times a denominator of $a$. Its contribution to $E_2(H) - \mu$ is at most $a d \le s \mu$.

   Select all words with a star center in this coordinate, and at each isolated letter place a minimum dominating set of the remaining product (whose average degree differs from $\mu$ by at most $2$). By [mixed](../3_products/3_limits.md#3_products/3_limits::thm::mixed) with $\Delta = 1$, uniformly over $0 \le s \le 2$,

   $$
   \mathcal{D}(H) \le a \frac{1 + \mu}{d + 1} + (1 - a)(1 + o(1)) = 1 - \frac{s}{4} + o(1),
   $$

   and since $f(s) \ge 1 / 2$ on $[0, 2]$, the relative error tends to $0$. $\blacksquare$

---

<a id="4_bounds/4_extrema::thm::envelopes"></a>`thm::envelopes` << [1_base/1_products::def::system](../1_base/1_products.md#1_base/1_products::def::system), [3_products/2_repair::def::moments](../3_products/2_repair.md#3_products/2_repair::def::moments), [def::families](#4_bounds/4_extrema::def::families), [4_bounds/2_upper::def::budget](2_upper.md#4_bounds/2_upper::def::budget), [4_bounds/3_lower::def::curve](3_lower.md#4_bounds/3_lower::def::curve)

**Theorem (Extremal envelopes under degree caps and moment budgets).**
As $\mu \to \infty$ through positive rationals, the first estimate is uniform over all integers $D \ge 1$, and the other two are uniform over all reals $R \ge 1$:

1. $\sup_{H \in \mathcal{C}(\mu, D)} \mathcal{D}(H) \sim \varphi(\mu, D)$.
2. $\sup_{H \in \mathcal{M}(\mu, R)} \mathcal{D}(H) \sim \varphi(\mu, R)$.
3. $\inf_{H \in \mathcal{M}(\mu, R)} \mathcal{D}(H) \sim f(R - 1)$.

**Proof.**

1. **Degree-cap supremum.**
   Since $\mathcal{C}(\mu, D) \subseteq \mathcal{M}(\mu, D)$, [upper](2_upper.md#4_bounds/2_upper::thm::upper) provides the upper bound. Conversely, [cliques](#4_bounds/4_extrema::lem::cliques) gives a lower bound whose relative deficit from $\varphi(\mu, D) = 1 + (1 + \mu) e^{-\mu / D}$ is at most $2 e^{-\mu / D} / (1 + (1 + \mu) e^{-\mu / D}) \le 2 / (1 + \mu) \to 0$.

2. **Moment-budget supremum.**
   Again [upper](2_upper.md#4_bounds/2_upper::thm::upper) provides the upper bound. For the lower bound, set $D = \lfloor R \rfloor \ge R / 2$, so $\mathcal{C}(\mu, D) \subseteq \mathcal{M}(\mu, R)$ and part 1 applies. If $\mu / R \ge 2 \log(1 + \mu)$, then both $\varphi(\mu, D)$ and $\varphi(\mu, R)$ lie in $[1, 1 + 1 / (1 + \mu)]$. Otherwise,

   $$
   0 \le \frac{\mu}{D} - \frac{\mu}{R}
   \le \frac{2 \mu}{R^2} \le \frac{8 (\log(1 + \mu))^2}{\mu} = o(1),
   $$

   so $\varphi(\mu, D) \sim \varphi(\mu, R)$ uniformly in both regimes.

3. **Moment-budget infimum.**
   Combining [lower](3_lower.md#4_bounds/3_lower::thm::lower) and [stars](#4_bounds/4_extrema::lem::stars) proves the uniform equivalence. $\blacksquare$

---

<a id="4_bounds/4_extrema::cor::thresholds"></a>`cor::thresholds` << [1_base/1_products::def::system](../1_base/1_products.md#1_base/1_products::def::system), [3_products/2_repair::def::moments](../3_products/2_repair.md#3_products/2_repair::def::moments), [def::families](#4_bounds/4_extrema::def::families)

**Corollary (Exact uniform-convergence thresholds).**
Let $\mu \to \infty$ through positive rationals, paired with integers $D \ge 1$ in part 1 and reals $R \ge 1$ in part 2.

1. Uniform convergence of $\mathcal{D}(H)$ to $1$ over $\mathcal{C}(\mu, D)$ holds if and only if

   $$
   \frac{\mu}{D} - \log(1 + \mu) \longrightarrow +\infty.
   $$

2. Uniform convergence of $\mathcal{D}(H)$ to $1$ over $\mathcal{M}(\mu, R)$ holds if and only if $R \to 1$.

**Proof.**

1. **Degree-cap threshold.**
   By part 1 of [envelopes](#4_bounds/4_extrema::thm::envelopes), $\sup_{H \in \mathcal{C}(\mu, D)} \mathcal{D}(H) \to 1$ if and only if $(1 + \mu) e^{-\mu / D} \to 0$, which is equivalent to $\mu / D - \log(1 + \mu) \to +\infty$. This condition implies $D / (1 + \mu) \to 0$, so the lower bound $(1 + \mu) / (1 + \mu + D)$ in [finite_cap](../3_products/3_limits.md#3_products/3_limits::prop::finite_cap) also converges to $1$.

2. **Moment-budget threshold.**
   Since $f(s)$ is strictly decreasing from $f(0) = 1$, part 3 of [envelopes](#4_bounds/4_extrema::thm::envelopes) shows that $\inf_{H \in \mathcal{M}(\mu, R)} \mathcal{D}(H) \to 1$ if and only if $R \to 1$. When $R \to 1$, we also have $(1 + \mu) e^{-\mu / R} \to 0$, so part 2 of [envelopes](#4_bounds/4_extrema::thm::envelopes) gives $\sup_{H \in \mathcal{M}(\mu, R)} \mathcal{D}(H) \to 1$ as well. $\blacksquare$
