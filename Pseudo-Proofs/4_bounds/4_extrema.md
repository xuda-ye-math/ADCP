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

We determine the exact asymptotic extremal values of $\mathcal{D}(H)$ over products of prescribed total average degree $\Lambda$ under a factor maximum degree cap $D$ or a second-moment budget $R$, and deduce the exact thresholds for uniform convergence to $1$.

---

<a id="4_bounds/4_extrema::def::families"></a>`def::families` << [1_base/1_products::def::system](../1_base/1_products.md#1_base/1_products::def::system), [3_products/2_repair::def::moments](../3_products/2_repair.md#3_products/2_repair::def::moments), [4_bounds/2_upper::def::budget](2_upper.md#4_bounds/2_upper::def::budget)

**Definition (Moment and degree-cap classes).**
For a positive rational $\Lambda$ and a real $R \ge 1$, let $\mathcal{M}(\Lambda, R)$ consist of all finite lists of graphs $H = G_1 \square \cdots \square G_n$ with total average degree $\bar{d}(H) = \Lambda$ satisfying the second-moment budget $E_2(H) \le R \Lambda$. For an integer $D \ge 1$, let $\mathcal{C}(\Lambda, D)$ consist of the lists with total average degree $\Lambda$ in which every factor has maximum degree at most $D$.

Since $d_i^2 \le D d_i$ under the degree cap, we have $\mathcal{C}(\Lambda, D) \subseteq \mathcal{M}(\Lambda, D)$.

---

<a id="4_bounds/4_extrema::lem::fill"></a>`lem::fill` << [1_base/1_products::def::system](../1_base/1_products.md#1_base/1_products::def::system), [3_products/2_repair::def::moments](../3_products/2_repair.md#3_products/2_repair::def::moments), [def::families](#4_bounds/4_extrema::def::families)

**Lemma (Exact mean adjustment).**
Every rational $a \ge 0$ is realized as the total average degree of a list of factors of maximum degree at most $1$ satisfying $E_2(H) = a$. In particular, both $\mathcal{C}(\Lambda, D)$ and $\mathcal{M}(\Lambda, R)$ are nonempty for every positive rational $\Lambda$, integer $D \ge 1$, and real $R \ge 1$.

**Proof.**
Take $\lfloor a \rfloor$ single edges $K_2$ together with one factor in which a fraction $a - \lfloor a \rfloor$ of the vertices are paired in disjoint edges and the rest are isolated, using order twice a denominator of $a - \lfloor a \rfloor$. Since all vertex degrees lie in $\{0, 1\}$, we have $d_i^2 = d_i$ pointwise and thus $E_2(H) = a$. This allows adjusting any total average degree exactly without increasing $E_2(H) - \Lambda$. $\blacksquare$

---

<a id="4_bounds/4_extrema::lem::cliques"></a>`lem::cliques` << [1_base/1_products::def::system](../1_base/1_products.md#1_base/1_products::def::system), [def::families](#4_bounds/4_extrema::def::families)

**Lemma (Clique-and-isolated construction).**
For every positive rational $\Lambda$ and integer $D \ge 1$, setting $t = 1 + \Lambda$,

$$
\sup_{H \in \mathcal{C}(\Lambda, D)} \mathcal{D}(H) \ge t e^{-\Lambda / D} + \bigl(1 - e^{-\Lambda / D}\bigr)^2.
$$

**Proof.**
For each integer $n \ge \Lambda / D$, take $n$ copies of a graph having a fraction $a = \Lambda / (n D)$ of its vertices in disjoint cliques of order $D + 1$ and the remaining vertices isolated (order equal to $D + 1$ times a denominator of $a$ suffices). The total average degree is $\Lambda$, and the fraction of isolated words is $z_n = (1 - a)^n$.

Since vertex degrees are constant along every edge of the product, the weights $w(x) = 1 / (1 + d_H(x))$ satisfy the hypothesis of part 1 of [weight](../1_base/1_products.md#1_base/1_products::lem::weight). Isolated words contribute $z_n$ to $\mathbb{E}[w]$, while on non-isolated words Cauchy–Schwarz yields a further contribution of at least $(1 - z_n)^2 / t$ because the sum of $1 + d_H(x)$ over non-isolated words is at most $t |V(H)|$. Multiplying by $t$ gives $\mathcal{D}(H) \ge t z_n + (1 - z_n)^2$, and letting $n \to \infty$ at fixed $\Lambda, D$ proves the lemma. $\blacksquare$

---

<a id="4_bounds/4_extrema::lem::stars"></a>`lem::stars` << [1_base/1_products::def::system](../1_base/1_products.md#1_base/1_products::def::system), [3_products/2_repair::def::moments](../3_products/2_repair.md#3_products/2_repair::def::moments), [def::families](#4_bounds/4_extrema::def::families), [4_bounds/3_lower::def::curve](3_lower.md#4_bounds/3_lower::def::curve)

**Lemma (Star construction).**
Uniformly over all reals $R \ge 1$ as $\Lambda \to \infty$ through positive rationals,

$$
\inf_{H \in \mathcal{M}(\Lambda, R)} \mathcal{D}(H) \le (1 + o(1)) f(R - 1).
$$

**Proof.**
Write $s = R - 1 \ge 0$ and assume $\Lambda > 2$. A star with $d$ leaves has average degree $2 d / (d + 1)$ and mean of $d_i (d_i - 1)$ equal to $d (d - 1) / (d + 1)$. Take one factor composed of disjoint $d$-leaf stars and isolated vertices, and supplement it with factors of maximum degree at most $1$ from [fill](#4_bounds/4_extrema::lem::fill) so that the total average degree equals $\Lambda$ exactly. Since the auxiliary factors contribute $0$ to $E_2(H) - \Lambda$, it suffices to keep the star factor's contribution at most $s \Lambda$.

1. **Large excess ratio $s \ge 2$.**
   Take a single star with $d = \lfloor s \Lambda \rfloor$ leaves. Its contribution to $E_2(H) - \Lambda$ is at most $d \le s \Lambda$, and choosing all words with the star center in this coordinate gives

   $$
   \mathcal{D}(H) \le \frac{t}{d + 1} \le \frac{1 + 1 / \Lambda}{s}, \qquad t = 1 + \Lambda.
   $$

2. **Small excess ratio $0 \le s \le 2$.**
   Set $d = \lfloor 2 \Lambda \rfloor$ and pick a rational $a \in [0, s / 2]$ with $s / 2 - a \le 1 / \Lambda$. Place a fraction $a$ of the vertices of the star factor in disjoint $d$-leaf stars and leave the rest isolated, using order $d + 1$ times a denominator of $a$. Its contribution to $E_2(H) - \Lambda$ is at most $a d \le s \Lambda$.

   Select all words with a star center in this coordinate, and at each isolated letter place a minimum dominating set of the remaining product (whose average degree differs from $\Lambda$ by at most $2$). By [mixed](../3_products/3_limits.md#3_products/3_limits::thm::mixed) with $\Delta = 1$, uniformly over $0 \le s \le 2$,

   $$
   \mathcal{D}(H) \le a \frac{t}{d + 1} + (1 - a)(1 + o(1)) = 1 - \frac{s}{4} + o(1),
   $$

   and since $f(s) \ge 1 / 2$ on $[0, 2]$, the relative error tends to $0$. $\blacksquare$

---

<a id="4_bounds/4_extrema::thm::envelopes"></a>`thm::envelopes` << [1_base/1_products::def::system](../1_base/1_products.md#1_base/1_products::def::system), [3_products/2_repair::def::moments](../3_products/2_repair.md#3_products/2_repair::def::moments), [def::families](#4_bounds/4_extrema::def::families), [4_bounds/2_upper::def::budget](2_upper.md#4_bounds/2_upper::def::budget), [4_bounds/3_lower::def::curve](3_lower.md#4_bounds/3_lower::def::curve)

**Theorem (Extremal envelopes under degree caps and moment budgets).**
As $\Lambda \to \infty$ through positive rationals, the first estimate is uniform over all integers $D \ge 1$, and the other two are uniform over all reals $R \ge 1$:

1. $\sup_{H \in \mathcal{C}(\Lambda, D)} \mathcal{D}(H) \sim u(\Lambda, D)$.
2. $\sup_{H \in \mathcal{M}(\Lambda, R)} \mathcal{D}(H) \sim u(\Lambda, R)$.
3. $\inf_{H \in \mathcal{M}(\Lambda, R)} \mathcal{D}(H) \sim f(R - 1)$.

**Proof.**

1. **Degree-cap supremum.**
   Since $\mathcal{C}(\Lambda, D) \subseteq \mathcal{M}(\Lambda, D)$, [upper](2_upper.md#4_bounds/2_upper::thm::upper) provides the upper bound. Conversely, [cliques](#4_bounds/4_extrema::lem::cliques) gives a lower bound whose relative deficit from $u(\Lambda, D) = 1 + t e^{-\Lambda / D}$ is at most $2 e^{-\Lambda / D} / (1 + t e^{-\Lambda / D}) \le 2 / t \to 0$.

2. **Moment-budget supremum.**
   Again [upper](2_upper.md#4_bounds/2_upper::thm::upper) provides the upper bound. For the lower bound, set $D = \lfloor R \rfloor \ge R / 2$, so $\mathcal{C}(\Lambda, D) \subseteq \mathcal{M}(\Lambda, R)$ and part 1 applies. If $\Lambda / R \ge 2 \log t$, then both $u(\Lambda, D)$ and $u(\Lambda, R)$ lie in $[1, 1 + 1 / t]$. Otherwise,

   $$
   0 \le \frac{\Lambda}{D} - \frac{\Lambda}{R}
   \le \frac{2 \Lambda}{R^2} \le \frac{8 (\log t)^2}{\Lambda} = o(1),
   $$

   so $u(\Lambda, D) \sim u(\Lambda, R)$ uniformly in both regimes.

3. **Moment-budget infimum.**
   Combining [lower](3_lower.md#4_bounds/3_lower::thm::lower) and [stars](#4_bounds/4_extrema::lem::stars) proves the uniform equivalence. $\blacksquare$

---

<a id="4_bounds/4_extrema::cor::thresholds"></a>`cor::thresholds` << [1_base/1_products::def::system](../1_base/1_products.md#1_base/1_products::def::system), [3_products/2_repair::def::moments](../3_products/2_repair.md#3_products/2_repair::def::moments), [def::families](#4_bounds/4_extrema::def::families)

**Corollary (Exact uniform-convergence thresholds).**
Let $\Lambda \to \infty$ through positive rationals, paired with integers $D \ge 1$ in part 1 and reals $R \ge 1$ in part 2.

1. Uniform convergence of $\mathcal{D}(H)$ to $1$ over $\mathcal{C}(\Lambda, D)$ holds if and only if

   $$
   \frac{\Lambda}{D} - \log(1 + \Lambda) \longrightarrow +\infty.
   $$

2. Uniform convergence of $\mathcal{D}(H)$ to $1$ over $\mathcal{M}(\Lambda, R)$ holds if and only if $R \to 1$.

**Proof.**

1. **Degree-cap threshold.**
   By part 1 of [envelopes](#4_bounds/4_extrema::thm::envelopes), $\sup_{H \in \mathcal{C}(\Lambda, D)} \mathcal{D}(H) \to 1$ if and only if $t e^{-\Lambda / D} \to 0$, which is equivalent to $\Lambda / D - \log(1 + \Lambda) \to +\infty$. This condition implies $D / t \to 0$, so the lower bound $t / (t + D)$ in [finite_cap](../3_products/3_limits.md#3_products/3_limits::prop::finite_cap) also converges to $1$.

2. **Moment-budget threshold.**
   Since $f(s)$ is strictly decreasing from $f(0) = 1$, part 3 of [envelopes](#4_bounds/4_extrema::thm::envelopes) shows that $\inf_{H \in \mathcal{M}(\Lambda, R)} \mathcal{D}(H) \to 1$ if and only if $R \to 1$. When $R \to 1$, we also have $t e^{-\Lambda / R} \to 0$, so part 2 of [envelopes](#4_bounds/4_extrema::thm::envelopes) gives $\sup_{H \in \mathcal{M}(\Lambda, R)} \mathcal{D}(H) \to 1$ as well. $\blacksquare$
