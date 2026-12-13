---
namespace: 5_criterion/3_test
imports:
  - ../1_base/1_products.md
  - ../3_products/2_repair.md
  - 1_surplus.md
  - 2_firsthit.md
  - ../4_bounds/1_marks.md
  - ../4_bounds/2_upper.md
---

# Factor-level criterion for asymptotic optimality

Under the second-moment gap condition, we prove that any nonvanishing surplus $\mathcal{S}_\delta(H)$ yields an asymptotic saving in $\mathcal{D}(H)$, establishing the exact equivalence between $\mathcal{D}(H) \to 1$ and $\mathcal{S}_\delta(H) \to 0$ for all $\delta > 0$.

---

<a id="5_criterion/3_test::def::gap"></a>`def::gap` << [1_base/1_products::def::system](../1_base/1_products.md#1_base/1_products::def::system), [3_products/2_repair::def::moments](../3_products/2_repair.md#3_products/2_repair::def::moments), [4_bounds/2_upper::def::budget](../4_bounds/2_upper.md#4_bounds/2_upper::def::budget)

**Definition (Second-moment gap condition).**
A sequence of Cartesian products $H$ with $\Lambda > 0$ satisfies the second-moment gap condition if

$$
\frac{\Lambda^2}{E_2(H)} - \log(1 + \Lambda) \longrightarrow +\infty.
$$

Setting $t = t_H = 1 + \Lambda$, $R = E_2(H) / \Lambda \ge 1$, $K = t / R$, $D_* = \sqrt{R t}$, and $p = \min(1, K / R)$ as in [errors](../4_bounds/2_upper.md#4_bounds/2_upper::lem::errors), the gap condition implies $\Lambda \to \infty$ (since $E_2(H) \ge \Lambda$) together with

$$
K \longrightarrow \infty, \qquad
\frac{D_*}{t} = K^{-1 / 2} \longrightarrow 0, \qquad
\frac{E_2(H)}{t^2} \longrightarrow 0, \qquad
t e^{-\Lambda / R} \longrightarrow 0.
$$

---

<a id="5_criterion/3_test::prop::saving"></a>`prop::saving` << [def::gap](#5_criterion/3_test::def::gap), [1_base/1_products::def::system](../1_base/1_products.md#1_base/1_products::def::system), [5_criterion/1_surplus::def::surplus](1_surplus.md#5_criterion/1_surplus::def::surplus), [3_products/2_repair::def::moments](../3_products/2_repair.md#3_products/2_repair::def::moments)

**Proposition (Covering saving from positive surplus).**
For each fixed $\delta > 0$ along any sequence satisfying the gap condition<sup>[gap](#5_criterion/3_test::def::gap)</sup>,

$$
\mathcal{D}(H) \le 1 - \frac{\delta}{1 + \delta} \bigl(1 - e^{-\mathcal{S}_\delta(H)}\bigr) + o(1).
$$

**Proof.**

1. **Suffix reservation and peeling.**
   Set $r = (1 + \delta) t$, and fix $M > 0$, an integer $s \ge 2$, and $0 < \theta < 1 / 16$ with $4 s \theta \le 1$. Each factor has average degree at most $D_* = \sqrt{R t}$, and $s (\theta t + D_*) \le \Lambda$ eventually by [gap](#5_criterion/3_test::def::gap). Applying [split](1_surplus.md#5_criterion/1_surplus::lem::split) with $b = \theta t$ gives a split $H = A \square B$ satisfying, for all sufficiently large $t$,

   $$
   \theta t \le \bar{d}(B) \le 2\theta t, \qquad
   t_A \ge (1 - 2\theta) t, \qquad
   \mathcal{S}_A(r) \ge \left(1 - \frac{1}{s}\right) \mathcal{S}_\delta(H).
   $$

   Apply [prefix](2_firsthit.md#5_criterion/2_firsthit::prop::prefix) to $A$ with parameters $r, M$ to obtain $\varrho$ and $A'$. Then $E_2(A') \le 2 E_2(A) \le 2 D_*^2$, and $t_{A'} \ge (1 - 3\theta) t$ eventually since $4 \sqrt{M + 1} D_* = o(t)$.

2. **Covering marked suffixes.**
   Mark $B$ independently at probability $p = \min(1, K / R)$ as in [mark](../4_bounds/1_marks.md#4_bounds/1_marks::lem::mark) and let $S \subseteq V(B)$ be the set of suffixes covered by the marks. Applying [prefix](2_firsthit.md#5_criterion/2_firsthit::prop::prefix) to $A$, followed by [partial](../3_products/2_repair.md#3_products/2_repair::thm::partial) to the resulting residual product $A'$ with parameter $2 D_*$ (valid by part 1 of [bounds](../3_products/2_repair.md#3_products/2_repair::lem::bounds) since $E_2(A') \le (2 D_*)^2$), $k = 6$, and $\varepsilon = \theta$, and taking expectations yields

   $$
   t \mathbb{E}[g(A, B; S)]
   \le \frac{1 - \varrho}{1 + \delta}
       + \varrho \frac{1 + \theta}{1 - 3\theta}
       + t C_{\theta, 6} \left(\frac{2 D_*}{(1 - 3\theta) t}\right)^6 p.
   $$

   The last term vanishes by [errors](../4_bounds/2_upper.md#4_bounds/2_upper::lem::errors), while the first two terms sum to at most $1 - \delta (1 - \varrho) / (1 + \delta) + 8\theta$.

3. **Covering missed suffixes.**
   At each suffix missed by the marks, place a minimum dominating set in its copy of the original product $A$. By [mark](../4_bounds/1_marks.md#4_bounds/1_marks::lem::mark), [errors](../4_bounds/2_upper.md#4_bounds/2_upper::lem::errors), and [gap](#5_criterion/3_test::def::gap), the expected normalized cost of these copies is at most

   $$
   t p W_B(p) + t W_A(p) W_B(p) = o(1).
   $$

4. **Passing to the limit.**
   Set $z = \mathcal{S}_\delta(H)$. By [prefix](2_firsthit.md#5_criterion/2_firsthit::prop::prefix) and the choice of $B$, using $\min(M, (1 - 1 / s) z) \ge (1 - 1 / s) \min(M, z)$ and the $1$-Lipschitz property of $x \mapsto e^{-x}$ on $[0, \infty)$,

   $$
   \varrho \le e^{-\min(M, (1 - 1 / s) z)} \le e^{-z} + e^{-M} + \frac{M}{s}.
   $$

   Substituting this bound into the expected total normalized cost yields the desired right-hand side up to an additional error of at most $8\theta + e^{-M} + M / s + o(1)$. Choosing $M$ large, then $s$ large, and then $\theta$ small makes this additional error arbitrarily small. $\blacksquare$

---

<a id="5_criterion/3_test::thm::criterion"></a>`thm::criterion` << [def::gap](#5_criterion/3_test::def::gap), [1_base/1_products::def::system](../1_base/1_products.md#1_base/1_products::def::system), [5_criterion/1_surplus::def::surplus](1_surplus.md#5_criterion/1_surplus::def::surplus)

**Theorem (Factor-level surplus criterion).**
Consider any sequence of Cartesian products satisfying the second-moment gap condition<sup>[gap](#5_criterion/3_test::def::gap)</sup>. Then the following equivalence holds:

$$
\mathcal{D}(H) \longrightarrow 1
\quad \Longleftrightarrow \quad
\mathcal{S}_\delta(H) \longrightarrow 0 \quad \text{for every fixed } \delta > 0.
$$

**Proof.**
If $\mathcal{D}(H) \to 1$, then [saving](#5_criterion/3_test::prop::saving) forces $1 - e^{-\mathcal{S}_\delta(H)} \to 0$, and hence $\mathcal{S}_\delta(H) \to 0$, for every fixed $\delta > 0$. Conversely, if $\mathcal{S}_\delta(H) \to 0$ for every $\delta > 0$, then [lower](1_surplus.md#5_criterion/1_surplus::prop::lower) and [gap](#5_criterion/3_test::def::gap) give $\liminf \mathcal{D}(H) \ge 1 / (1 + \delta)$ while [saving](#5_criterion/3_test::prop::saving) gives $\limsup \mathcal{D}(H) \le 1$. Letting $\delta \downarrow 0$ concludes the proof. $\blacksquare$
