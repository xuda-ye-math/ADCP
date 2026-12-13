---
namespace: 4_bounds/2_upper
imports:
  - ../1_base/1_products.md
  - ../3_products/2_repair.md
  - 1_marks.md
---

# Upper bound under a second-moment budget

Under the second-moment budget $E_2(H) \le R \Lambda$, the normalized density $\mathcal{D}(H)$ is controlled uniformly by the envelope $u(\Lambda, R) = 1 + t_H e^{-\Lambda / R}$, which captures both the sphere-covering cost and the mass of low-degree words.

---

<a id="4_bounds/2_upper::def::budget"></a>`def::budget` << [1_base/1_products::def::system](../1_base/1_products.md#1_base/1_products::def::system), [3_products/2_repair::def::moments](../3_products/2_repair.md#3_products/2_repair::def::moments)

**Definition (Second-moment budget and upper envelope).**
For a product $H$ with total average degree $\Lambda > 0$ and a real parameter $R \ge 1$, the second-moment budget is the condition

$$
E_2(H) \le R \Lambda.
$$

Write $t = t_H = 1 + \Lambda$ and define the upper envelope function

$$
u(\Lambda, R) = 1 + t e^{-\Lambda / R}.
$$

In asymptotic statements, $\Lambda \to \infty$ while $R \ge 1$ may vary freely with $H$.

---

<a id="4_bounds/2_upper::lem::errors"></a>`lem::errors` << [def::budget](#4_bounds/2_upper::def::budget), [4_bounds/1_marks::def::transform](1_marks.md#4_bounds/1_marks::def::transform), [3_products/2_repair::def::moments](../3_products/2_repair.md#3_products/2_repair::def::moments), [1_base/1_products::def::system](../1_base/1_products.md#1_base/1_products::def::system)

**Lemma (Error estimates on a split product).**
Under the budget $E_2(H) \le R \Lambda$, define the auxiliary scales

$$
K = \frac{t}{R}, \qquad
D_* = \sqrt{R t}, \qquad
p = \min\left(1, \frac{K}{R}\right).
$$

For any factor split $H = A \square B$ with $\bar{d}(B) \ge \theta t$, where $0 < \theta < 1$ and $K \ge \theta \log 2$,

$$
\begin{aligned}
t p (D_* / t)^6 &\le K^{-1}, \\
t p W_B(p) &\le K^2 e^{-\theta^2 K / 2}, \\
t W_A(p) W_B(p) &\le t e^{-\Lambda / R} \exp(K e^{-K}).
\end{aligned}
$$

**Proof.**
From the auxiliary scales we have $t p \le K^2$ and $D_* / t = K^{-1 / 2}$, giving the first inequality immediately. If $p = 1$, then $W_A(p) = W_B(p) = 0$ and the second and third inequalities are immediate.

Otherwise $p R = K$. Since $E_2(B) \le E_2(H) \le R t \le (R / \theta) \bar{d}(B)$, applying [laplace](1_marks.md#4_bounds/1_marks::lem::laplace) to $B$ with $R / \theta$ in place of $R$ gives

$$
W_B(p) \le L_B(p) \le \exp\bigl(-\theta^2 K (1 - e^{-K / \theta})\bigr),
$$

and $1 - e^{-K / \theta} \ge 1 / 2$ since $K \ge \theta \log 2$, proving the second inequality. Finally, $W_A(p) W_B(p) \le L_H(p)$ by [transform](1_marks.md#4_bounds/1_marks::def::transform), so applying [laplace](1_marks.md#4_bounds/1_marks::lem::laplace) to $H$ and using $\Lambda / R \le K$ yields the third inequality. $\blacksquare$

---

<a id="4_bounds/2_upper::thm::upper"></a>`thm::upper` << [def::budget](#4_bounds/2_upper::def::budget), [1_base/1_products::def::system](../1_base/1_products.md#1_base/1_products::def::system), [3_products/2_repair::def::moments](../3_products/2_repair.md#3_products/2_repair::def::moments)

**Theorem (Uniform upper bound).**
Uniformly under the budget $E_2(H) \le R \Lambda$ as $\Lambda \to \infty$,

$$
\mathcal{D}(H) \le (1 + o(1)) u(\Lambda, R).
$$

**Proof.**
Passing to subsequences, it suffices to assume either $K = t / R \to \infty$ or $K = O(1)$.

1. **Diverging ratio $K \to \infty$.**
   Fix $0 < \theta < 1 / 8$. Every subproduct $A$ of $H$ satisfies $E_2(A) \le E_2(H) \le R \Lambda \le D_*^2$ and therefore satisfies the grouping hypothesis with parameter $D_* = \sqrt{R t}$ by part 1 of [bounds](../3_products/2_repair.md#3_products/2_repair::lem::bounds). In particular, each factor has average degree at most $D_* = o(t)$. Group successive factors into $A$ until $\bar{d}(A)$ first reaches $(1 - 2\theta) t$, leaving an overshoot of at most $D_*$. For large $t$, the remaining product $B$ has $\bar{d}(B) \ge 2\theta t - 1 - D_* \ge \theta t$.

   Applying [combine](1_marks.md#4_bounds/1_marks::lem::combine) with $D_*$ in place of $D$, $k = 6$, $\varepsilon = \theta$, and $p = \min(1, K / R)$, multiplying by $t$, and invoking [errors](#4_bounds/2_upper::lem::errors) gives

   $$
   \mathcal{D}(H) \le \frac{1 + \theta}{1 - 2\theta} + O_\theta(K^{-1}) + K^2 e^{-\theta^2 K / 2} + t e^{-\Lambda / R} \exp(K e^{-K}).
   $$

   Dividing by $u(\Lambda, R) = 1 + t e^{-\Lambda / R}$ gives an upper limit at most $(1 + \theta) / (1 - 2\theta)$, and letting $\theta \downarrow 0$ yields the bound.

2. **Bounded ratio $K = O(1)$.**
   In this regime $R \to \infty$ and $e^{-\Lambda / R}$ is bounded away from $0$. Applying [mark](1_marks.md#4_bounds/1_marks::lem::mark) directly to $H$ with probability $R^{-1 / 2}$ and invoking [laplace](1_marks.md#4_bounds/1_marks::lem::laplace) gives

   $$
   g(H) \le R^{-1 / 2} + e^{-\Lambda / R} \exp\left(\frac{\Lambda}{R} e^{-\sqrt{R}}\right)
   = (1 + o(1)) e^{-\Lambda / R},
   $$

   which implies $\mathcal{D}(H) \le (1 + o(1)) t e^{-\Lambda / R} \le (1 + o(1)) u(\Lambda, R)$. $\blacksquare$
