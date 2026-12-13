---
namespace: 4_bounds/3_lower
imports:
  - ../1_base/1_products.md
  - ../3_products/2_repair.md
  - 2_upper.md
---

# Typical words and lower bound on the infimum

Under a second-moment budget, sparse high-degree letters can push $\mathcal{D}(H)$ below $1$. Dual weights supported on typical words and penalized by neighbor excess degrees yield the sharp asymptotic lower envelope $f(R - 1)$.

---

<a id="4_bounds/3_lower::def::typical"></a>`def::typical` << [1_base/1_products::def::system](../1_base/1_products.md#1_base/1_products::def::system), [3_products/2_repair::def::moments](../3_products/2_repair.md#3_products/2_repair::def::moments)

**Definition (Typical words).**
Write $d_i(v)$ for the degree of a vertex $v \in V(G_i)$. For $h > 0$, call a word $\mathbf{x} = (x_1, \dots, x_n) \in V(H)$ typical if

$$
d_H(\mathbf{x}) \le \bar{d}(H) + h \qquad \text{and} \qquad d_i(x_i) \le h \quad \text{for all } 1 \le i \le n.
$$

---

<a id="4_bounds/3_lower::lem::typical_mass"></a>`lem::typical_mass` << [def::typical](#4_bounds/3_lower::def::typical), [1_base/1_products::def::system](../1_base/1_products.md#1_base/1_products::def::system), [3_products/2_repair::def::moments](../3_products/2_repair.md#3_products/2_repair::def::moments)

**Lemma (Mass and coverage of typical words).**

1. The fraction of atypical words in $V(H)$ is at most $2 E_2(H) / h^2$.
2. A center whose letter degrees are all at most $h$ and that covers a typical word has closed neighborhood of size at most $1 + \bar{d}(H) + 2h$. A center possessing a letter of degree greater than $h$ can cover typical words only by changing that unique letter; in particular, a center with two such letters covers no typical word.

**Proof.**

1. **Atypical fraction.**
   By [moments](../3_products/2_repair.md#3_products/2_repair::def::moments), $\operatorname{Var}(d_H) \le E_2(H)$, so Chebyshev's inequality bounds the probability of violating $d_H(\mathbf{x}) \le \bar{d}(H) + h$ by $E_2(H) / h^2$. By Markov's inequality on each $d_i(x_i)^2$ and a union bound, the probability that some $d_i(x_i) > h$ is at most $\sum_{i=1}^n \mathbb{E}[d_i^2] / h^2 = E_2(H) / h^2$. Adding the two bounds gives $2 E_2(H) / h^2$.

2. **Coverage constraints.**
   A center differs from any covered word in at most one coordinate. If all its letter degrees are at most $h$, its total degree exceeds that of the covered typical word by at most $h$, giving closed neighborhood size at most $1 + \bar{d}(H) + 2h$. Any letter of degree exceeding $h$ must be changed to reach a typical word, so a center with two such letters cannot cover any typical word. $\blacksquare$

---

<a id="4_bounds/3_lower::def::excess"></a>`def::excess` << [1_base/1_products::def::system](../1_base/1_products.md#1_base/1_products::def::system), [3_products/2_repair::def::moments](../3_products/2_repair.md#3_products/2_repair::def::moments), [def::typical](#4_bounds/3_lower::def::typical)

**Definition (Neighbor excess degree).**
Define the neighbor excess degree at a word $\mathbf{x} \in V(H)$ by

$$
b_H(\mathbf{x}) = \sum_{i=1}^n \sum_{v \sim_{G_i} x_i} \bigl(d_i(v) - 1\bigr).
$$

Each summand is nonnegative because every neighbor $v$ of $x_i$ has degree at least $1$, and double counting gives

$$
\mathbb{E}[b_H] = \sum_{i=1}^n \mathbb{E}\bigl[d_i (d_i - 1)\bigr] = E_2(H) - \bar{d}(H),
$$

since each $v \in V(G_i)$ appears in the inner sum for exactly $d_i(v)$ choices of $x_i$.

---

<a id="4_bounds/3_lower::lem::coarse"></a>`lem::coarse` << [4_bounds/2_upper::def::budget](2_upper.md#4_bounds/2_upper::def::budget), [1_base/1_products::def::system](../1_base/1_products.md#1_base/1_products::def::system), [3_products/2_repair::def::moments](../3_products/2_repair.md#3_products/2_repair::def::moments)

**Lemma (Coarse budget lower bound).**
Under the budget $E_2(H) \le R \mu$ with $\bar{d}(H) = \mu$ and $R \ge 1$, set $s = R - 1 \ge 0$. Then

$$
\mathcal{D}(H) \ge \frac{1 + \mu}{1 + \mu + s \mu} \ge \frac{1}{1 + s}.
$$

**Proof.**
For any $\mathbf{y} \in N_H[\mathbf{x}]$, changing one coordinate removes a letter of degree at least $1$ and replaces it by a neighbor, so $d_H(\mathbf{y}) \le d_H(\mathbf{x}) + b_H(\mathbf{x})$. Hence the weights $w(\mathbf{x}) = 1 / (1 + d_H(\mathbf{x}) + b_H(\mathbf{x}))$ satisfy $w(\mathbf{x}) \le 1 / (1 + d_H(\mathbf{y}))$ for every $\mathbf{x} \in N_H[\mathbf{y}]$, so part 1 of [weight](../1_base/1_products.md#1_base/1_products::lem::weight) applies. By Jensen's inequality and [excess](#4_bounds/3_lower::def::excess),

$$
\mathcal{D}(H) \ge (1 + \mu) \mathbb{E}[w] \ge \frac{1 + \mu}{1 + \mu + \mathbb{E}[b_H]} \ge \frac{1 + \mu}{1 + \mu + s \mu} \ge \frac{1}{1 + s},
$$

as claimed. $\blacksquare$

---

<a id="4_bounds/3_lower::def::curve"></a>`def::curve`

**Definition (Lower envelope function).**
For real $s \ge 0$, define

$$
f(s) =
\begin{cases}
1 - s / 4, & 0 \le s \le 2, \\
1 / s, & s > 2.
\end{cases}
$$

---

<a id="4_bounds/3_lower::thm::lower"></a>`thm::lower` << [def::curve](#4_bounds/3_lower::def::curve), [4_bounds/2_upper::def::budget](2_upper.md#4_bounds/2_upper::def::budget), [1_base/1_products::def::system](../1_base/1_products.md#1_base/1_products::def::system), [3_products/2_repair::def::moments](../3_products/2_repair.md#3_products/2_repair::def::moments)

**Theorem (Uniform lower bound).**
Uniformly under the budget $E_2(H) \le R \mu$ with $\bar{d}(H) = \mu$ as $\mu \to \infty$,

$$
\mathcal{D}(H) \ge (1 - o(1)) f(R - 1).
$$

**Proof.**
Set $s = R - 1 \ge 0$. Passing to subsequences, it suffices to consider $s \to \infty$ and bounded $s$ separately.

1. **Diverging excess ratio $s \to \infty$.**
   Along any subsequence with $s \to \infty$, [coarse](#4_bounds/3_lower::lem::coarse) proves the bound immediately because $f(s) = 1 / s$ for $s > 2$.

2. **Bounded excess ratio $s = O(1)$.**
   Put $h = (1 + \mu)^{3 / 4}$ and $c = \max(2, s)$. Assign weight $0$ to atypical words, and assign to each typical word<sup>[typical](#4_bounds/3_lower::def::typical)</sup> the weight

   $$
   w(\mathbf{x}) = \frac{1}{1 + \mu + 2h} \max\left(0, \frac{2}{c} - \frac{1 + b_H(\mathbf{x})}{(1 + \mu) c^2}\right).
   $$

   Since $c \ge 2$, we have $w(\mathbf{x}) \le 1 / (1 + \mu + 2h)$. Moreover, expanding $(1 + b_H(\mathbf{x}) - c(1 + \mu))^2 \ge 0$ gives

   $$
   \frac{2}{c} - \frac{1 + b_H(\mathbf{x})}{(1 + \mu) c^2} \le \frac{1 + \mu}{1 + b_H(\mathbf{x})},
   $$

   so $w(\mathbf{x}) \le 1 / (1 + b_H(\mathbf{x}))$ as well. A center with all letter degrees at most $h$ covers weight at most $1$ by part 2 of [typical_mass](#4_bounds/3_lower::lem::typical_mass). A center with a letter of degree $d > h$ that covers a typical word has exactly one such letter and covers at most $d$ typical words, each having $b_H(\mathbf{x}) \ge d - 1$ by [excess](#4_bounds/3_lower::def::excess), so its closed neighborhood again has total weight at most $d / d = 1$.

   Applying part 1 of [weight](../1_base/1_products.md#1_base/1_products::lem::weight), dropping the $\max(0, \cdot)$ on typical words, and extending the subtracted term to all words gives, via part 1 of [typical_mass](#4_bounds/3_lower::lem::typical_mass) and [excess](#4_bounds/3_lower::def::excess),

   $$
   \mathcal{D}(H)
   \ge \frac{1 + \mu}{1 + \mu + 2h} \left(\frac{2}{c} \left(1 - \frac{2 E_2(H)}{h^2}\right) - \frac{1 + s \mu}{(1 + \mu) c^2}\right).
   $$

   For bounded $s$, $E_2(H) = O(1 + \mu)$, so the right-hand side equals $2 / c - s / c^2 + o(1) = f(s) + o(1)$ uniformly on every bounded interval of $s$, where $f(s)$ is bounded away from $0$. $\blacksquare$
