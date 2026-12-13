---
namespace: 3_products/5_codes
imports:
  - ../1_base/1_products.md
  - 3_limits.md
---

# Uniform radius-one covering codes

Kabatiansky and Panchenko<sup>[Kabatiansky_Panchenko_1988](../references.md#references::ref::Kabatiansky_Panchenko_1988)</sup> proved that the normalized radius-one covering density $\mathcal{D}(K_q^{\square n}) = (1 + n(q - 1)) K_q(n, 1) / q^n$ tends to $1$ for every fixed prime-power alphabet size $q$, while prior bounds for general non-prime-power alphabets gave only $\limsup_{n \to \infty} \mathcal{D}(K_q^{\square n}) \le 2$<sup>[Cohen_Honkala_Litsyn_Lobstein_1997](../references.md#references::ref::Cohen_Honkala_Litsyn_Lobstein_1997)</sup> (or $(q - 1) / (p - 1)$ via the largest prime power $p < q$, giving $5 / 4$ at $q = 6$).

Solov'eva<sup>[Soloveva_2009](../references.md#references::ref::Soloveva_2009)</sup> asked for the asymptotic packing and covering densities over non-prime-power alphabets. We settle the covering half uniformly across all integers $q \ge 2$.

---

<a id="3_products/5_codes::def::code"></a>`def::code`

**Definition (Covering codes).**
For an integer $q \ge 2$, write $[q] = \{1, \dots, q\}$ for an unstructured $q$-letter alphabet. On $[q]^n$ (with $n \ge 0$), the Hamming distance $d(\mathbf{x}, \mathbf{y})$ counts the coordinates at which $\mathbf{x}$ and $\mathbf{y}$ differ. For an integer covering radius $r \ge 0$, define

$$
K_q(n, r) = \min\bigl\{|C| : C \subseteq [q]^n, \text{ for every } \mathbf{x} \in [q]^n \text{ there exists } \mathbf{y} \in C \text{ with } d(\mathbf{x}, \mathbf{y}) \le r\bigr\}.
$$

No linearity or algebraic structure is imposed on $C$.

---

<a id="3_products/5_codes::lem::balls"></a>`lem::balls` << [def::code](#3_products/5_codes::def::code), [1_base/1_products::def::system](../1_base/1_products.md#1_base/1_products::def::system)

**Lemma (Equivalence with Hamming graph domination).**
Let $H = K_q^{\square n}$ be the $n$-fold Cartesian power of the complete graph on $[q]$. Then

$$
K_q(n, 1) = \gamma(K_q^{\square n}), \qquad
\mathcal{D}(K_q^{\square n}) = \frac{(1 + n(q - 1)) K_q(n, 1)}{q^n} \ge 1.
$$

**Proof.**
Two distinct words in $[q]^n$ are adjacent in $K_q^{\square n}$ precisely when their Hamming distance equals $1$, so the closed neighborhood of a word is its radius-one Hamming ball. Thus radius-one covering codes in $[q]^n$ coincide with dominating sets in $K_q^{\square n}$, giving $K_q(n, 1) = \gamma(K_q^{\square n})$. Every vertex has degree $n(q - 1)$, so every closed neighborhood has size $1 + n(q - 1)$ and sphere counting gives $q^n \le (1 + n(q - 1)) |C|$ for every covering code $C$, including $n = 0$. $\blacksquare$

---

<a id="3_products/5_codes::cor::covering"></a>`cor::covering` << [def::code](#3_products/5_codes::def::code)

**Corollary (Uniform radius-one covering codes).**
For every $\varepsilon > 0$, there exists $n_0 \ge 1$ such that, for all $n \ge n_0$ and all integers $q \ge 2$,

$$
1 \le \frac{(1 + n(q - 1)) K_q(n, 1)}{q^n} < 1 + \varepsilon.
$$

In particular, $(1 + n(q - 1)) K_q(n, 1) / q^n \to 1$ as $n \to \infty$ for every fixed integer $q \ge 2$, including non-prime powers such as $q = 6, 10, 12$.

**Proof.**
Put $H = K_q^{\square n}$ and $D = q - 1 \ge 1$. For every $n \ge 2$ we have $1 + \bar{d}(H) = 1 + n D > D$ and $1 + \bar{d}(H) - D = 1 + (n - 1) D$, so

$$
\frac{D}{1 + \bar{d}(H) - D} = \frac{D}{1 + (n - 1) D} < \frac{1}{n - 1}, \qquad
\frac{1 + \bar{d}(H)}{1 + \bar{d}(H) - D} = 1 + \frac{D}{1 + \bar{d}(H) - D} < 1 + \frac{1}{n - 1},
$$

independently of $q$. Applying part 1 of [hamming](3_limits.md#3_products/3_limits::cor::hamming) with tolerance $\varepsilon / 2$ and [balls](#3_products/5_codes::lem::balls) yields

$$
1 \le \frac{(1 + n(q - 1)) K_q(n, 1)}{q^n}
\le \left(1 + \frac{1}{n - 1}\right) \left(1 + \frac{\varepsilon}{2} + \frac{C_{\varepsilon / 2, 2}}{n - 1}\right).
$$

The right-hand side does not depend on $q$ and tends to $1 + \varepsilon / 2 < 1 + \varepsilon$ as $n \to \infty$, giving a uniform threshold $n_0 \ge 2$ for all integers $q \ge 2$. $\blacksquare$
