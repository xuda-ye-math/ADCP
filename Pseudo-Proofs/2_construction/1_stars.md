---
namespace: 2_construction/1_stars
imports: []
---

# Finite-field lines and intersections

We build an affine state space over a characteristic-two extension field $\mathbb{K} / F$ whose directions have distinct slopes and symmetric double-center incidences. This symmetry allows a single random mark to coordinate mutually reversed tests in the two-stage matching.

---

<a id="2_construction/1_stars::lem::fields"></a>`lem::fields`

**Lemma (Nested binary fields).**
For any power $Q = 2^t \ge 2$ of two, there is a finite field $F$ of order $Q$. For every positive integer $\ell_1$, $F$ has an extension field $\mathbb{K}$ of order $M = Q^{\ell_1}$ and degree $[\mathbb{K} : F] = \ell_1$ over $F$.

**Proof.**
Over $\mathbb{F}_2$, split $X^Q - X$ by adjoining roots successively. The derivative of $X^Q - X$ is $-1$, so all $Q$ roots are distinct; they are closed under addition, multiplication, and inversion of nonzero elements by the Frobenius identity, forming a field $F$ of order $Q$.

Applying the same splitting construction over $F$ to $X^{Q^{\ell_1}} - X$ yields a field $\mathbb{K}$ of order $M = Q^{\ell_1}$, which contains $F$ because $x^Q = x$ on $F$ iterates to $x^{Q^{\ell_1}} = x$. Expanding elements in a basis over $F$ shows that $[\mathbb{K} : F] = \ell_1$. $\blacksquare$

---

<a id="2_construction/1_stars::def::model"></a>`def::model`

**Definition (State space, directions, and actions).**
Use the fields $F \subseteq \mathbb{K}$ of [fields](#2_construction/1_stars::lem::fields) with $|F| = Q = 2^t$ and $T = Q - 1$. Fix $m = Q^{\ell_0}$ for a positive integer $\ell_0$, let $\ell_1 > \ell_0$ with $M = Q^{\ell_1}$, and choose an $\ell_0$-dimensional $F$-subspace $K \subseteq \mathbb{K}$ and an element $\zeta \in \mathbb{K} \setminus K$.

We index $m$ rows by $K$. A direction $a = (i, \delta)$ specifies a row $i \in K$ and a nonzero first-label increment $\delta \in F^\times = F \setminus \{0\}$. Set

$$
\mathcal{A} = K \times F^\times, \qquad
r = |\mathcal{A}| = mT, \qquad
J = mM, \qquad
\lambda_a = i + \zeta\delta.
$$

For an arbitrary positive integer $L$, define

$$
U = \mathbb{Z} / L\mathbb{Z}, \qquad
Z = (\mathbb{K}^2)^K, \qquad
\Omega = K \times Z \times U^K.
$$

Write a state as $Y = (h, z, c)$, calling $z$ and $c$ the long and short coordinates, respectively, and set $N = |\Omega|$, $N_0 = |K \times Z|$, and $\Sigma c = \sum_{i \in K} c_i \in U$. For $a = (i, \delta) \in \mathcal{A}$ and $x \in \mathbb{K}$, let $A_a x \in Z$ be the vector supported in row $i$ with entry $(x, \lambda_a x)$ there. Define the translation increment

$$
\Delta_a(x, s) = (i\delta, A_a x, s e_i), \qquad x \in \mathbb{K}, \quad s \in U,
$$

where $s e_i \in U^K$ has entry $s$ in row $i$ and $0$ elsewhere. Call the tuple $(a, x, s)$ an action, distinguishing actions by their indices even when a translation vanishes. Assign the action $(a, x, s)$ with $a = (i, \delta)$ to the input block

$$
\nu(a, x, s) = (i, x / \delta) \in K \times \mathbb{K}.
$$

Thus the $J = mM$ blocks $(i, v) \in K \times \mathbb{K}$ each own precisely the $TL$ actions $((i, \delta), \delta v, s)$ for $\delta \in F^\times$ and $s \in U$, giving $rML = JTL$ actions in total.

---

<a id="2_construction/1_stars::def::centers"></a>`def::centers` << [def::model](#2_construction/1_stars::def::model)

**Definition (Lines, single centers, and double centers).**
For $z = ((u_i, v_i))_{i \in K} \in Z$, define the row-sum functionals $\Sigma_1 z = \sum_{i \in K} u_i$ and $\Sigma_2 z = \sum_{i \in K} v_i$. For each direction $a \in \mathcal{A}$, the line through $z$, its intersection with $\ker \Sigma_1$, and its $\Sigma_2$-value there are

$$
\ell_a(z) = z + A_a \mathbb{K}, \qquad
C_a(z) = z - A_a(\Sigma_1 z), \qquad
f_a(z) = \Sigma_2 z - \lambda_a \Sigma_1 z.
$$

A line in a product space with extra coordinates keeps those extra coordinates fixed, and we always tag it by its direction. For directions $a, b \in \mathcal{A}$ in different rows and $w \in \mathbb{K}$, define

$$
x_b = \frac{w - f_a(z)}{\lambda_b - \lambda_a}, \qquad
C_{ab}(z, w) = C_a(z + A_b x_b).
$$

The $r$ slopes $\lambda_a$ are distinct: equality for $(i, \delta)$ and $(i', \delta')$ with $\delta \ne \delta'$ would place $\zeta = (i' - i) / (\delta - \delta') \in K$, contradicting $\zeta \notin K$, whereas equality with $\delta = \delta'$ forces $i = i'$.

---

<a id="2_construction/1_stars::lem::incidence"></a>`lem::incidence` << [def::model](#2_construction/1_stars::def::model), [def::centers](#2_construction/1_stars::def::centers)

**Lemma (Incidences and injectivity along lines).**

1. Each line has $M$ points, and two lines of distinct directions meet in at most one point. The unique point of $\ell_a(z)$ in $\ker \Sigma_1$ is $C_a(z)$, whose $\Sigma_2$-value is $f_a(z)$. For $g \ne a$, both $C_a(z + A_g x)$ and $f_a(z + A_g x)$ are injective in $x \in \mathbb{K}$.
2. For directions $a, b$ in different rows, $C_{ab}(z, w)$ is the unique element of $z + A_a \mathbb{K} + A_b \mathbb{K}$ with $\Sigma_1$-value $0$ and $\Sigma_2$-value $w$. In particular, $C_{ab}(z, w) = C_{ba}(z, w)$ and $C_{ab}(z, w)$ is unchanged by translating $z$ within $z + A_a \mathbb{K} + A_b \mathbb{K}$.
3. For $g \notin \{a, b\}$, the map $x \mapsto C_{ab}(z + A_g x, w)$ is injective on $\mathbb{K}$.

**Proof.**

1. **Single direction.**
   Since $\Sigma_1(A_a x) = x$ and $\Sigma_2(A_a x) = \lambda_a x$, the map $A_a$ is injective. If $A_a x = A_g y$, applying $\Sigma_1$ yields $x = y$ and applying $\Sigma_2$ yields $x = 0$ whenever $g \ne a$. Subtracting two common points of two lines of distinct directions proves the intersection bound. From [centers](#2_construction/1_stars::def::centers),

   $$
   f_a(z + A_g x) = f_a(z) + (\lambda_g - \lambda_a) x.
   $$

   For $g \ne a$ this is bijective in $x$, so $C_a(z + A_g x)$, whose $\Sigma_2$-value is $f_a(z + A_g x)$, is injective in $x$.

2. **Two directions.**
   For a point $z + A_b x + A_a y$ to satisfy $\Sigma_1 = 0$, we must have $y = -\Sigma_1 z - x$, giving $\Sigma_2$-value $f_a(z) + (\lambda_b - \lambda_a) x$. Setting this equal to $w$ forces $x = x_b$ in [centers](#2_construction/1_stars::def::centers). Because the plane $z + A_a \mathbb{K} + A_b \mathbb{K}$ and the prescribed values of $(\Sigma_1, \Sigma_2)$ are symmetric in $a, b$ and unchanged by moving $z$ within the plane, the invariance claims follow.

3. **Third direction.**
   Equality of $C_{ab}(z + A_g x, w)$ and $C_{ab}(z + A_g x', w)$ places $A_g(x - x')$ in $A_a \mathbb{K} + A_b \mathbb{K}$. Since $a$ and $b$ occupy distinct rows, if $g$ uses neither row then $x = x'$ immediately.

   If $g$ uses the row of $a$ or $b$, then $A_g(x - x')$ lies in that single-row summand. Its intersection with $A_g \mathbb{K}$ is $\{0\}$ by part 1 because $g \notin \{a, b\}$, again giving $x = x'$. $\blacksquare$

---

<a id="2_construction/1_stars::def::regular"></a>`def::regular` << [def::centers](#2_construction/1_stars::def::centers), [def::model](#2_construction/1_stars::def::model)

**Definition (Regular pair).**
A pair $(z, w) \in Z \times \mathbb{K}$ is regular if

$$
\Sigma_1 z \ne 0 \qquad \text{and} \qquad w \ne f_g(z) \text{ for every } g \in \mathcal{A}.
$$

---

<a id="2_construction/1_stars::lem::exceptions"></a>`lem::exceptions` << [def::regular](#2_construction/1_stars::def::regular), [def::centers](#2_construction/1_stars::def::centers), [def::model](#2_construction/1_stars::def::model)

**Lemma (Distinct centers and exceptional positions).**

1. At a regular pair $(z, w)$, the single centers $C_a(z)$ ($a \in \mathcal{A}$) and double centers $C_{ab}(z, w)$ (over unordered pairs $\{a, b\}$ in distinct rows) are pairwise distinct.
2. For uniform $z \in Z$, each of $\Sigma_1 z$ and $f_g(z)$ is uniform in $\mathbb{K}$. If $\Sigma_1 z \ne 0$, at most $r$ targets $w \in \mathbb{K}$ make $(z, w)$ irregular.
3. Along a line of direction $a$ with $w \in \mathbb{K}$ fixed and $w \ne f_a(z)$, at most $r$ points $z'$ make $(z', w)$ irregular. For each direction $a$, the lines $\ell_a(z)$ partition $Z$ into $|Z| / M$ parts, and when targets $w \in \mathbb{K}$ index copies of a line, at most one copy has $w = f_a(z)$.

**Proof.**

1. **Supports of differences.**
   Each difference $C_a(z) - z = -A_a(\Sigma_1 z)$ is nonzero in a single row, and by part 1 of [incidence](#2_construction/1_stars::lem::incidence) the vector in that row uniquely determines $a$. Each difference $C_{ab}(z, w) - z$ is nonzero in both rows of $a$ and $b$, since vanishing in one row would force $C_{ab}(z, w)$ to equal $C_a(z)$ or $C_b(z)$, giving $w = f_a(z)$ or $w = f_b(z)$ and contradicting regularity<sup>[regular](#2_construction/1_stars::def::regular)</sup>. Thus its support recovers both rows and the nonzero vector in each row determines $\{a, b\}$.

2. **Uniformity and irregular targets.**
   Varying a single first coordinate $u_i$ makes $\Sigma_1 z$ uniform in $\mathbb{K}$, and varying a single second coordinate $v_i$ makes $f_g(z)$ uniform in $\mathbb{K}$. For fixed $z$ with $\Sigma_1 z \ne 0$, only the $r$ values $f_g(z)$ can fail regularity.

3. **Irregular points along a line.**
   Along a line of direction $a$, $\Sigma_1$ vanishes once, $f_a$ is constant (hence never equals $w$), and each $f_g$ with $g \ne a$ takes the value $w$ once by part 1 of [incidence](#2_construction/1_stars::lem::incidence), leaving at most $1 + (r - 1) = r$ irregular points. Since each line has $M$ points, the lines partition $Z$ into $|Z| / M$ parts, with at most one target $w = f_a(z)$ per line. $\blacksquare$
