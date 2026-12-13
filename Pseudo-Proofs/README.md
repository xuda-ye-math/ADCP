# ADCP — Asymptotic Domination in Cartesian Products of Graphs

Part of the **ADCP** repository (https://github.com/xuda-ye-math/ADCP), this Pseudo Proofs (PP) library mirrors the 11-section paper *Asymptotic Domination in Cartesian Products of Graphs* (Sections 1–3: Introduction, Related work, and Notation; Sections 4–9: main mathematical proofs covered by `1_base/`–`6_examples/`; Section 10: Formal verification in Lean 4; Section 11: Conclusion), together with an alternative fixed-scale bounded-degree branch (`7_bounded/`) and the full 37-entry bibliography ([references.md](references.md)).

For a Cartesian product $H = G_1 \square \cdots \square G_n$ of finite nonempty simple graphs with average degree $\bar{d}(H) = \sum_{i=1}^n \bar{d}(G_i)$, define the normalized domination density

$$
\mathcal{D}(H) = \frac{\bigl(1 + \bar{d}(H)\bigr) \gamma(H)}{|V(H)|} = \frac{\bigl(1 + \bar{d}(H)\bigr) \gamma(H)}{\prod_{i=1}^n |V(G_i)|}.
$$

This Pseudo Proofs (PP) repository presents complete, self-contained modular proofs of the paper's four theorems, four corollaries, and accompanying examples (together with an alternative fixed-scale bounded-degree branch):

- **Theorem 1** (Bounded-degree mixed products<sup>[mixed](3_products/3_limits.md#3_products/3_limits::thm::mixed)</sup>): For each fixed $\Delta \ge 1$, $\mathcal{D}(H) \to 1$ uniformly as $\bar{d}(H) \to \infty$ over all products with factor maximum degrees at most $\Delta$, with no restriction on factor orders, connectivity, or isolated vertices.
- **Corollary 2** (Fixed graph powers and high-dimensional grids<sup>[powers](3_products/3_limits.md#3_products/3_limits::cor::powers)</sup>): Every fixed finite nonempty graph $G$ satisfies $\mathcal{D}(G^{\square n}) \to 1$ (and $\gamma(G^{\square n}) \sim |V(G)|^{n + 1} / (2 n |E(G)|)$ when $|E(G)| > 0$), and arbitrary path products $P_{m_1} \square \cdots \square P_{m_n}$ ($m_i \ge 2$) satisfy $\gamma(P_{m_1} \square \cdots \square P_{m_n}) \sim (\prod_{i=1}^n m_i) / (1 + 2 \sum_{i=1}^n (1 - 1 / m_i))$ uniformly as $n \to \infty$.
- **Corollary 3** (Uniform radius-one covering codes and mixed Hamming graphs<sup>[covering](3_products/5_codes.md#3_products/5_codes::cor::covering), [hamming](3_products/3_limits.md#3_products/3_limits::cor::hamming)</sup>): The radius-one covering density $\mathcal{D}(K_q^{\square n}) = (1 + n(q - 1)) K_q(n, 1) / q^n$ converges to $1$ uniformly over all integers $q \ge 2$ (including non-prime powers $q = 6, 10, 12$), and mixed Hamming graphs $K_{q_1} \square \cdots \square K_{q_n}$ ($q_i \ge 1$) satisfy $\mathcal{D}(H) \to 1$ whenever $D / (1 + \bar{d}(H)) \to 0$ with $D = \max_i (q_i - 1)$ (taken to be $0$ for the empty product).
- **Corollary 4** (Connected domination<sup>[limit](3_products/4_connected.md#3_products/4_connected::cor::limit)</sup>): For connected factors of uniformly bounded maximum degree $\Delta \ge 1$, $(1 + \bar{d}(H)) \gamma_c(H) / |V(H)| \to 1$ uniformly as $\bar{d}(H) \to \infty$; in particular, $\gamma_c(G^{\square n}) \sim \gamma(G^{\square n})$ for every fixed connected graph $G$.
- **Theorem 5** (Extremal envelopes<sup>[envelopes](4_bounds/4_extrema.md#4_bounds/4_extrema::thm::envelopes)</sup>) and **Corollary 6** (Uniform-convergence thresholds<sup>[thresholds](4_bounds/4_extrema.md#4_bounds/4_extrema::cor::thresholds)</sup>): As $\mu \to \infty$ through positive rationals, uniformly over integers $D \ge 1$ and reals $R \ge 1$, exact relative asymptotics for $\sup_{\mathcal{C}(\mu, D)} \mathcal{D}$, $\sup_{\mathcal{M}(\mu, R)} \mathcal{D}$, and $\inf_{\mathcal{M}(\mu, R)} \mathcal{D}$ under a factor degree cap $D$ or second-moment budget $E_2(H) \le R \mu$, yielding the exact thresholds $\mu / D - \log(1 + \mu) \to +\infty$ and $R \to 1$.
- **Theorem 7** (Factor-level surplus criterion<sup>[criterion](5_criterion/3_test.md#5_criterion/3_test::thm::criterion)</sup>): For products with $\bar{d}(H) > 0$, under the second-moment gap $\bar{d}(H)^2 / E_2(H) - \log(1 + \bar{d}(H)) \to +\infty$, one has $\mathcal{D}(H) \to 1$ if and only if the open-neighborhood surplus $\mathcal{S}_\delta(H) \to 0$ for every fixed $\delta > 0$.
- **Theorem 8** (Prescribed density sequences<sup>[values](6_examples/5_values.md#6_examples/5_values::thm::values)</sup>): Varying connected base graphs $G_n$ of order at least $\max(2, n)$ can approximate any nonnegative real sequence $r_n$ with $\mathcal{D}(G_n^{\square n}) - r_n \to 0$, using trees whenever $0 \le r_n \le 1$.

Supporting modules establish nonattainment of both extremal envelopes<sup>[supremum](6_examples/1_attainment.md#6_examples/1_attainment::prop::supremum), [infimum](6_examples/1_attainment.md#6_examples/1_attainment::prop::infimum)</sup>, explicit limiting densities for trees with growing hubs<sup>[trees](6_examples/2_trees.md#6_examples/2_trees::prop::trees)</sup>, necessity of positive slack and connected pairs with identical degree data<sup>[slack](6_examples/3_neighborhoods.md#6_examples/3_neighborhoods::prop::slack), [pairs](6_examples/3_neighborhoods.md#6_examples/3_neighborhoods::prop::pairs)</sup>, and bridge graphs with zero surplus and densities above one<sup>[bridge](6_examples/4_bridge.md#6_examples/4_bridge::prop::bridge)</sup>.

The proof mechanism combines a query-local random greedy matching on auxiliary linear hypergraphs over a characteristic-two extension field $\mathbb{K} / F$, iterative two-part label compression reducing the second-label count $L$ per block at arbitrarily small loss, and recursive suffix repair<sup>[partial](3_products/2_repair.md#3_products/2_repair::thm::partial)</sup>. The supplementary `7_bounded/` branch gives a second proof of the bounded-degree limit via fixed-scale iteration and cube-cover suffix repair, together with degree-tail extensions.

## Dependency Graph

Arrows run from prerequisites to the modules that import them. The graph lists all direct module imports.

```mermaid
flowchart TD
    subgraph baseGroup["Base estimates"]
        A["1_base/1_products.md"]
        B["1_base/2_sampling.md"]
    end
    subgraph constructionGroup["Finite-field compression"]
        C["2_construction/1_stars.md"]
        D["2_construction/2_primary.md"]
        E["2_construction/3_backup.md"]
        F["2_construction/4_accounting.md"]
        G["2_construction/5_compression.md"]
    end
    subgraph productsGroup["Products and codes"]
        H["3_products/1_prefix.md"]
        I["3_products/2_repair.md"]
        J["3_products/3_limits.md"]
        K["3_products/4_connected.md"]
        HC["3_products/5_codes.md"]
    end
    subgraph boundsGroup["Extremal bounds"]
        L["4_bounds/1_marks.md"]
        M["4_bounds/2_upper.md"]
        N["4_bounds/3_lower.md"]
        O["4_bounds/4_extrema.md"]
    end
    subgraph criterionGroup["Surplus criterion"]
        P["5_criterion/1_surplus.md"]
        Q["5_criterion/2_firsthit.md"]
        R["5_criterion/3_test.md"]
    end
    Y["references.md"]
    subgraph examplesGroup["Examples and spectrum"]
        Z["6_examples/1_attainment.md"]
        S["6_examples/2_trees.md"]
        X["6_examples/3_neighborhoods.md"]
        W["6_examples/4_bridge.md"]
        VA["6_examples/5_values.md"]
    end
    subgraph boundedGroup["Alternative bounded-degree branch"]
        T["7_bounded/1_iteration.md"]
        U["7_bounded/2_limit.md"]
        V["7_bounded/3_scope.md"]
    end
    B --> D
    C --> D
    B --> E
    C --> E
    D --> E
    C --> F
    D --> F
    E --> F
    A --> G
    C --> G
    D --> G
    E --> G
    F --> G
    A --> H
    C --> H
    G --> H
    A --> I
    H --> I
    A --> J
    I --> J
    A --> K
    J --> K
    A --> HC
    J --> HC
    A --> L
    I --> L
    A --> M
    I --> M
    L --> M
    A --> N
    I --> N
    M --> N
    A --> O
    I --> O
    M --> O
    N --> O
    J --> O
    A --> P
    I --> P
    N --> P
    A --> Q
    I --> Q
    P --> Q
    A --> R
    I --> R
    P --> R
    Q --> R
    L --> R
    M --> R
    A --> Z
    I --> Z
    O --> Z
    A --> S
    I --> S
    N --> S
    M --> S
    J --> S
    A --> W
    I --> W
    HC --> W
    P --> W
    R --> W
    A --> VA
    S --> VA
    W --> VA
    A --> X
    I --> X
    N --> X
    M --> X
    P --> X
    R --> X
    A --> T
    C --> T
    G --> T
    A --> U
    T --> U
    A --> V
    U --> V
```

## File Overview

| Module | Role | Key tags |
| --- | --- | --- |
| [1_products.md](1_base/1_products.md) | Graph products, open-neighborhood labelings, dual weights, and elementary covers | `def::system`, `def::seen`, `lem::weight` |
| [2_sampling.md](1_base/2_sampling.md) | Query-local random greedy matching on linear hypergraphs | `def::offers`, `thm::packing`, `lem::queries` |
| [1_stars.md](2_construction/1_stars.md) | Extension field $\mathbb{K} / F$, slopes, single and double centers, regular pairs | `lem::fields`, `def::model`, `lem::incidence`, `lem::exceptions` |
| [2_primary.md](2_construction/2_primary.md) | Target sets, marks, reservations, and the first matching on unreserved points | `def::coins`, `def::completion`, `prop::first`, `lem::loss` |
| [3_backup.md](2_construction/3_backup.md) | Exclusion table $\mathcal{B}$, mated directions, second matching, and query bound $C_1$ | `def::probe`, `def::second`, `lem::pair`, `prop::packing` |
| [4_accounting.md](2_construction/4_accounting.md) | Arrival recovery, duplicate excess, and the frozen-table outcome bound | `def::records`, `lem::recover`, `lem::duplicates`, `thm::frozen` |
| [5_compression.md](2_construction/5_compression.md) | Two-part labelings $(P, \chi)$, product lifting, transfer loss, and one compression step | `def::labels`, `def::implementation`, `lem::transfer`, `thm::step` |
| [1_prefix.md](3_products/1_prefix.md) | Initial labeling, block compression at prescribed loss, and iteration to scale $b$ | `def::block`, `lem::initial`, `lem::reduce`, `thm::uniform` |
| [2_repair.md](3_products/2_repair.md) | Factor degree moments $E_2(A)$, grouping hypothesis, and recursive suffix repair | `def::moments`, `def::scale`, `def::target`, `thm::partial` |
| [3_limits.md](3_products/3_limits.md) | Quantitative degree-cap bounds, bounded-degree mixed products, fixed powers, grids, and mixed Hamming graphs | `prop::finite_cap`, `thm::mixed`, `cor::powers`, `cor::hamming` |
| [4_connected.md](3_products/4_connected.md) | Connecting-layer inequality and uniform connected domination limit | `def::connected`, `lem::layer`, `cor::limit` |
| [5_codes.md](3_products/5_codes.md) | Radius-one covering codes $K_q(n, 1)$ and uniform convergence across all alphabets $q \ge 2$ | `def::code`, `lem::balls`, `cor::covering` |
| [1_marks.md](4_bounds/1_marks.md) | Degree Laplace transform $L_B(p)$ and independent vertex marking | `def::transform`, `lem::laplace`, `lem::mark`, `lem::combine` |
| [2_upper.md](4_bounds/2_upper.md) | Second-moment budget $E_2(H) \le R \mu$ and uniform upper envelope $\varphi(\mu, R)$ | `def::budget`, `lem::errors`, `thm::upper` |
| [3_lower.md](4_bounds/3_lower.md) | Typical words, neighbor excess degree $b_H(\mathbf{x})$, and uniform lower envelope $f(R - 1)$ | `def::typical`, `lem::typical_mass`, `def::excess`, `thm::lower` |
| [4_extrema.md](4_bounds/4_extrema.md) | Clique and star constructions, sharp extremal envelopes, and exact uniform-convergence thresholds | `def::families`, `lem::cliques`, `lem::stars`, `thm::envelopes`, `cor::thresholds` |
| [1_surplus.md](5_criterion/1_surplus.md) | Factor-level surplus functional $\mathcal{S}_\delta(H)$, fiber lower bound, and suffix splitting | `def::surplus`, `prop::lower`, `lem::split` |
| [2_firsthit.md](5_criterion/2_firsthit.md) | Vertex deletion residual subgraph and first-hit coordinate peeling | `lem::residual`, `prop::prefix` |
| [3_test.md](5_criterion/3_test.md) | Second-moment gap condition, surplus saving, and factor-level optimality equivalence | `def::gap`, `prop::saving`, `thm::criterion` |
| [references.md](references.md) | Literature attributions matching the paper bibliography | `ref::Alon_Yuster_2005`, `ref::Clark_Suen_2000`, `ref::Griggs_2021`, `ref::Kabatiansky_Panchenko_1988`, `ref::Soloveva_2009` |
| [1_attainment.md](6_examples/1_attainment.md) | Clark–Suen bound, hypercube monotonicity, and nonattainment of extrema | `lem::projection`, `prop::supremum`, `lem::cube`, `prop::infimum` |
| [2_trees.md](6_examples/2_trees.md) | Exact limiting densities in $(0, 1]$ for trees with growing hubs | `prop::trees` |
| [3_neighborhoods.md](6_examples/3_neighborhoods.md) | Necessity of positive slack $\delta > 0$ and connected pairs with identical degree data | `prop::slack`, `prop::pairs` |
| [4_bridge.md](6_examples/4_bridge.md) | Bridge graphs with densities above one and failure of the gap condition | `prop::bridge`, `cor::growth` |
| [5_values.md](6_examples/5_values.md) | Uniform approximation and prescribed density sequences for varying connected graphs | `thm::values` |
| [1_iteration.md](7_bounded/1_iteration.md) | Alternative fixed-scale iteration over powers of $Q$ | `def::unit`, `lem::start`, `thm::prefix` |
| [2_limit.md](7_bounded/2_limit.md) | Alternative bounded-degree limit via coarse cube-cover suffix repair | `thm::products`, `cor::powers`, `cor::paths` |
| [3_scope.md](7_bounded/3_scope.md) | Degree tails, higher-moment sufficiency, and a bounded-second-moment tree example | `def::tails`, `thm::tails`, `cor::moments`, `prop::trees` |

## Reading Order

1. Start with [1_products.md](1_base/1_products.md) and [2_sampling.md](1_base/2_sampling.md) for definitions, dual weights, and the query-local random greedy matching.
2. Read [1_stars.md](2_construction/1_stars.md), [2_primary.md](2_construction/2_primary.md), [3_backup.md](2_construction/3_backup.md), [4_accounting.md](2_construction/4_accounting.md), and [5_compression.md](2_construction/5_compression.md) for the finite-field geometry, two-stage matching, frozen-table count, and single compression step.
3. Follow [1_prefix.md](3_products/1_prefix.md), [2_repair.md](3_products/2_repair.md), and [3_limits.md](3_products/3_limits.md) for iterative compression, suffix repair, the uniform bounded-degree limit<sup>[mixed](3_products/3_limits.md#3_products/3_limits::thm::mixed)</sup>, fixed powers and grids<sup>[powers](3_products/3_limits.md#3_products/3_limits::cor::powers)</sup>, and mixed Hamming graphs<sup>[hamming](3_products/3_limits.md#3_products/3_limits::cor::hamming)</sup>.
4. Read [4_connected.md](3_products/4_connected.md) for connected domination<sup>[limit](3_products/4_connected.md#3_products/4_connected::cor::limit)</sup> and [5_codes.md](3_products/5_codes.md) for uniform radius-one covering codes<sup>[covering](3_products/5_codes.md#3_products/5_codes::cor::covering)</sup>, consulting [references.md](references.md) for literature attributions.
5. Continue through [1_marks.md](4_bounds/1_marks.md), [2_upper.md](4_bounds/2_upper.md), [3_lower.md](4_bounds/3_lower.md), and [4_extrema.md](4_bounds/4_extrema.md) for the sharp extremal envelopes<sup>[envelopes](4_bounds/4_extrema.md#4_bounds/4_extrema::thm::envelopes)</sup> and exact uniform-convergence thresholds<sup>[thresholds](4_bounds/4_extrema.md#4_bounds/4_extrema::cor::thresholds)</sup>.
6. Read [1_surplus.md](5_criterion/1_surplus.md), [2_firsthit.md](5_criterion/2_firsthit.md), and [3_test.md](5_criterion/3_test.md) for the factor-level surplus criterion<sup>[criterion](5_criterion/3_test.md#5_criterion/3_test::thm::criterion)</sup>.
7. Read [1_attainment.md](6_examples/1_attainment.md), [2_trees.md](6_examples/2_trees.md), [3_neighborhoods.md](6_examples/3_neighborhoods.md), [4_bridge.md](6_examples/4_bridge.md), and [5_values.md](6_examples/5_values.md) for nonattainment, sharpness examples, and prescribed density sequences<sup>[values](6_examples/5_values.md#6_examples/5_values::thm::values)</sup>.
8. The supplementary alternative proof branch [1_iteration.md](7_bounded/1_iteration.md), [2_limit.md](7_bounded/2_limit.md), and [3_scope.md](7_bounded/3_scope.md) may be read independently after [5_compression.md](2_construction/5_compression.md).
