# Lean 4 Formalization of ADCP

[English](#english) | [中文](#中文)

---

<a id="english"></a>
## English

This directory is a standalone Lean 4 project (public repository: https://github.com/xuda-ye-math/ADCP) accompanying the paper *Asymptotic Domination in Cartesian Products of Graphs* (11 numbered sections establishing 4 main theorems and 4 corollaries: Theorem 1, Corollaries 2–4, Theorem 5, Corollary 6, Theorem 7, Theorem 8, and Propositions 8–12). To start with the uniform bounded-degree mixed product theorem (Theorem 1), see `ADCP.Mixed.uniform_mixed_density` in [Mixed/Results/Limit.lean](Mixed/Results/Limit.lean); for fixed graph powers (Corollary 2(a)), see `ADCP.adcp_explicit` in [General.lean](General.lean); for radius-one covering codes (Corollary 3(a)), see `ADCP.Codes.radius_one_uniform` and `ADCP.Codes.radius_one_limit` in [Covering/Limit.lean](Covering/Limit.lean).

For a Cartesian product $H = G_1 \square \cdots \square G_n$ of finite nonempty simple graphs, write $\bar{d}(H) = \sum_{i=1}^n \bar{d}(G_i)$ for the average degree, $1 + \bar{d}(H)$ for the mean closed-neighborhood size, and $\mathcal{D}(H) = (1 + \bar{d}(H)) \gamma(H) / |V(H)|$ for the normalized domination density. Whenever all factor maximum degrees are uniformly bounded by $\Delta$ and $\bar{d}(H) \to \infty$, Theorem 1 proves $\mathcal{D}(H) \to 1$ uniformly. For any fixed finite nonempty simple graph $G$, Corollary 2(a) gives

$$
\lim_{n\to\infty}\mathcal{D}(G^{\square n}) = \lim_{n\to\infty}\frac{(1 + 2n|E(G)|/|V(G)|) \gamma(G^{\square n})}{|V(G)|^n} = 1.
$$

Isolated vertices and disconnected graphs are permitted. When $G$ has at least one edge, $\gamma(G^{\square n}) \sim |V(G)|^{n+1}/(2n|E(G)|)$; when $G$ is edgeless, every vertex must be chosen and the normalized density is identically $1$. Throughout, domination refers to closed-neighborhood covering.

### Reproduction

Run the commands below in this directory (containing `lakefile.toml`). Requirements: Elan, Git, and Python 3.10+. Network access is needed only on the first run to fetch the toolchain and dependencies. The project is pinned to [Lean 4.34.1](lean-toolchain) and [Mathlib revision](lake-manifest.json) `d13f23b723b8a846827a245b89c10fc7d3f11612`; keep the manifest to reproduce without updating dependencies.

```sh
lean --version
lake exe cache get
LEAN_NUM_THREADS=4 lake --wfail --no-cache build
```

To check only fixed graph powers (Corollary 2(a)) or covering codes (Corollary 3(a)), run either command group below (library names are case-sensitive):

```sh
lake --wfail --no-cache build General
lake env lean -DwarningAsError=true verification/GeneralAudit.lean
```

```sh
lake --wfail --no-cache build Covering
lake env lean -DwarningAsError=true verification/CoveringAudit.lean
lake env lean -DwarningAsError=true verification/independent/ADCPCodeProbe.lean
```

A full clean verification requires only the downloaded dependencies. It rebuilds all project modules in a temporary build directory (sharing `.lake/packages` without reusing compiled project `.olean` files). Pass a nonexistent directory to `--logs` (or omit `--logs` to print only to stdout):

```sh
python3 -B verification/check.py --clean --logs verification/logs/my-run
```

During routine edits, `python3 -B verification/check.py --quick` uses the current build directory to check compilation, theorem axioms, and independent probes while skipping both kernel replays. To check only internal module dependencies, run `python3 -B verification/modules.py`.

### Where to Read

Six entrypoints can be imported independently. Module counts include each entrypoint and its transitive project imports (excluding Mathlib). Modules may be shared across entrypoints; the project contains 288 distinct library modules in total.

| Entrypoint | Modules | Contents and main declarations |
| --- | ---: | --- |
| [ADCP](ADCP.lean) | 56 | Specialized proof for the 3-vertex path $P_3$. [`adcp_pathGraph_three`](ADCP/GraphTheorem.lean) gives the graph-model limit and [`adcp_p3`](ADCP/Theorem.lean) gives the ternary-word version. |
| [Power](Power.lean) | 58 | Arbitrary [paths](Power/Path.lean), [bipartite graphs](Power/Bipartite/Recursive.lean), and varying-order paths. See `ADCP.Power.adcp_path`, `adcp_all_bipartite`, and `uniform_path_density`. |
| [General](General.lean) | 80 | Direct proof for every fixed graph: `ADCP.adcp`, `ADCP.adcp_explicit`, and `ADCP.dominationNumber_boxPower_asymptotic`. |
| [Mixed](Mixed.lean) | 136 | [Mixed products](Mixed/Results/Limit.lean), [fixed powers](Mixed/Results/Fixed.lean), [grids](Mixed/Examples/Grid.lean), [Hamming graphs](Mixed/Examples/Hamming.lean), [connected domination](Mixed/Connected/Limit.lean), extremal envelopes, and the surplus criterion. |
| [Supplement](Supplement.lean) | 198 | [Finite estimates and criterion from the paper](Supplement/Statements.lean), nonattainment of extrema, tree and paired examples, [arbitrary target sequences](Supplement/Spectrum/Values.lean), and tail conditions. |
| [Covering](Covering.lean) | 96 | Covering codes defined directly via Hamming distance: minimum size, sphere-covering lower bound, fixed- and uniform-alphabet limits, and non-prime-power examples. |

In [ADCP/Foundation/Graph.lean](ADCP/Foundation/Graph.lean), `boxPower` iterates the Cartesian product (`n = 0` gives a single vertex), and `dominationNumber` takes the minimum cardinality of a finite dominating set. The [word model](Power/Foundation/Product.lean) establishes an isomorphism between iterated products and length-$n$ words with single-coordinate adjacency. In [Mixed/Product/Basic.lean](Mixed/Product/Basic.lean), `Factor` packages a factor's vertex type and graph, `chain` takes a list of heterogeneous factors, and `bundle` indexes a finite family.

`General` and `Mixed` share the finite construction; `Mixed` does not depend on `General.Powers`, `ADCP.P3`, or the bipartite-specific proofs. `Covering` imports only what it needs from `Mixed`, without going through `Supplement`. Historical filename mappings are recorded in [migration.tsv](verification/migration.tsv) and [supplement.tsv](verification/supplement.tsv).

#### Correspondence with the 11-Section Paper

Unless prefixed otherwise, the declarations below live under `ADCP.Mixed` (fixed powers and covering codes live under `ADCP` and `ADCP.Codes`):

- **Sections 1–3 (Introduction, related work, and notation):** [`ADCP/Foundation/Graph.lean`](ADCP/Foundation/Graph.lean) defines `boxPower`, `dominationNumber`, `averageDegree`, and `normalizedDominationDensity` ($\mathcal{D}(G^{\square n})$); [`Mixed/Product/Basic.lean`](Mixed/Product/Basic.lean) defines `Factor`, `chain`, `bundle`, and `density` ($\mathcal{D}(H)$). Section 2 surveys prior literature and Section 3 collects standing notation (Table 2), introducing no separate Lean declarations.
- **Section 4 (Random greedy matching in linear hypergraphs):** [`ADCP.Packing.System.small_population`](ADCP/Packing/Bound.lean) formalizes the finite matching estimate used by the construction (fixed-uniformity hypergraph `eligible`, degree cap $B$, initial live-vertex bound $|V_0| \le kN$, padded offer list $\Pi = NB$, rescaled in [`General/Matching/WebPacking.lean`](General/Matching/WebPacking.lean) to match Lemma 1); [`ADCP.Packing.System.expect_card_deps_le`](ADCP/Packing/History.lean) proves the finite dependency-closure bound $(1 + kB/|E|)^j$ (corresponding to Lemma 2, yielding the finite query bound $\exp((r+1)s_1)$ in Section 5.3, which the paper further sharpens to $C_1 = \frac{r}{r+1}(e^{(r+1)s_1} - 1)$).
- **Section 5 (Label compression over finite fields):** `General/` and [`Mixed/Labels/`](Mixed/Labels/Iteration.lean) implement two-stage matching compression over a characteristic-two extension field $\mathbb{K}/F$ (with [`uniform_reduction`](Supplement/Reduction/Uniform.lean) matching the exact quantifier order of Lemma 14 and [`uniform_prefix`](Mixed/Labels/Iteration.lean) corresponding to Proposition 2), with secondary alphabet size $L$.
- **Section 6 (Bounded-degree products and covering codes):** [`demand_bound`](Mixed/Reserve/Bound.lean) and [`prescribed_suffixes`](Supplement/Statements.lean) correspond to Proposition 3, and [`finite_cap`](Supplement/Statements.lean) to Proposition 4; [`uniform_mixed_density`](Mixed/Results/Limit.lean) proves **Theorem 1**; [`adcp_explicit` / `dominationNumber_boxPower_asymptotic`](General.lean) and [`uniform_grid_density`](Mixed/Examples/Grid.lean) prove **Corollary 2**; [`Codes.radius_one_uniform` / `Codes.radius_one_limit`](Covering/Limit.lean), [`Codes.sphere_covering_bound`](Covering/UnitBalls.lean), and [`hamming_small_max`](Supplement/Statements.lean) prove **Corollary 3**; [`uniform_connected_mixed_density`](Mixed/Connected/Limit.lean) and [`connected_equivalent_domination`](Mixed/Connected/Power.lean) prove **Corollary 4**.
- **Section 7 (Extremal densities under moment budgets):** [`moment_supremum` and `cap_supremum`](Mixed/Extremal/Upper.lean) together with [`moment_infimum`](Mixed/Extremal/Infimum.lean) prove **Theorem 5**; [`cap_threshold`](Mixed/Extremal/Threshold.lean) and [`moment_threshold`](Mixed/Extremal/Infimum.lean) prove **Corollary 6**.
- **Section 8 (Factor-level criterion for asymptotic optimality):** [`gap_criterion`](Supplement/Statements.lean) proves **Theorem 7**, formalizing $\mathcal{S}_\delta(H)$ as `surplusAt` (with compatibility alias `excessAt`); [`surplus_criterion_energy`](Mixed/Surplus/Criterion.lean) explicitly lists the divergence of $\bar{d}(H)$, which follows from the gap hypothesis in `gap_criterion`.
- **Section 9 (Nonattainment and varying base graphs):** [`sSup_capRange_notMem` / `sSup_momentRange_notMem`](Supplement/Supremum/Nonattainment.lean) (Proposition 8), [`moment_minimizer_saturates` / `moment_inf_not_mem_irrational`](Supplement/Infimum/Nonattainment.lean) (Proposition 9), [`varying_trees`](Supplement/Trees/Limit.lean) (Proposition 10), [`equal_degree_data`](Supplement/Paired/Result.lean) (Proposition 11), [`Bridge.bridge_density`](Supplement/Bridge/Limit.lean) (Proposition 12), and [`uniform_connected_values` / `prescribed_connected_values`](Supplement/Spectrum/Values.lean) (**Theorem 8**, approximating any sequence $r_n \ge 0$ via varying connected graphs $G_n$, using trees whenever $r_n \le 1$).
- **Sections 10–11 (Formal verification in Lean 4 and Conclusion):** Section 10 documents the verification pipeline below ([`verification/check.py`](verification/check.py), [`verification/Replay.lean`](verification/Replay.lean), 10 `*Audit.lean` files, 9 independent probes, and full `leanchecker -v` checking); Section 11 summarizes the results, proof method, and open problems.

#### Covering Codes

[`ADCP.Codes.K q n R`](Covering/Basic.lean) takes the minimum cardinality over all radius-$R$ covering codes, using Mathlib's `hammingDist`. `minimum_eq_K` confirms invariance under alphabet renaming. [`K_one_eq_dominationNumber`](Covering/UnitBalls.lean) proves $K_q(n, 1) = \gamma(K_q^{\square n})$, alongside the Hamming-ball volume formula and sphere-covering lower bound.

[`radius_one_uniform`](Covering/Limit.lean) selects the length threshold before quantifying over all $q \ge 2$, implying both fixed-alphabet and varying-alphabet limits. `radius_one_codes` witnesses the existence of the covering codes, and [`non_prime_power_examples`](Covering/Examples.lean) checks both the non-prime-power arithmetic conditions and density limits for $q = 6, 10, 12$. These statements concern covering only and do not require disjoint radius-one balls.

### How to Verify the Results

The [verification script](verification/check.py) checks the import closure and treats all warnings as errors, then runs ten `*Audit.lean` files (such as [MixedAudit.lean](verification/MixedAudit.lean)) and [nine independent probes](verification/independent/). For example, [ADCPMixedProbe.lean](verification/independent/ADCPMixedProbe.lean) reformulates domination via single-coordinate adjacency on tuples, and [ADCPCodeProbe.lean](verification/independent/ADCPCodeProbe.lean) defines minimum code size via `Nat.find` with adjacency written as "if $x_i \ne y_i$ and $x_j \ne y_j$, then $i = j$", checking exact values at lengths $0$, $1$, and $2$.

[Replay.lean](verification/Replay.lean) collects the full transitive dependencies of 151 selected public theorems (60,827 declarations) and replays them in an empty Lean kernel environment at trust level zero, permitting only `propext`, `Classical.choice`, and `Quot.sound`. A second kernel check invokes `leanchecker -v` across all 288 library modules. The two checks are complementary: Lean certifies the formal statements and proofs, while correspondence between formal definitions, informal prose, and literature attributions still requires human inspection.

The [final log directory](verification/logs/final/) records the complete verification outputs, including [modules.log](verification/logs/final/modules.log), [Replay.log](verification/logs/final/Replay.log), [leanchecker.log](verification/logs/final/leanchecker.log), and [dependencies.log](verification/logs/final/dependencies.log). On systems with GNU Coreutils, verify all 314 recorded formalization input hashes via:

```sh
sha256sum --quiet -c verification/logs/final/inputs.sha256
```

---

<a id="中文"></a>
## 中文

本目录是独立的 Lean 4 项目（公开仓库：https://github.com/xuda-ye-math/ADCP），对应论文《Asymptotic Domination in Cartesian Products of Graphs》（共 11 节正文，包含 4 条主定理与 4 条推论：Theorem 1、Corollaries 2–4、Theorem 5、Corollary 6、Theorem 7、Theorem 8 及 Propositions 8–12）。若先查看有界最大度混合乘积主定理（Theorem 1），可从 [Mixed/Results/Limit.lean](Mixed/Results/Limit.lean) 中的 `ADCP.Mixed.uniform_mixed_density` 开始；若查看固定图幂定理（Corollary 2(a)），可先看 [General.lean](General.lean) 中的 `ADCP.adcp_explicit`；若关心半径一覆盖码（Corollary 3(a)），可从 [Covering/Limit.lean](Covering/Limit.lean) 的 `ADCP.Codes.radius_one_uniform` 与 `ADCP.Codes.radius_one_limit` 开始。

对有限非空简单图的笛卡尔积 $H = G_1 \square \cdots \square G_n$，记平均度 $\bar{d}(H) = \sum_{i=1}^n \bar{d}(G_i)$、平均闭邻域大小 $1 + \bar{d}(H)$ 与归一化支配密度 $\mathcal{D}(H) = (1 + \bar{d}(H)) \gamma(H) / |V(H)|$。当因子最大度一致有界（$\le \Delta$）且 $\bar{d}(H) \to \infty$ 时，Theorem 1 证明 $\mathcal{D}(H) \to 1$ 一致成立。对固定有限非空简单图 $G$，Corollary 2(a) 给出

$$
\lim_{n\to\infty}\mathcal{D}(G^{\square n}) = \lim_{n\to\infty}\frac{(1+2n|E(G)|/|V(G)|) \gamma(G^{\square n})}{|V(G)|^n}=1.
$$

允许孤立点和不连通图。若有边，则 $\gamma(G^{\square n})\sim |V(G)|^{n+1}/(2n|E(G)|)$。若无边，每个顶点都必须选入，归一化密度恒为一。这里的支配指闭邻域覆盖。

### 复现

在含 `lakefile.toml` 的本目录中执行命令。需要 Elan、Git 和 Python 3.10 或更高版本。首轮取得工具链和依赖需要网络。项目固定使用 [Lean 4.34.1](lean-toolchain) 和 [Mathlib 的锁定版本](lake-manifest.json) `d13f23b723b8a846827a245b89c10fc7d3f11612`。保留清单即可复现，无需更新依赖。

```sh
lean --version
lake exe cache get
LEAN_NUM_THREADS=4 lake --wfail --no-cache build
```

只核对固定图幂结果（Corollary 2(a)）或覆盖码结果（Corollary 3(a)）时，可按需选择以下两组命令中的一组。库名区分大小写。

```sh
lake --wfail --no-cache build General
lake env lean -DwarningAsError=true verification/GeneralAudit.lean
```

```sh
lake --wfail --no-cache build Covering
lake env lean -DwarningAsError=true verification/CoveringAudit.lean
lake env lean -DwarningAsError=true verification/independent/ADCPCodeProbe.lean
```

完整复核只需要已经取得依赖。命令在临时目录中重建全部项目模块，只共享 `.lake/packages`，不复用本项目已编译的对象。`--logs` 后给一个尚不存在的目录。省略该选项时只向终端输出。

```sh
python3 -B verification/check.py --clean --logs verification/logs/my-run
```

在日常修改中，`python3 -B verification/check.py --quick` 使用当前构建目录，检查构建、定理公理和独立测试，跳过两次内核重放。只检查项目内部依赖可运行 `python3 -B verification/modules.py`。

### 从哪里读

六个入口可以分别导入。表中数量含入口本身以及传递依赖的项目模块，不含 Mathlib。同一模块可由多个入口使用，总计 288 个不同模块。

| 入口 | 模块数 | 内容及主要声明 |
| --- | ---: | --- |
| [ADCP](ADCP.lean) | 56 | 三点路径的专门证明。[`adcp_pathGraph_three`](ADCP/GraphTheorem.lean) 给出图上的极限，[`adcp_p3`](ADCP/Theorem.lean) 给出三元词版本。 |
| [Power](Power.lean) | 58 | 任意[路径](Power/Path.lean)、[二分图](Power/Bipartite/Recursive.lean)以及可变阶路径。见 `ADCP.Power.adcp_path`、`adcp_all_bipartite` 和 `uniform_path_density`。 |
| [General](General.lean) | 80 | 任意固定图的直接证明。`ADCP.adcp`、`ADCP.adcp_explicit` 和 `ADCP.dominationNumber_boxPower_asymptotic`。 |
| [Mixed](Mixed.lean) | 136 | [混合乘积](Mixed/Results/Limit.lean)、[固定幂](Mixed/Results/Fixed.lean)、[网格](Mixed/Examples/Grid.lean)、[汉明图](Mixed/Examples/Hamming.lean)、[连通支配](Mixed/Connected/Limit.lean)、极值和判据。 |
| [Supplement](Supplement.lean) | 198 | [论文中的有限估计与判据](Supplement/Statements.lean)、极值能否取到、树及成对例子、[任意目标序列](Supplement/Spectrum/Values.lean)和尾部条件。 |
| [Covering](Covering.lean) | 96 | 直接用汉明距离定义的覆盖码，最小大小、计数下界、固定和可变字母表极限、非素数幂实例。 |

[图的定义](ADCP/Foundation/Graph.lean)中，`boxPower` 递归使用笛卡尔积，`dominationNumber` 取有限支配集基数的最小值。`n=0` 对应单顶点。[词模型](Power/Foundation/Product.lean)将递归积同构到长度为 $n$ 的词空间。[混合乘积](Mixed/Product/Basic.lean)用 `Factor` 封装各自的顶点类型，`chain` 接受不同因子组成的列表，`bundle` 使用有限指标族。

`General` 和 `Mixed` 共享有限构造。`Mixed` 不依赖 `General.Powers`、`ADCP.P3` 或二分图专用的证明。`Covering` 只导入混合乘积证明中需要的部分，不经由 `Supplement`。旧文件名和新模块的对应关系见 [migration.tsv](verification/migration.tsv) 与 [supplement.tsv](verification/supplement.tsv)。

#### 论文 11 节结构对应

下列声明默认位于 `ADCP.Mixed` 中（固定图幂与覆盖码位于 `ADCP` 与 `ADCP.Codes`）：

- **第 1–3 节（引言、相关工作与记号）**：[`ADCP/Foundation/Graph.lean`](ADCP/Foundation/Graph.lean) 定义笛卡尔幂 `boxPower`、支配数 `dominationNumber`、平均度 `averageDegree` 与归一化支配密度 `normalizedDominationDensity`（$\mathcal{D}(G^{\square n})$）；[`Mixed/Product/Basic.lean`](Mixed/Product/Basic.lean) 定义一般有限乘积 `Factor`、`chain`、`bundle` 与 `density`（$\mathcal{D}(H)$）；第 2 节为覆盖码与图积支配的文献综述，第 3 节汇总全文记号（Table 2），均不引入独立形式化声明。
- **第 4 节（线性超图随机贪心匹配）**：[`ADCP.Packing.System.small_population`](ADCP/Packing/Bound.lean) 形式化了供构造使用的有限匹配估计（固定势超图 `eligible`、度上限 $B$、初始活点上限 $|V_0| \le kN$、填充长度 $\Pi = NB$，并由 [`General/Matching/WebPacking.lean`](General/Matching/WebPacking.lean) 做参数重标度以对应 Lemma 1）；[`ADCP.Packing.System.expect_card_deps_le`](ADCP/Packing/History.lean) 给出有限顶点依赖闭包界 $(1 + kB/|E|)^j$（对应 Lemma 2，在 5.3 节给出有限查询界 $\exp((r+1)s_1)$，而论文将其进一步收紧为 $C_1 = \frac{r}{r+1}(e^{(r+1)s_1} - 1)$）。
- **第 5 节（有限域标签压缩）**：`General/` 与 [`Mixed/Labels/`](Mixed/Labels/Iteration.lean) 在特征 2 有限域扩域 $\mathbb{K}/F$ 上实现两阶段匹配压缩（其中 [`uniform_reduction`](Supplement/Reduction/Uniform.lean) 精确匹配 Lemma 14 的量词顺序，[`uniform_prefix`](Mixed/Labels/Iteration.lean) 对应 Proposition 2），第二标签字母表大小记为 $L$。
- **第 6 节（有界度乘积、覆盖码与连通支配）**：[`demand_bound`](Mixed/Reserve/Bound.lean) 与 [`prescribed_suffixes`](Supplement/Statements.lean) 对应 Proposition 3，[`finite_cap`](Supplement/Statements.lean) 对应 Proposition 4；[`uniform_mixed_density`](Mixed/Results/Limit.lean) 对应 **Theorem 1**；[`adcp_explicit` / `dominationNumber_boxPower_asymptotic`](General.lean) 与 [`uniform_grid_density`](Mixed/Examples/Grid.lean) 对应 **Corollary 2**；[`Codes.radius_one_uniform` / `Codes.radius_one_limit`](Covering/Limit.lean)、[`Codes.sphere_covering_bound`](Covering/UnitBalls.lean) 与 [`hamming_small_max`](Supplement/Statements.lean) 对应 **Corollary 3**；[`uniform_connected_mixed_density`](Mixed/Connected/Limit.lean) 与 [`connected_equivalent_domination`](Mixed/Connected/Power.lean) 对应 **Corollary 4**。
- **第 7 节（二阶矩预算下的极值密度）**：[`moment_supremum`、`cap_supremum`](Mixed/Extremal/Upper.lean) 与 [`moment_infimum`](Mixed/Extremal/Infimum.lean) 对应 **Theorem 5**；[`cap_threshold`](Mixed/Extremal/Threshold.lean) 与 [`moment_threshold`](Mixed/Extremal/Infimum.lean) 对应 **Corollary 6**。
- **第 8 节（因子层面的渐近最优充要判据）**：[`gap_criterion`](Supplement/Statements.lean) 对应 **Theorem 7**，以 `surplusAt`（与兼容别名 `excessAt`）形式化 $\mathcal{S}_\delta(H)$；[`surplus_criterion_energy`](Mixed/Surplus/Criterion.lean) 显式列出平均度 $\bar{d}(H)$ 发散条件，前者由间隙条件推出这一点。
- **第 9 节（极值不可达性与可变基图）**：[`sSup_capRange_notMem` / `sSup_momentRange_notMem`](Supplement/Supremum/Nonattainment.lean)（Proposition 8）、[`moment_minimizer_saturates` / `moment_inf_not_mem_irrational`](Supplement/Infimum/Nonattainment.lean)（Proposition 9）、[`varying_trees`](Supplement/Trees/Limit.lean)（Proposition 10）、[`equal_degree_data`](Supplement/Paired/Result.lean)（Proposition 11）、[`Bridge.bridge_density`](Supplement/Bridge/Limit.lean)（Proposition 12），以及 [`uniform_connected_values` / `prescribed_connected_values`](Supplement/Spectrum/Values.lean) 对应 **Theorem 8**（允许第 $n$ 维选取可变连通图 $G_n$ 逼近任意非负目标序列 $r_n$，当 $r_n \le 1$ 时可取树）。
- **第 10–11 节（Lean 4 形式化验证与总结）**：第 10 节对应下文“怎样核对结果”一节的 [`verification/check.py`](verification/check.py)、[`verification/Replay.lean`](verification/Replay.lean)、10 个 `*Audit.lean`、9 个独立探针以及 `leanchecker -v` 全量校验；第 11 节总结全文结果意义、方法创新与公开问题。

#### 覆盖码

[`ADCP.Codes.K q n R`](Covering/Basic.lean) 对所有码取最小基数。距离由 Mathlib 的 `hammingDist` 给出。`minimum_eq_K` 说明重命名字母不改变答案。[`K_one_eq_dominationNumber`](Covering/UnitBalls.lean) 证明 $K_q(n,1)=\gamma(K_q^{\square n})$，同文件还证明了球的大小及球覆盖下界。

[`radius_one_uniform`](Covering/Limit.lean) 先选取长度阈值，再量化所有 $q\ge2$。它蕴含固定字母表和任意变化的字母表版本。`radius_one_codes` 给出实际覆盖码的存在性。[`non_prime_power_examples`](Covering/Examples.lean) 同时验证 $6,10,12$ 的算术性质和密度极限。这些命题只涉及覆盖，未要求半径一球两两不交。

### 怎样核对结果

[完整检查脚本](verification/check.py) 先检查导入闭包，并把警告视为错误。然后逐一处理 [主定理的公理检查](verification/MixedAudit.lean) 等十个 `*Audit.lean` 文件及 [九个独立检验](verification/independent/)。例如，[混合乘积检验](verification/independent/ADCPMixedProbe.lean) 从词上的邻接重新表述支配，[覆盖码检验](verification/independent/ADCPCodeProbe.lean) 用集合基数和 `Nat.find` 定义最小值，将接近条件写成“若 $x_i\ne y_i$ 且 $x_j\ne y_j$，则 $i=j$”，并核对长度零、一和二的精确值。

[Replay.lean](verification/Replay.lean) 收集 151 个选定结果的全部传递依赖，在信任级别为零的新内核环境重放。允许的公理只有 `propext`、`Classical.choice`、`Quot.sound`。第二次检查调用 `leanchecker -v` 并逐项比对所有 288 个库模块。两项检查范围不同。Lean 验证的是形式陈述和证明，原问题与定义的对应、论文叙述和文献归属仍须人工核查。

[终版日志目录](verification/logs/final/) 保存完整核验输出，其中 [模块统计](verification/logs/final/modules.log)、[内核重放](verification/logs/final/Replay.log)、[全模块列表](verification/logs/final/leanchecker.log) 和 [依赖版本](verification/logs/final/dependencies.log) 可单独检查。其他日志目录保留了较早阶段的结果。在安装有 GNU Coreutils 的环境，用下列命令核对终版所有形式化输入的散列值。

```sh
sha256sum --quiet -c verification/logs/final/inputs.sha256
```
