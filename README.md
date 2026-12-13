# ADCP — Asymptotic Domination in Cartesian Products of Graphs

[English](#english) | [中文](#中文)

---

<a id="english"></a>
## English

This repository contains the complete LaTeX sources (including four standalone TikZ figures) for the paper *Asymptotic Domination in Cartesian Products of Graphs*, a modular [Pseudo Proofs](Pseudo-Proofs/README.md) exposition, and an unconditional Lean 4 formalization ([Lean/](Lean/README.md)).

For a Cartesian product $H = G_1 \square \cdots \square G_n$ of finite nonempty simple graphs with average degree $\bar{d}(H) = \sum_{i=1}^n \bar{d}(G_i)$ and domination number $\gamma(H)$, define the normalized domination density

$$
\mathcal{D}(H) = \frac{(1 + \bar{d}(H))\gamma(H)}{|V(H)|}.
$$

> **Main Result (Theorem 1 — Uniform Asymptotic Domination for Bounded-Degree Products).**
> For each fixed $\Delta \ge 1$ and every $\varepsilon > 0$ there exists $d_0 > 0$ such that, for every Cartesian product $H = G_1 \square \cdots \square G_n$ with $\bar{d}(H) \ge d_0$ in which every factor has maximum degree at most $\Delta$ (with no restriction on factor orders, connectivity, regularity, or isolated vertices),
>
> $$
> |\mathcal{D}(H) - 1| < \varepsilon, \qquad \text{i.e.,} \qquad
> \mathcal{D}(H) = \frac{(1 + \bar{d}(H))\gamma(H)}{|V(H)|} \longrightarrow 1 \quad (\bar{d}(H) \to \infty).
> $$

The paper uses continuous numbering across 11 sections (including a dedicated Notation section with Table 2) and establishes four theorems (**Theorems 1, 5, 7, 8**), four corollaries (**Corollaries 2, 3, 4, 6**), and five example propositions (**Propositions 8–12**). All main results are formally verified without `sorry` in Lean 4.34.1 (288 modules across 6 libraries, 151 replayed theorems spanning 60,827 declarations at trust level zero, 288/288 modules checked by `leanchecker`, 10 audit files, and 9 independent probes).

### Repository Guide

| Purpose | Files |
| --- | --- |
| Main paper, introduction, notation, and compiled PDF | [Paper/main.tex](Paper/main.tex) · [Paper/sections/introduction.tex](Paper/sections/introduction.tex) · [Paper/sections/notation.tex](Paper/sections/notation.tex) · [Paper/main.pdf](Paper/main.pdf) |
| Standalone TikZ figures (Figures 1–4) | [Paper/figures/fig1_compression.tex](Paper/figures/fig1_compression.tex) · [fig2_prefix_repair.tex](Paper/figures/fig2_prefix_repair.tex) · [fig3_extrema.tex](Paper/figures/fig3_extrema.tex) · [fig4_constructions.tex](Paper/figures/fig4_constructions.tex) |
| Query-local hypergraph matching and finite-field label compression (Sections 4–5) | [Paper/sections/matching.tex](Paper/sections/matching.tex) · [Paper/sections/compression.tex](Paper/sections/compression.tex) |
| Theorem 1 and Corollaries 2–4 (bounded-degree products, fixed powers, grids, covering codes, connected domination) | [Paper/sections/products.tex](Paper/sections/products.tex) |
| Theorem 5 and Corollary 6 (extremal envelopes under moment budgets and exact thresholds) | [Paper/sections/extrema.tex](Paper/sections/extrema.tex) |
| Theorem 7 (factor-level surplus criterion under a second-moment gap) | [Paper/sections/criterion.tex](Paper/sections/criterion.tex) |
| Propositions 8–12 and Theorem 8 (nonattainment, identical-degree-data pairs, bridge graphs, arbitrary target sequences) | [Paper/sections/examples.tex](Paper/sections/examples.tex) |
| Lean 4 verification summary (Section 10) and Conclusion (Section 11) | [Paper/sections/verification.tex](Paper/sections/verification.tex) · [Paper/sections/conclusion.tex](Paper/sections/conclusion.tex) |
| Modular Pseudo Proofs library and bibliography | [Pseudo-Proofs/README.md](Pseudo-Proofs/README.md) · [Pseudo-Proofs/references.md](Pseudo-Proofs/references.md) |
| Lean 4 formalization and independent verification entrypoint | [Lean/README.md](Lean/README.md) · [Lean/General.lean](Lean/General.lean) · [Lean/verification/check.py](Lean/verification/check.py) |

### Overview of Main Results

1. **Bounded-degree general products (Theorem 1) and corollaries:** Together with the underlying recursive suffix-repair estimate (Proposition 3), Theorem 1 yields:
   - **Fixed graph powers and high-dimensional grids (Corollary 2):** For every fixed finite nonempty graph $G$, $\mathcal{D}(G^{\square n}) \to 1$ as $n \to \infty$, and $\gamma(G^{\square n}) \sim |V(G)|^{n+1} / (2n |E(G)|)$ whenever $|E(G)| > 0$ (in particular, $\gamma(P_3^{\square n}) \sim 3^{n+1} / (4n)$). Arbitrary path products $P_{m_1} \square \cdots \square P_{m_n}$ ($m_i \ge 2$) satisfy the uniform asymptotic formula $\gamma(P_{m_1} \square \cdots \square P_{m_n}) \sim (\prod_{i=1}^n m_i) / (1 + 2\sum_{i=1}^n (1 - 1/m_i))$ as $n \to \infty$.
   - **Uniform radius-one covering codes and mixed Hamming graphs (Corollary 3, removing the fixed degree cap via Proposition 3):** Uniformly over all integers $q \ge 2$ (including non-prime powers such as $q = 6, 10, 12$),

     $$
     \frac{(1 + n(q - 1)) K_q(n, 1)}{q^n} \longrightarrow 1 \qquad (n \to \infty),
     $$

     settling the covering half of [Solov'eva's 2009 open problem (PDF p. 12, Section 1, Problem 1)](https://web.archive.org/web/20250828064553id_/https://people.kth.se/~olohed/Openproblemsalll.pdf#page=12) (the packing half for non-prime powers remains open, and the proof gives no explicit uniform convergence rate). For mixed Hamming graphs $H = K_{q_1} \square \cdots \square K_{q_n}$ ($q_i \ge 1$), $\mathcal{D}(H) \to 1$ along every sequence with $\max_i (q_i - 1) / (1 + \bar{d}(H)) \to 0$ (with the maximum taken to be $0$ for the empty product). See [Pseudo-Proofs/3_products/5_codes.md](Pseudo-Proofs/3_products/5_codes.md#3_products/5_codes::cor::covering), [Lean/Covering/Basic.lean](Lean/Covering/Basic.lean), [Lean/Covering/UnitBalls.lean](Lean/Covering/UnitBalls.lean), and [Lean/Covering/Limit.lean](Lean/Covering/Limit.lean).
   - **Connected domination (Corollary 4):** For connected factors of uniformly bounded maximum degree $\Delta \ge 1$, $(1 + \bar{d}(H))\gamma_c(H) / |V(H)| \to 1$ uniformly as $\bar{d}(H) \to \infty$; in particular, $\gamma_c(G^{\square n}) \sim \gamma(G^{\square n})$ for every fixed connected graph $G$.

2. **Extremal envelopes and exact thresholds under unbounded degrees (Theorem 5, Corollary 6):** As $\mu \to \infty$ through positive rationals, Theorem 5 determines to vanishing relative error the supremum of $\mathcal{D}(H)$ over products of average degree $\mu$ under an integer maximum-degree cap $D \ge 1$ and both the supremum and infimum under a second-moment budget $E_2(H) \le R \mu$ ($R \ge 1$). Corollary 6 identifies the exact uniform-convergence thresholds: $\mu / D - \log(1 + \mu) \to +\infty$ and $R \to 1$, respectively.

3. **Factor-level convergence criterion (Theorem 7):** For sequences with $\bar{d}(H) > 0$ satisfying the second-moment gap $\bar{d}(H)^2 / E_2(H) - \log(1 + \bar{d}(H)) \to +\infty$, one has $\mathcal{D}(H) \to 1$ if and only if the factor-level open-neighborhood surplus $\mathcal{S}_\delta(H) \to 0$ for every fixed $\delta > 0$.

4. **Nonattainment, degree-data counterexamples, and varying base graphs (Propositions 8–12, Theorem 8):** Both extremal envelopes can fail to be attained; pairs of connected graph sequences can share identical degree sequences, endpoint-degree edge counts, and joint distributions of vertex degree and maximum neighbor degree while exhibiting different limiting domination densities; and varying connected base graphs $G_n$ of order at least $\max(2, n)$ can approximate any prescribed sequence $r_n \ge 0$ with $\mathcal{D}(G_n^{\square n}) - r_n \to 0$ (using trees whenever $r_n \le 1$).

### Repository and Declaration of AI Use

- **GitHub repository:** https://github.com/xuda-ye-math/ADCP
- **Declaration of AI use:** The original proof and Lean 4 formalization were obtained with GPT 6.3 Astra, and the manuscript revision and codebase reorganization were completed with Gemini 4 Neon. The author has reviewed all mathematical arguments and verification outputs, and holds full responsibility for this work.

---

<a id="中文"></a>
## 中文

本仓库包含论文 *Asymptotic Domination in Cartesian Products of Graphs* 的完整 LaTeX 源码（含四幅独立 TikZ 插图）、模块化 Pseudo Proofs 证明库以及 Lean 4 形式化验证代码。

设 $H = G_1 \square \cdots \square G_n$ 为有限非空简单图的笛卡尔积，记其平均度为 $\bar{d}(H) = \sum_{i=1}^n \bar{d}(G_i)$，闭邻域支配数为 $\gamma(H)$，归一化支配密度为

$$
\mathcal{D}(H) = \frac{(1 + \bar{d}(H))\gamma(H)}{|V(H)|}.
$$

> **核心结果（定理 1 — 有界最大度一般笛卡尔积的一致渐近支配）**
> 对任意固定的最大度上界 $\Delta \ge 1$ 与任意 $\varepsilon > 0$，存在 $d_0 > 0$，使得对任意满足 $\bar{d}(H) \ge d_0$ 且每个因子最大度均不超过 $\Delta$ 的笛卡尔积 $H = G_1 \square \cdots \square G_n$（对因子阶数、连通性、正则性或孤立点比例不做任何限制），恒有
>
> $$
> |\mathcal{D}(H) - 1| < \varepsilon, \qquad \text{即} \qquad
> \mathcal{D}(H) = \frac{(1 + \bar{d}(H))\gamma(H)}{|V(H)|} \longrightarrow 1 \quad (\bar{d}(H) \to \infty).
> $$

主论文共 11 节并采用全局连续编号（含独立符号表章节 Section 3 与 Table 2），包含四条定理（**定理 1、5、7、8**）、四条推论（**推论 2、3、4、6**）及五条反例与构造命题（**命题 8–12**），全部核心结论均已在 Lean 4.34.1 中完成无 `sorry` 形式化验证（6 个库共 288 个模块、零信任级独立内核重放 151 条公开定理及 60,827 条声明、`leanchecker` 全量通过 288/288 模块、10 个审计文件与 9 个独立探针）。

### 目录与阅读入口

| 目的 | 文件 |
| --- | --- |
| 论文主文件、引言、符号表与编译版 PDF | [Paper/main.tex](Paper/main.tex) · [Paper/sections/introduction.tex](Paper/sections/introduction.tex) · [Paper/sections/notation.tex](Paper/sections/notation.tex) · [Paper/main.pdf](Paper/main.pdf) |
| 独立 TikZ 示意图（图 1–4） | [Paper/figures/fig1_compression.tex](Paper/figures/fig1_compression.tex) · [fig2_prefix_repair.tex](Paper/figures/fig2_prefix_repair.tex) · [fig3_extrema.tex](Paper/figures/fig3_extrema.tex) · [fig4_constructions.tex](Paper/figures/fig4_constructions.tex) |
| 查询局部随机贪心匹配与有限域标签压缩（Sections 4–5） | [Paper/sections/matching.tex](Paper/sections/matching.tex) · [Paper/sections/compression.tex](Paper/sections/compression.tex) |
| 定理 1 与推论 2–4（有界度乘积、固定图幂、网格、覆盖码、连通支配） | [Paper/sections/products.tex](Paper/sections/products.tex) |
| 定理 5 与推论 6（二阶矩约束下的极值密度与一致收敛阈值） | [Paper/sections/extrema.tex](Paper/sections/extrema.tex) |
| 定理 7（二阶矩间隙下的逐因子收敛判据） | [Paper/sections/criterion.tex](Paper/sections/criterion.tex) |
| 命题 8–12 与定理 8（极值不可达性、度统计反例、桥图与任意密度序列逼近） | [Paper/sections/examples.tex](Paper/sections/examples.tex) |
| 论文—Lean 声明对照表（Section 10）与总结（Section 11） | [Paper/sections/verification.tex](Paper/sections/verification.tex) · [Paper/sections/conclusion.tex](Paper/sections/conclusion.tex) |
| 模块化 Pseudo Proofs 证明库与参考文献 | [Pseudo-Proofs/README.md](Pseudo-Proofs/README.md) · [Pseudo-Proofs/references.md](Pseudo-Proofs/references.md) |
| Lean 4 形式化说明与独立校验入口 | [Lean/README.md](Lean/README.md) · [Lean/General.lean](Lean/General.lean) · [Lean/verification/check.py](Lean/verification/check.py) |

### 核心成果概览

1. **有界最大度一般乘积（定理 1）及其推论**：结合底层的后缀修补界（命题 3），定理 1 给出：
   - **固定图幂与高维网格（推论 2）**：对任意固定图 $G$，当 $n \to \infty$ 时有 $\mathcal{D}(G^{\square n}) \to 1$；当 $|E(G)| > 0$ 时 $\gamma(G^{\square n}) \sim |V(G)|^{n+1} / (2n |E(G)|)$（特别地 $\gamma(P_3^{\square n}) \sim 3^{n+1} / (4n)$）。对高维网格 $P_{m_1} \square \cdots \square P_{m_n}$（$m_i \ge 2$）有一致渐近公式。
   - **一致半径一覆盖码与混合汉明图（推论 3，由命题 3 去除固定最大度限制）**：对所有整数 $q \ge 2$（包括非素数幂 $q = 6, 10, 12$）一致地有

     $$
     \frac{(1 + n(q - 1)) K_q(n, 1)}{q^n} \longrightarrow 1 \qquad (n \to \infty),
     $$

     解决了 [Solov'eva（2009 年公开问题集第 12 页）](https://web.archive.org/web/20250828064553id_/https://people.kth.se/~olohed/Openproblemsalll.pdf#page=12) 中的覆盖部分（非素数幂字母表上的打包问题仍未解决，本文未给出对所有 $q$ 一致的显式收敛速率）。对一般混合汉明图 $H = K_{q_1} \square \cdots \square K_{q_n}$（$q_i \ge 1$），只要 $\max_i (q_i - 1) / (1 + \bar{d}(H)) \to 0$（空乘积时最大值为 $0$），即有 $\mathcal{D}(H) \to 1$。见 [Pseudo-Proofs 覆盖码模块](Pseudo-Proofs/3_products/5_codes.md#3_products/5_codes::cor::covering)、[Lean/Covering/Basic.lean](Lean/Covering/Basic.lean)、[Lean/Covering/UnitBalls.lean](Lean/Covering/UnitBalls.lean) 与 [Lean/Covering/Limit.lean](Lean/Covering/Limit.lean)。
   - **连通支配数（推论 4）**：对最大度一致有界的连通因子，当 $\bar{d}(H) \to \infty$ 时，一致地有 $(1 + \bar{d}(H))\gamma_c(H) / |V(H)| \to 1$，特别地对任意固定连通图 $G$ 有 $\gamma_c(G^{\square n}) \sim \gamma(G^{\square n})$。

2. **无界度极值包络与阈值（定理 5、推论 6）**：当正有理数 $\mu \to \infty$ 时，分别给出平均度为 $\mu$ 的乘积在整数最大度上界 $D \ge 1$ 下归一化支配密度的上确界，以及实数参数 $R \ge 1$ 所给二阶矩预算 $E_2(H) \le R \mu$ 下该密度的上确界与下确界的渐近包络；两类约束下一致收敛到 $1$ 的充要阈值分别为 $\mu / D - \log(1 + \mu) \to +\infty$ 与 $R \to 1$。

3. **逐因子收敛判据（定理 7）**：在 $\bar{d}(H) > 0$ 与二阶矩间隙 $\bar{d}(H)^2 / E_2(H) - \log(1 + \bar{d}(H)) \to +\infty$ 下，刻画 $\mathcal{D}(H) \to 1$ 当且仅当对任意固定 $\delta > 0$，各因子的开邻域盈余之和 $\mathcal{S}_\delta(H) \to 0$。

4. **不可达性、局部度统计反例与变基图谱（命题 8–12、定理 8）**：证明极值包络可以不可达，构造具有完全相同度序列、边端点度分布与最大邻点度联合分布但极限密度不同的连通图序列，并证明若允许连通基图 $G_n$ 随维数 $n$ 变化（且 $|V(G_n)| \ge \max(2, n)$），则可逼近任意非负实数列 $r_n \ge 0$（当 $r_n \le 1$ 时可取为树）。

### 项目地址与 AI 使用说明

- **GitHub 仓库**：https://github.com/xuda-ye-math/ADCP
- **AI 使用说明**：原证明与 Lean 4 形式化由 GPT 6.3 Astra 得到，后期的文章润色与代码整理由 Gemini 4 Neon 完成。作者已审阅全部数学论证与验证输出，并对本文内容承担全部责任。
