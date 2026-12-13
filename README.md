# ADCP · 笛卡尔积中的渐近支配数

本仓库包含论文 *Asymptotic Domination in Cartesian Products of Graphs* 的完整 LaTeX 源码、模块化 Pseudo Proofs 证明库以及 Lean 4 形式化验证代码。

设 $H = G_1 \square \cdots \square G_n$ 为有限非空简单图的笛卡尔积，记其总平均度为 $\Lambda = \bar{d}(H) = \sum_{i=1}^n \bar{d}(G_i)$，闭邻域支配数为 $\gamma(H)$，归一化支配密度为

$$
\mathcal{D}(H) = \frac{(1 + \Lambda)\gamma(H)}{|V(H)|}.
$$

主论文采用全局连续编号，包含四条定理（**定理 1、5、7、8**）、四条推论（**推论 2、3、4、6**）及核心命题（**命题 8–12**），全部核心结论均已在 Lean 4.34.1 中完成无 `sorry` 形式化验证。

## 目录与阅读入口

| 目的 | 文件 |
| --- | --- |
| 论文主文件与引言概览 | [Paper/main.tex](Paper/main.tex) · [Paper/sections/introduction.tex](Paper/sections/introduction.tex) · [Paper/main.pdf](Paper/main.pdf) |
| 定理 1 与推论 2–4（有界度乘积、固定图幂、网格、覆盖码、连通支配） | [Paper/sections/products.tex](Paper/sections/products.tex) |
| 定理 5 与推论 6（二阶矩约束下的极值密度与一致收敛阈值） | [Paper/sections/extrema.tex](Paper/sections/extrema.tex) |
| 定理 7（二阶矩间隙下的逐因子收敛判据） | [Paper/sections/criterion.tex](Paper/sections/criterion.tex) |
| 命题 8–12 与定理 8（极值不可达性、度统计反例、桥图与任意密度序列逼近） | [Paper/sections/examples.tex](Paper/sections/examples.tex) |
| 论文—Lean 声明对照表（Section 9）与总结（Section 10） | [Paper/sections/verification.tex](Paper/sections/verification.tex) · [Paper/sections/conclusion.tex](Paper/sections/conclusion.tex) |
| 模块化 Pseudo Proofs 证明库与参考文献 | [Pseudo-Proofs/README.md](Pseudo-Proofs/README.md) · [Pseudo-Proofs/references.md](Pseudo-Proofs/references.md) |
| Lean 4 形式化说明与独立校验入口 | [Lean/README.md](Lean/README.md) · [Lean/General.lean](Lean/General.lean) · [Lean/verification/check.py](Lean/verification/check.py) |

## 核心成果概览

1. **有界最大度一般乘积（定理 1）**：只要所有因子的最大度有一致上界 $\Delta \ge 1$，无论因子阶数、连通性或孤立点比例如何，当 $\Lambda \to \infty$ 时一致地有 $\mathcal{D}(H) \to 1$。由此及底层的后缀修补界（命题 3）得到：
   - **固定图幂与高维网格（推论 2）**：对任意固定图 $G$，当 $n \to \infty$ 时有 $\mathcal{D}(G^{\square n}) \to 1$；当 $|E(G)| > 0$ 时 $\gamma(G^{\square n}) \sim |V(G)|^{n+1} / (2n |E(G)|)$（特别地 $\gamma(P_3^{\square n}) \sim 3^{n+1} / (4n)$）。对高维网格 $P_{m_1} \square \cdots \square P_{m_n}$（$m_i \ge 2$）有一致渐近公式。
   - **一致半径一覆盖码与混合汉明图（推论 3，由命题 3 去除固定最大度限制）**：对所有整数 $q \ge 2$（包括非素数幂 $q = 6, 10, 12$）一致地有

     $$
     \frac{(1 + n(q - 1)) K_q(n, 1)}{q^n} \longrightarrow 1 \qquad (n \to \infty),
     $$

     解决了 [Solov'eva（2009 年公开问题集第 12 页）](https://web.archive.org/web/20250828064553id_/https://people.kth.se/~olohed/Openproblemsalll.pdf#page=12) 中的覆盖部分（非素数幂字母表上的打包问题仍未解决，本文未给出对所有 $q$ 一致的显式收敛速率）。对一般混合汉明图 $H = K_{q_1} \square \cdots \square K_{q_n}$（$q_i \ge 1$），只要 $\max_i (q_i - 1) / (1 + \Lambda) \to 0$（空乘积时最大值为 $0$），即有 $\mathcal{D}(H) \to 1$。见 [Pseudo-Proofs 覆盖码模块](Pseudo-Proofs/3_products/5_codes.md#3_products/5_codes::cor::covering)、[Lean/Covering/Basic.lean](Lean/Covering/Basic.lean)、[Lean/Covering/UnitBalls.lean](Lean/Covering/UnitBalls.lean) 与 [Lean/Covering/Limit.lean](Lean/Covering/Limit.lean)。
   - **连通支配数（推论 4）**：对最大度一致有界的连通因子，当 $\Lambda \to \infty$ 时，一致地有 $(1 + \Lambda)\gamma_c(H) / |V(H)| \to 1$，特别地对任意固定连通图 $G$ 有 $\gamma_c(G^{\square n}) \sim \gamma(G^{\square n})$。

2. **无界度极值包络与阈值（定理 5、推论 6）**：当正有理数 $\Lambda \to \infty$ 时，分别给出整数最大度上界 $D \ge 1$ 下归一化支配密度的上确界，以及实数参数 $R \ge 1$ 所给二阶矩预算 $E_2(H) \le R \Lambda$ 下该密度的上确界与下确界的渐近包络；两类约束下一致收敛到 $1$ 的充要阈值分别为 $\Lambda / D - \log(1 + \Lambda) \to +\infty$ 与 $R \to 1$。

3. **逐因子收敛判据（定理 7）**：在 $\Lambda > 0$ 与二阶矩间隙 $\Lambda^2 / E_2(H) - \log(1 + \Lambda) \to +\infty$ 下，刻画 $\mathcal{D}(H) \to 1$ 当且仅当对任意固定 $\delta > 0$，各因子的开邻域盈余之和 $\mathcal{S}_\delta(H) \to 0$。

4. **不可达性、局部度统计反例与变基图谱（命题 8–12、定理 8）**：证明极值包络可以不可达，构造具有完全相同度序列、边端点度分布与最大邻点度联合分布但极限密度不同的连通图序列，并证明若允许连通基图 $G_n$ 随维数 $n$ 变化（且 $|V(G_n)| \ge \max(2, n)$），则可逼近任意非负实数列 $r_n \ge 0$（当 $r_n \le 1$ 时可取为树）。

## 项目地址与 AI 使用说明

- **GitHub 仓库**：https://github.com/xuda-ye-math/ADCP
- **AI 使用说明**：原证明与 Lean 4 形式化由 GPT 6.3 Astra 得到，后期的文章润色与代码整理由 Gemini 4 Neon 完成。作者已审阅全部数学论证与验证输出，并对本文内容承担全部责任。
