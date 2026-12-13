# 一般图 ADCP 的独立语义审计

> **历史审阅快照**：本文记录项目重组前的独立语义审计，部分模块路径与行号仅对应当时快照。当前版本请参阅 [Lean README](../../README.md) 与 `verification/logs/final/`。

**三条定理与原猜想吻合，归一化结论还适用于所有有限非空简单图。** 对每个固定的 $G=(V,E)$，记 $v=|V|$、$m=|E|$，令 $\gamma_n$ 为 $G^{\square n}$ 的闭邻域支配数。已在独立的元组模型中由公开定理导出

$$
\forall\varepsilon>0,\ \exists N\in\mathbb N,\ \forall n\geq N,\quad
\left|\left(1+n\frac{2m}{v}\right)\frac{\gamma_n}{v^n}-1\right|<\varepsilon.
$$

原猜想中的非平凡连通图还满足 $m>0$，因此也有 $\gamma_n \sim v^{n+1}/(2nm)$。未发现额外的图结构、可判定性、维数子列或参数一致性要求。这里的 $N$ 可以依赖 $G$ 和 $\varepsilon$。

## 三条定理的范围

| `General.lean` | Lean 中的前提 | 审计结果 |
|---|---|---|
| `ADCP.adcp`，第 21–23 行 | `V : Type`、`[Fintype V] [Nonempty V]`、`G : SimpleGraph V` | 正是归一化实数列沿所有自然数趋于 1 |
| `ADCP.adcp_explicit`，第 26–30 行 | 同上 | 与上一条的命题定义相等，探针 `explicit_iff` 由 `Iff.rfl` 证明 |
| `ADCP.dominationNumber_boxPower_asymptotic`，第 33–36 行 | 再加 `0 < G.edgeSet.ncard` | 等价于 $\gamma_n/(v^{n+1}/(2nm))\to1$，正边数是必要条件 |

`SimpleGraph` 的邻接关系对称且无自环。没有连通、二分、正则、无孤立点、指定最小度、`DecidableEq V` 或 `DecidableRel G.Adj` 的公开前提。`General/Graph.lean` 的中间定理使用的 `Supply` 已在 `General/Supply.lean` 第 17 行证明，并由 `General.lean` 实际传入。内部构造使用有限域和二幂长度，最终的 `atTop` 以整个 $\mathbb N$ 为底集。探针 `original` 直接给出上面的全序列量词。

## 独立检验方法

验证文件为 `/tmp/ADCPGeneralProbe.lean`。以下各项从独立定义出发，图模型、覆盖条件、最小性和系数的对应只需项目中的定义及 mathlib。

1. **图与坐标。** `ADCP/GraphModel.lean` 第 15–27 行把零次幂定为单点空边图，每步取 mathlib 的 `□`。探针 `Step` 在 `Fin n → V` 上要求恰好一个坐标不同，且每个不同坐标的值由基图的边相连。`pack`、`pack_adj` 按首坐标和余下坐标归纳，证明该条件与递归积的邻接双向等价，包括 $n=0$。这排除了允许同时改变多个坐标的积。
2. **闭邻域与最小性。** `ADCP/GraphModel.lean` 第 106–107、123–124 行采用所选顶点的闭邻域之并及可行基数的 `sInf`。探针 `Covers` 只要求选集外每个元组邻接一个选中的元组，`minCover` 对有限的 `Set` 以 `Nat.find` 取最小基数。全集保证可行，`minimal` 给出取到及下界。`feasible_iff` 对**每个** $k$ 证明两边存在同样大小的覆盖，`min_eq` 据此证明两个最小值相等。没有使用项目现成的支配集等价引理、最小性引理或坐标模型定理。
3. **边数与归一化。** mathlib 的 `G.edgeSet` 是 `Sym2 V` 中无序点对的集合。探针 `orderedCount` 独立计数 $V\times V$ 内有序相邻点对，通过到 `G.Dart` 的双射和 mathlib 的二对一计数证明其值为 $2m$。`normalized` 直接以元组总数作分母，`normalized_formula` 和 `normalized_eq` 证明分母为 $v^n$，且全式与 `ADCP/GraphTheorem.lean` 第 19–24 行相等。除法在实数上进行，无整数截断。
4. **任意有限顶点类型。** 项目公开签名使用最低类型宇宙中的 `Fintype`。探针使用 `V : Type*`、`[Finite V]`，通过 `Finite.equivFin V` 重标顶点，由 `pack_adj`、`min_eq`、`edges_eq` 同时保持邻接、最小覆盖数、边数，顶点数由双射保持。`all_finite` 因而消除了宇宙和显式枚举方面的书写限制。
5. **极限与等价式。** `ratio` 利用右端在 $n\ge1$ 时非零，将 `~[atTop]` 转为比值趋于 1。`original` 从连通和非平凡推出存在边，不附加正边数前提。`normalizations_iff` 还对任意实数列 $a_n$、任意 $v,m>0$ 独立证明两种形式互推。对 $n\ge1$ 有

$$
\left(1+n\frac{2m}{v}\right)\frac{a_n}{v^n}
=\left(1+\frac{v}{2nm}\right)\frac{a_n}{v^{n+1}/(2nm)} .
$$

右侧第一因子趋于 1。$n=0$ 时右端涉及除零，既不用于该等式，也不影响尾部极限。

## 边界与核验范围

- $v>0,m=0$ 时，探针 `no_edges`、`no_edges_normalized` 证明 $\gamma_n=v^n$ 且归一化值逐项等于 1，包括单顶点图。此时主项表达式在 Lean 的除零约定下恒为 0，与严格正的 $\gamma_n$ 无法渐近等价。`leading_iff` 证明对有限非空图，主项等价式成立当且仅当 $m>0$。
- $v=0$ 时，通常实数公式无定义。Lean 中每个正维数的分母为 0，按约定该项为 0。`normalized_iff` 证明对有限简单图，归一化极限为 1 当且仅当顶点集非空。

在 `/data/projects/ADCP/Lean` 使用 Lean 4.34.1 执行以下两条检查，均以状态 0 退出。

```sh
lake env lean -DwarningAsError=true General.lean
lake env lean -DwarningAsError=true /tmp/ADCPGeneralProbe.lean
```

`#print axioms` 对三条公开定理以及 `min_eq`、`all_finite`、`original`、`normalized_iff`、`leading_iff`、`normalizations_iff` 均只列出 `propext`、`Classical.choice`、`Quot.sound`，未出现 `sorryAx` 或专设公理。输出保存在 `/tmp/ADCPGeneralProbe.log`。

本次独立验证的是数学陈述、定义对应和边界条件。极限本身通过三个公开结果接入，未另行重证底层组合构造，也未从零重编全部依赖。项目源码未修改。
