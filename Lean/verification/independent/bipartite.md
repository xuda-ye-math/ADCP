# 固定路径与二分图的独立审阅

> **历史审阅快照**：本文记录项目重组前的独立审阅记录，部分模块路径与行号仅对应当时快照。当前版本请参阅 [Lean README](../../README.md) 与 `verification/logs/final/`。

**结论**　审阅通过。在 `import Power.Path` 的现有 Lean 环境中，每个固定的有限、非空、无孤立点的二分简单图 $G$ 都满足所述支配数渐近式。路径的条件为 $m\ge 2$，维度 $n$ 取全部充分大的自然数。以下核查未发现系数、量词、图模型或未封闭假设方面的问题。七个主结论均用到了已经证明的通用有限规则，均未引用旧的三顶点路径主结论。

## 定理与量词

令 $v=|V|$、$e=|E|$、$\mu=2e/v$，记 $\gamma_n=\gamma(G^{\square n})$。`Power/Bipartite.lean:38–105` 给出

$$
 \frac{(1+n\mu)\gamma_n}{v^n}\longrightarrow1,
 \qquad
 \gamma_n\sim\frac{v^{n+1}}{2ne}.
$$

此处主定理 `ADCP.Power.adcp_bipartite` 和 `bipartite_asymptotic` 的前提为 `[Fintype V] [Nonempty V]`、`G.IsBipartite`、`NoIsolates G`。Mathlib 的二分性为 `G.Colorable 2`，无孤立点的定义为 `∀ x, ∃ y, G.Adj x y`。不要求连通、正则、两侧等大或存在完美匹配。空顶点集单独被 `Nonempty` 排除。非平凡连通二分图和非平凡有限树分别由 `adcp_connected_bipartite` 和 `adcp_tree` 覆盖，二者均需 `[Nontrivial V]`。探针另用 Mathlib 的 `isTree_iff_connected_and_card` 推出树的主项为 $v^{n+1}/(2n(v-1))$。这条显式树公式在探针中证明，项目的 `adcp_tree` 本身陈述密度极限。

`Power/Path.lean:15–80` 取顶点集 `Fin m`，相邻当且仅当自然数值相差一。顶点值模二给出翻转函数，$m\ge2$ 时由预连通性和非平凡性得到无孤立点。边数证明把 `Fin (m-1)` 单射映到无序对 $\{i,i+1\}$，再证明像恰为边集，故边数为 $m-1$。转换自然数减法为实数减法时使用了 $1\le m$。于是

$$
 \bar d(P_m)=\frac{2(m-1)}m,
 \qquad
 \gamma(P_m^{\square n})\sim\frac{m^{n+1}}{2n(m-1)}.
$$

探针第 66–132 行检查了边数、按顶点求平均的度、密度的 ε–N 表述和主项。还经 Mathlib 自带的路径二分着色、预连通性以及一般连通二分图定理交叉验证路径密度。由 `path_asymptotic` 独立导出的 `IndependentPowerAudit.pathRatio` 明确给出

$$
 \forall m\ge2\;\forall\varepsilon>0\;\exists N\ge1\;\forall n\ge N,
 \quad\left|\frac{2(m-1)n \gamma(P_m^{\square n})}{m^{n+1}}-1\right|<\varepsilon.
$$

$N$ 可依赖 $m,\varepsilon$。探针先证比较函数在 $n>0$ 时非零，因此自然数维度 0 的除法约定不影响极限。另对 $m=2,3,4$ 化简，分子中乘 $n\gamma_n$ 的系数分别为 2、4、6。

## 证明中的关键环节

1. **图与支配数。** `ADCP/GraphModel.lean:14–27,105–145` 从零次单顶点图递归取 Mathlib 的 `□`，支配数对闭邻域覆盖的有限集大小取 `sInf`，并证明最小值可取到。`Power/Basic.lean:15–58`、`Power/Product.lean:11–63` 将单坐标沿边改变的字模型与递归积建立同构，转移支配数。探针第 12–37 行直接核验邻接充要条件、覆盖见证及对任意其他覆盖的最小性。前缀可见颜色按开邻域计数。
2. **固定规则的假设。** `ADCP/Frozen.lean:19–35` 要求有限非空的种子空间、正色数、每个增量相同的边际概率 $0<\tau<1$ 及正容差。跨块按函数空间均匀采样，不要求同一行内各增量独立。`ADCP/Existence.lean:17–47` 证明 `large_groups`，再以 `ADCP/Parameters.lean:57–90` 的 `frozen_of_large_groups` 构造 `frozen_supply`。辅助有限域先选定，后用剩余的二进制维度构造群，覆盖每个充分大的指数。固定规则通过 `ADCP/Selection.lean:22–67` 对整张表的分布平均后选定一次历史。
3. **向图提升。** `Power/Lift.lean:23–91,125–249` 用奇偶翻转和另一侧置换的平移得到 $\tau=\mathrm{meanU}/q$ 的边际概率。状态平移为置换，重排乘积平均得到所需的各块种子分布。若目标状态不查询移动块，规则的局部性保证冻结颜色可实现。其余损失的平均上界为 $q \mathrm{queryMean}$，可由固定规则所给的 $2q \mathrm{queryMean}$ 支付。最后选定一组种子，得到实际着色。调用处已证 $q>0$ 和 $0<\mathrm{meanU}<q$ 所需的概率条件。
4. **从倍增到全体维度。** `Power/Iteration.lean:34–57,83–138` 与 `Power/Cover.lean:39–80` 从单射着色起步，并保留一个未用颜色，确保可继续严格满足 $\mathrm{meanU}<q$。每次提升使相对缺额的上界平方。固定前面各步再调最后一次指数，得到每个固定 $B>0$ 的全部充分大的 $B2^j$ 长度所需的前缀。`Power/Bridge.lean:18–62,127–151` 对有限多个 $B\in[k,2k+1]$ 同时取阈值。令 $t=2^{\lfloor\log_2\lfloor n/(k+1)\rfloor\rfloor}$、$B=\lfloor n/t\rfloor-1$，余长 $d=n-Bt\in[t,2t)$。这一步覆盖每个充分大的 $n$。
5. **拼接与下界。** `Power/Repair.lean:27–41,65–159` 用无孤立点保证每个后缀坐标有可用边，结合二分翻转得到后缀支配集占比至多 $2/(d+1)$。按缺色前缀补点并对目标颜色求和，得到上界。`Power/Lower.lean:20–64,79–166` 利用相邻词仅一个坐标的度可能变化，给每个词赋权 $1/(1+v+\deg x)$，每个闭邻域总权重至多一。柯西不等式给出 $\gamma_n\ge v^n/(1+v+n\mu)$。非空且无孤立点保证 $\mu>0$，上下界遂得密度极限。转主项时用 $1-(1+n\mu)^{-1}\to1$ 去掉闭邻域中的常数项。

## 依赖与可信边界

`Power/Basic.lean` 导入 `ADCP.GraphTheorem`，该模块会导入旧三顶点路径证明。为区分模块可见性和实际依赖，探针第 168 行起按声明来源模块遍历 `ADCP.*` 与 `Power.*` 内类型和证明体引用的常量，包括私有辅助声明。正对照从 `ADCP.adcp_pathGraph_three` 同时找到了 `ADCP.adcp_p3` 与 `ADCP.frozen_supply`。

| 在 `ADCP.Power` 下检查的根声明 | 可达项目声明数（含自身） |
|---|---:|
| `adcp_path` | 731 |
| `path_density_limit` | 740 |
| `path_asymptotic` | 741 |
| `adcp_bipartite` | 730 |
| `bipartite_asymptotic` | 733 |
| `adcp_connected_bipartite` | 731 |
| `adcp_tree` | 732 |

七条依赖链均到达 `frozen_supply`、`large_groups`、`frozen_of_large_groups`、图提升、前缀、修补、上下界和乘积转换。均未到达 `ADCP.Theorem`、`ADCP.Main`、`ADCP.Path`、`ADCP.Masked` 中的声明或探针列明的旧路径特例。对 `path_asymptotic`，来自 `ADCP.GraphTheorem` 的声明仅为平均度、平均度恒等式、归一化密度及相应自动生成的辅助声明。

`#print axioms` 对 15 个项目声明和 2 个探针推论均仅报告 `propext`、`Classical.choice`、`Quot.sound`。七个根声明还用 `Lean.collectAxioms` 逐项检查白名单。未发现 `sorryAx`、自定义公理或外加猜想。此结论针对已导入的声明及其证明依赖。

## 复现

在 Lean 4.34.1、Mathlib 提交 `d13f23b723b8a846827a245b89c10fc7d3f11612` 下执行，退出码 0，无警告。

```sh
cd /data/projects/ADCP/Lean
lake env lean -DwarningAsError=true /tmp/ADCPPowerProbe.lean
sha256sum -c /tmp/ADCPPowerProbe.sha256
```

实测输出见 `/tmp/ADCPPowerProbe.log`。十个所审 `Power` 源文件的哈希复核通过。此次检查只读项目，依赖既有编译产物，未重建工程，未用 `leanchecker` 重新回放依赖，亦未逐行复核旧项目所有有限规则底层引理。结论限于固定图及固定路径，未审查路径规模随维度变化的情形。
