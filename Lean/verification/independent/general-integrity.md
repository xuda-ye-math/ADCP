# General.lean 独立可信性审计

> **历史审阅快照**：本文记录项目重组前的独立审计记录，部分模块路径与行号仅对应当时快照。当前版本请参阅 [Lean README](../../README.md) 与 `verification/logs/final/`。

**结论**　未发现能推翻结论的定义偏差、隐含前提、采样独立性错误、查询漏计、从子序列到全序列的跳步或额外公理。入口定理适用于每个固定的有限非空简单图，覆盖所问的连通非平凡情形。本审计复用已有 `.olean`，没有重建项目或执行 leanchecker。以下检查与源码重建、内核重放互补。

## 1. 定理是否与猜想相同

* `General.lean:21–30` 的 `ADCP.adcp_explicit` 只要求 `{V : Type} [Fintype V] [Nonempty V] (G : SimpleGraph V)`。先固定图，随后自然数维度趋于无穷，极限取实数通常拓扑。展开式恰为 $(1+n(2|E|/|V|))\gamma(G^{\square n})/|V|^n\to 1$。除法在实数内进行。另一个等价式在第 33 行才要求边数为正。
* `ADCP/GraphModel.lean:15–27,106–135` 从零维单点无边图递归取 mathlib 的 `SimpleGraph.boxProd`。支配条件为所选点的闭邻域并等于全集，`dominationNumber_spec` 用全集见证可行性，再由自然数下确界取到最小值。`Power/Product.lean:35–53` 证明了与长度 $n$ 字串上恰改一条边的图同构。`ADCP/GraphTheorem.lean:19–30` 由握手定理核对无序边数与平均度。
* 独立脚本 `/tmp/ADCPGeneralIntegrity.lean:35–61` 在 `Fin n → V` 上直接写出闭覆盖谓词，证明原支配数满足其 `IsLeast`，并导出连通非平凡版本。第 62–103 行另外将任意宇宙层级的有限非空顶点集转移至 `Fin |V|`，双向传送覆盖并保持边数，得到 `IndependentReview.fully_explicit`。其结论为任意 $\varepsilon>0$ 存在 $N$，所有 $n\ge N$ 的绝对误差均小于 $\varepsilon$。该检查验证语义和量词，极限证明本身使用被审计定理。

## 2. 可信性与实际依赖

在 `/data/projects/ADCP/Lean` 使用 Lean 4.34.1（提交 `5045d0056413266e57c625dcd7c365b10e377c52`）。mathlib 当前提交与清单同为 `d13f23b723b8a846827a245b89c10fc7d3f11612`，其已追踪文件没有本地修改。入口文件 SHA-256 为 `ee90a473a85e9c7abe283b1c573c43bd892cb5397b62c79404f4f984880f29c9`。

```sh
cd /data/projects/ADCP/Lean
lake env lean /tmp/ADCPGeneralIntegrity.lean > /tmp/ADCPGeneralIntegrity.log 2>&1
grep -E 'depends on axioms|^root=|^axioms=' /tmp/ADCPGeneralIntegrity.log
```

实测退出码 0，无警告或错误。三个公开结论、九个关键中间结果及两个独立推论的 `#print axioms` 均只有 `propext`、`Classical.choice`、`Quot.sound`。脚本另外从 `env.checked.get` 逐项遍历 `ADCP.adcp_explicit` 的声明，利用 `getUsedConstantsAsSet` 检查类型与可读定义体中的常量，不依赖导入模块预先汇总的公理列表。

```text
root=ADCP.adcp_explicit visited=38814 remaining=0 own=874 ownThms=657 modules=77
axioms=#[Quot.sound, Classical.choice, propext] unsafe=#[] missing=#[]
```

这里的数量包含自动生成的方程和证明。日志每个 `dep` 行列出项目内依赖的模块及声明。实际依赖覆盖入口与全部 56 个 `General/` 模块。旧的三点路径定理、二分图结论、`Flips` 和 `NoIsolates` 都没有进入此证明依赖。特别地，`Power.Lift` 只贡献 `adj_update`，`ADCP.Degree` 只贡献 `ADCP.Packing.System.err.eq_1`。源码检查也没有发现 `sorry`、`admit`、自定义 `axiom`、`native_decide`、`unsafe` 或改变信任级别的命令。脚本中的 `run_cmd` 仅在独立推论之后读取环境。

## 3. 重点攻击面

**采样与条件化。** `General/LiftLaw.lean:54–106` 通过非零标量与输入相位外的置换平移建立各令牌等边际概率，保留块内任意相关性。`General/Realize.lean:28–60` 用有限集合的基数精确实现两种辅助随机位。`General/Tests.lean:34,60,85` 对乘积公式要求检查集合投影至块地址为单射，两个测试的独立性也按块地址的交集判断。`ADCP/Degree/Variance.lean` 以交换坐标的双射证明乘积因子化。`General/BackupTests.lean:84–105` 通过 `StarsMate.capture_injective` 验证单射，配对方向共用的标记按两元纤维去重。`General/Variance.lean:15,59` 对重叠测试直接以 1 计费，活跃条件只用于逐样本比较，随后丢掉条件并取无条件二阶矩。没有把条件分布当作原分布的步骤。零横和与特殊目标的例外在 `StarsCount.lean` 及 `Average.lean:57,71` 以频率 $1/|R|$ 和平方上界处理。

**匹配与查询。** `General/WebSystem.lean` 只让末位填充为零的提议成为候选，两个不同候选至多共用一个端点。所有提议仍按完整集合均匀有放回抽样。`ADCP/Drift.lean:136`、`Process.lean`、`PackingBound.lean:126` 给出有限步误差和剩余点数控制。初始样本与历史分开求平均。`ADCP/History.lean:131,175,243` 的回溯依赖集只用潜在候选及历史构造，证明任意两个初始集合在该依赖集上一致即给出相同选择。`General/Queries.lean` 将备选匹配的线顶点映到其唯一读块，`QueriesPolicy.lean:24–35` 对任意两张表证明局部性。主匹配和标记方向均不读输入表。查询期望上界为 $\exp((d+1)H)$，其中 $d$ 为方向数。由 `Matchings.lean:41` 先选定 $H$，再允许扩域变大，故该项能在 `Expense.lean:55` 被吸收。

**碰撞与冻结。** `General/RecordDecode.lean:45–117`、`RecordRecover.lean` 证明主匹配排斥其余所需标记，提案与备选同一探针要求相反的许可状态。固定报告和附加方向至多解出一个动作。`RecordCount.lean:31` 对同一报告保留一个代表，其余动作单射到有序方向对。特殊目标可能使两标记重合，`LossDuplicates.lean:63` 明确加入 $1/|R|$。只有落在调色板内的报告计入单射编码。`Freeze.lean:41` 先把查询罚项和输出损失相加，再用 `Selection.lean:22` 固定标记、预留位及两段历史，保留输入表平均。这里没有要求损失和查询量相互独立。

**从固定表到真实邻居。** `General/Movement.lean:52,67` 以特征二的平方可加性证明真实单块更新恰好实现平移。`General/Lift.lean:57–102` 在目标状态检查改动的块是否被查询，未读该块时由局部性保证真实标签一致。例外数按所有动作求和，连未获许可的动作都计入上界。每个动作是置换，故第 111 行得到例外平均恰为旧容量乘平均查询数。第 132–176 行先固定输入和重编码，再对独立均匀平移换元，最后选一套供所有顶点共用的种子。

**从有限构造到全序列。** `General/Supply.lean:17–62` 证明了 `Supply`，入口没有把它当假设保留。常数 $4+3T+4T^2$ 只依赖 $T=|F^\times|$。`IterStep.lean` 和 `Iteration.lean` 以正余量支付缩减损失，加一个空标签维持严格容量不等式。中间只需有限次选取大指数，最后一步覆盖所有足够大指数。`General/Graph.lean:51–92` 按指数的有限剩余类补齐所有充分大的二进制尺度。`Power/Bridge.lean:18` 再对有限多个前缀倍数统一取阈值。`Power/Repair.lean:135` 和 `Recursive.lean:37,52,91` 对缺色前缀使用后缀的真实支配集，先递归得到比例 $O(1/n)$，再收紧常数。下界来自 `Power/Lower.lean:147` 的闭球倒数权重估计。无边图另证每一维密度都等于 1。

## 4. 解释边界

`General/WebPacking.lean` 开头的 “A single common history suffices for every seed” 若理解成逐种子同时达到误差界，会强于该文件的实际定理。形式结论只要求在种子与历史上联合平均，随后固定一套策略控制剩余输入的均值，已经足够。未见证明把这个均值误用成逐种子的保证。整套构造为存在性证明，阈值可以极大，结论也不声称对随维度变化的图族一致成立。
