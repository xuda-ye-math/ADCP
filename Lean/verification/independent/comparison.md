# P₃ 两条证明路线的独立核对

> **历史审阅快照**：本文记录项目重组前早期 $P_3$ 版本的独立核对结果，其中部分模块路径、行号与临时路径仅对应当时快照。当前完整证明与验证结果请参阅 [Lean README](../../README.md)、[Pseudo Proofs](../../../Pseudo-Proofs/README.md) 与终版验证日志 `verification/logs/final/`。

## 主命题与 Lean 的依赖

[PP 主定理](/data/projects/ADCP/Pseudo-Proofs/path.md#path::thm::adcp) 与 [Lean 主定理](/data/projects/ADCP/Lean/ADCP/Theorem.lean#L17) 都无条件证明，对固定的三顶点二边路径，沿所有正整数维度有

$$
\lim_{n\to\infty}\left(1+\frac{4n}{3}\right)
\frac{\gamma(P_3^{\square n})}{3^n}=1,\qquad
\gamma(P_3^{\square n})\sim\frac{3^{n+1}}{4n}.
$$

Lean 的 $n$ 取自然数，在无穷远处包含或省略 $n=0$ 无关。`ADCP.gamma` 是三元词模型下的最小闭邻域覆盖数。`ADCP.Adj` 约束恰有一个坐标在中点与端点之间切换。`ADCP.Sees` 则只用开邻域。单独的 [GraphModel.lean](/data/projects/ADCP/Lean/ADCP/GraphModel.lean#L159) 以 `wordIsoPathPower` 和 `dominationNumber_pathPower` 证明与迭代笛卡尔积的支配数完全相等。

Lean 的关键证明依赖可压缩为下表。省略共同的 `ADCP.` 前缀。

| 步骤 | 产生该结论的声明 |
|---|---|
| 较大群上的固定规则 | `large_groups` 内调用 `choose_palette`、`Packing.choose_horizon`、`Palette.survivors_bound`、`Palette.query_bound`、`Palette.select_history` |
| 对每个充分大的二进指数构造规则 | `frozen_supply = frozen_of_large_groups large_groups` |
| 升维和一次平方 | `rates_of_frozen` 产生 `RateStep`，`binaryStep_of_rates` 产生 `BinaryStep` |
| 迭代并叠加 | `masked_of_step` 产生 `MaskedSupply`，`prefix_of_masked` 产生 `PrefixSupply` |
| 全维上下界 | `adcp_of_prefix` 合并 `density_upper_of_prefix` 和 `density_lower` |
| 最终结果 | `adcp_p3 = adcp_of_frozen frozen_supply`，随后得到 `adcp_p3_ratio`、`gamma_p3_asymptotic` |

[Main.lean](/data/projects/ADCP/Lean/ADCP/Main.lean#L18) 的归约定理分别有前提。[Existence.lean](/data/projects/ADCP/Lean/ADCP/Existence.lean#L47) 已给出所需的 `frozen_supply`。入口应选 `ADCP.Theorem`。`ADCP.lean` 仅导入 `ADCP.Main` 与 `ADCP.Palette`，`ADCP.GraphModel` 也须另行导入才能在图模型中直接改写。

## 共同构造与不同前提

两条路线都记 $u$ 为允许翻转得到的不同颜色数的期望，$I$ 为翻转一个掩码位会改变颜色的坐标数的期望，$\beta=1-u/q$，$\tau=1-\beta$，$\rho=(1+\beta)^{-1}$。共同的核心是对每个固定旧染色，将 $u/b$ 基本保留，控制 $I/b$ 的增长，并使新缺额至多 $\beta^2+\eta$。两者都使用有限域上的主颜色逆映射、备份直线的匹配和源点颜色对的恢复。`Cone.primary_iff`、`Cone.backup_formula`、`Cone.recover_spec` 和 `Palette.frozen_lower_bound` 分别支撑这些步骤。沿匹配直线排除一个域增量最多损失 $L$ 个动作，恢复直线后利用匹配的不相交性排除重复计数。新增对的主动作被阻塞，因此与已有主颜色对互不重叠。

中间条件有实质差异。

- [PP 的二元模型](/data/projects/ADCP/Pseudo-Proofs/masked.md#masked::def::input) 允许任意固定 $0<a<1$，实际应用取 $a=2/3$。Lean 的 `meanU`、`meanI` 直接平均独立的均匀三元词和二元词，用三元字母 2 产生阻塞率 $1/3$。二者在本题的应用参数上重合。
- PP 的表块相互独立，块内任意相关，公共单标签许可概率为 $\tau$。各块联合分布不必一样。Lean 的 `FrozenSupply` 指定同一有限非空类型上的均匀种子及同一函数 $P$，各块取独立拷贝。许可子集由 $P$ 决定，块内也允许相关。实际调用的 `LocalCode.seedMoves` 正好满足此条件，`mean_mem_seedMoves` 给出 $\tau=u/q$。不能据此把 Lean 的表接口表述为任意实概率、任意异分布块的定理。
- 令 $m=|K|$，$M=|H|$，$W=H\times\mathbb Z/q\mathbb Z$，$L=Mq$，$J=m^2M$，$n_*=Jq=m^2L$。PP 状态为 $K^4\times W^K$，大小 $N=m^4L^m$。Lean 的 `Cone.Point` 保留每行的一位、域元素和群坐标，大小 $N=(2mL)^m$。四个域量通过求和导出，`Cone.moments_uniform` 说明其均匀性。实际计数的 `Cone.failure_bound` 和 `Cone.regular_count` 直接使用 `Cone.shift_moments`。两边 $N$ 的具体值不能混用。PP 对每个颜色独立以概率 $\rho$ 入选，Lean 取固定色板 $K^2\times S$，$|S|=\lfloor\rho L\rfloor$，新标签数 $m^2|S|$。

## 初始度数和匹配

用 $k=m-1$ 表示超边大小，$c=\rho\beta^{m-2}=(1-\rho)\beta^{m-3}$。两种潜在超图均线性且各顶点的潜在度为 $L$。实际超图保留预备点与有需求的直线。

[PP 的度数引理](/data/projects/ADCP/Pseudo-Proofs/palette.md#palette::lem::degrees) 分别以点或直线在场为条件，两个度数的条件均值都等于 $cL$。分成 $M$ 个相互独立、各自至多 $q$ 的计数组，得到单顶点偏离 $M^{-1/4}cL$ 的尾界 $2e^{-2c^2\sqrt M}$。固定 $m,q,\beta$ 后，顶点数至多为 $M$ 的固定次多项式。合并所有顶点和行的尾界得到同时成立的高概率事件。不能让 $m$ 与 $M$ 任意同步增长。

[Lean 的二阶矩估计](/data/projects/ADCP/Lean/ADCP/Degree.lean#L122) 在顶点在场时用 `deg_point_eq_passing` 与 `deg_line_eq_passing` 表示度数。去掉在场指示量得到平方误差的上界。两个无条件测试计数的均值依次为 $|S|\beta^{m-2}$、$(L-|S|)\beta^{m-3}$，各自与 $cL$ 相差至多 1。不同 $H$ 分量所用的表块互不相交，同组至多 $q$ 个选择。`Palette.expect_vertexError_le` 给出 $Lq+1$ 的逐项上界，`Palette.expect_startError_le` 汇总为

$$
\mathbb E\sum_{v\in V_0}\bigl(\deg_{V_0}v-cL\bigr)^2\le m(q+1)NL.
$$

设 $R_i$ 为第 $i$ 行许可动作数。`Palette.expect_rowCost_le` 给出 $\mathbb E Z\le m\sqrt{mLq}$，其中 $Z=\sum_i |R_i-\tau mL|$。对每个表逐行有 $R_i\ge\tau mL-Z$。这条确定性不等式适用于由匹配选出的行，无须假设这行与表独立。

[PP 的存活定理](/data/projects/ADCP/Pseudo-Proofs/greedy.md#greedy::thm::survival) 对近正则线性 $k$ 一致超图，以概率 $\lambda/D$ 独立保留每条边，再按独立均匀优先级贪心。有限深度邻域耦合到泊松分枝树。截断误差至多 $(2k\lambda)^R/R!$，树根存活概率满足

$$
v_R(s)=\exp\left(-\lambda\int_0^s v_{R-1}(t)^{k-1} dt\right).
$$

先固定深度送 $D\to\infty$，再增大深度，得到每一顶点未匹配概率一致为 $\psi_k(\lambda)+o(1)$，其中 $\psi_k(\lambda)=(1+(k-1)\lambda)^{-1/(k-1)}$。应用时 $D=cL$。有限深度耦合排除已见顶点引起的碰撞，优先级严格递减保证截断的阶乘衰减。此处的一致性用于条件于具体的实际超图后，对全部需求直线求和。

[Lean 的匹配定理](/data/projects/ADCP/Lean/ADCP/PackingBound.lean#L126) 每轮从全部 $NL$ 个标签中独立等概率有放回地抽取一个。只有潜在边且所有顶点仍在场才接收并删除其端点。令 $P_t=\mathbb E|V_t|$，$E_t=\mathbb E\sum_{v\in V_t}(\deg_{V_t}v-D_t)^2$。`Packing.target`、`Packing.System.err_step` 与 `error_step` 给出

$$
D_0=cL,\qquad D_{t+1}=D_t-\frac{(k-1)D_t^2}{NL},\qquad
E_{t+1}\le(1+2k/N)E_t+4k^3L .
$$

线性超图保证幸存顶点的度数损失可由被删邻点数计算。交叉项用相邻两端的误差平方控制。令 $T=2^r$，$C=m(q+1)$。当 $L$ 足够大时，`energy_estimate`、`pop_decrement`、`cumulative` 和 `Packing.target_sum` 给出

$$
E_t\le e^{2kT}(C+4k^3T)NL\quad(t\le TN),\qquad
\frac{rc}{1+4k}P_{TN}
\le\left(\sum_{t<TN}\frac{D_t}{NL}\right)P_{TN}\le(k+1)N .
$$

`small_population` 可指定任意 $\delta>0$，先取 $k+1\le\delta rc/(1+4k)$ 再取足够大的 $L$。应用 `Palette.survivors_bound` 只取 $\delta=1$，故 $P_{TN}\le N$。这给出对随机表与历史的总期望，未给出逐顶点概率或固定每张表的保证。

总量界足以控制缺额。设 $I_0$ 为初始顶点数，$U$ 为剩余顶点数，$A$ 为匹配边数，则 $I_0-U=(m-1)A$，有 $(m-2)A$ 条线匹配。若 $F_0$ 为主颜色对数，$Y$ 为该表与历史下对源点平均的冻结颜色数，则

$$
NY\ge F_0+(m-2)A(\tau mL-Z-L).
$$

用 $A\le N$ 和上述等式，再取期望，`Palette.aggregate` 及 `Estimates.total` 对损失统一估计。特别地，幸存项 $\tau mL \mathbb E U$ 除以 $Nn_*=Nm^2L$ 后至多为 $\tau/m$。因此无须证明每个顶点以高概率被匹配。

## 查询代价、种子与升维

[PP 查询引理](/data/projects/ADCP/Pseudo-Proofs/palette.md#palette::lem::queries) 沿保留的潜在边中优先级递减的链回溯，汇集全部探针所在的块。从给定点出发的长度 $t$ 的候选链最多 $L(kL)^{t-1}$ 条，每条以概率 $(\lambda/(cL))^t/t!$ 被保留且有指定顺序，因此

$$
\mathbb E|\mathcal Q(Y)|\le\frac{m-2}{k}\bigl(e^{k\lambda/c}-1\bigr).
$$

[Lean 的回溯](/data/projects/ADCP/Lean/ADCP/History.lean#L131) 按时间倒序检查所有潜在的相交试边。`Packing.System.play_choice_congr` 说明，只要依赖集中的初始状态一致，存活与所选边都一致。点无需读表，线只读一个探针块。`expect_card_deps_le`、`Palette.expect_rule_query_le` 和 `Palette.query_bound` 得到

$$
\mathbb E_w|\mathcal Q_w(Y)|\le(1+k/N)^{TN}\le e^{kT}.
$$

两者的查询集均独立于表的具体取值，对固定规则适用于任意两张在查询集上一致的表。查询数上界取随机规则的期望，不能表述为选定规则后对所有输入成立的最坏情形常数。先固定域和匹配参数，常数才与 $M$ 无关。这也不意味着算法高效。

一个真实翻转至多改变本块的表。损失计数 $T_{\rm loss}$ 甚至包括被禁的动作。利用每个动作对状态空间的置换性，`losses_mean` 与 PP 的 [损失引理](/data/projects/ADCP/Pseudo-Proofs/lift.md#lift::lem::loss) 都给出 $\mathbb E_X T_{\rm loss}(X)=q \mathbb E_Y|\mathcal Q(Y)|$。另一个查询项控制掩码影响，代价至多 $b \mathbb E|\mathcal Q(X)|$。

PP 联合平均四个非负误差后固定一组种子。Lean 先由 `Palette.select_history` 选取对整个表分布适用的单一历史，使

$$
\tau n_*-\operatorname{meanFrozen}+2q \operatorname{queryMean}\le\varepsilon n_*.
$$

再用 `pick_inner_seed` 固定各块两套奇偶置换与统一平移。两次查询计费分别控制目的地颜色损失与源点掩码敏感度。PP 的 [升维定理](/data/projects/ADCP/Pseudo-Proofs/lift.md#lift::thm::step) 对 $q'/b'$ 给双侧近似，Lean 的 `StepRates` 只要求 $q'/b'\le q/((1+\beta)b)+\varepsilon$。结合 $u'/b'\ge u/b-\varepsilon$ 与 $(1-\beta^2)q/((1+\beta)b)=u/b$ 已足以推出 `StepResult` 的 $\beta'\le\beta^2+\eta$。

## 全维上界与下界

固定 $m=2^f$ 后，取 $M=2^{d-2f}$ 可得到每一个充分大的指数 $d$，使 $J=2^d$。PP 以不同二进制向量标记坐标，初始 $q_0<2B_0$，故 $\beta_0\le1-a/2$。Lean 的 `Iteration.initialColor` 给不同二元词分配互异的标签，$q_0=2^{B_0}$。对固定 $B_0$ 只需 $\beta_0<r_0<1$。`ready_step` 依据严格余量逐步选取误差，`ready_iterate` 先固定前几步，仅让末步指数变化。PP 的 [稠密长度定理](/data/projects/ADCP/Pseudo-Proofs/iteration.md#iteration::thm::dense) 则先定步数与统一容差。两者都只需对每个固定底数 $B_0$ 得到所有充分大的 $B_0 2^j$。

叠加两个端点方向时，PP 用两个独立平移，Lean 的 `Overlay.color` 共用一个平移，以端点互换对称性求和。奇偶标签区分两类移动。两者均得 $Q=2q$，且

$$
D_{\rm miss}=\operatorname{missing}(C)/3^b\le2(q-u+I),\qquad
\frac{\gamma_{b+d}}{3^{b+d}}\le\frac{1+2D_{\rm miss}/(d+1)}Q .
$$

后式来自后缀二元校验和覆盖及按颜色平均。Lean 的 `repair_count` 先给出 $Q\gamma_{b+d}\le3^{b+d}+\operatorname{missing}(C)\gamma_d$。这里 $D_{\rm miss}$ 是每个前缀平均缺少的颜色数，除以 $Q$ 才是缺色比例。

- PP 取 $\varepsilon=\delta^3$，取有限候选底数，使 $(1-2\delta)n\le b\le(1-\delta)n$。固定 $\delta$ 先送 $n\to\infty$，再送 $\delta\downarrow0$。
- Lean 的 [prefix_lengths](/data/projects/ADCP/Lean/ADCP/Bridge.lean#L16) 选整数 $K_0>0$ 与 $t=2^j$，使 $(K_0+1)t\le n<2(K_0+1)t$。令 $B=\lfloor n/t\rfloor-1$，$b=Bt$，$d=n-b$。则 $K_0\le B\le2K_0+1$，$t\le d<2t$，$K_0d\le2b$，$b\le(2K_0+1)d$。`density_upper_of_prefix` 取 $p=\min(\delta,1)$、$K_0>20/p$、$\varepsilon=p/(100(2K_0+2))$，得所有充分大 $n$ 的归一化密度至多 $1+\delta$。
- 两者都对有限个底数取共同阈值，并留正比例后缀。无需假设二元升维本身给出每个充分大长度。若仅有某条趋于无穷的子序列，或只用一个固定底数，则这一步缺乏依据。

下界也有独立差异。PP 对中点字母数用有界和集中不等式，高度数中心全部闭邻域合计覆盖 $o(3^n)$ 个词。Lean 的 `gamma_lower` 用 $s=2+4n/3$、$w(x)=2s-(\deg x+2)$。平均权重为 $s$，大小 $h$ 的闭邻域权重至多 $h(2s-h)\le s^2$，故每一维都有 $\gamma_n\ge3^n/(2+4n/3)$。

## 核验范围

已在项目的 Lean 目录用 `lake env lean` 检查临时文件。[/tmp/ADCPIndependentProbe.lean](/tmp/ADCPIndependentProbe.lean) 导入 `ADCP.Theorem`，查询三项主定理、`frozen_supply` 和 `Packing.System.small_population` 的公理依赖。[/tmp/ADCPIndependentGraphProbe.lean](/tmp/ADCPIndependentGraphProbe.lean) 额外导入 `ADCP.GraphModel`，直接改写出图版极限和渐近等价。两次均成功，相关声明只列出 `propext`、`Classical.choice`、`Quot.sound`。使用现有编译产物，未重建项目，未运行外部内核检查器。PP 校验器在严格命名空间与密集行检查下通过 9 个模块及 857 个 KaTeX 表达式。格式检查与数学证明审阅应区分。就上述链路，未发现妨碍两者推出同一主定理的缺口，Lean 的成功也不能单独为 PP 特有的泊松树论证背书。

