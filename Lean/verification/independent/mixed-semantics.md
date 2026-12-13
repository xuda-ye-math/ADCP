# Mixed 公开定理的数学语义审核

**结论**　没有发现所核公开定理把支配问题换成较弱问题、漏掉孤立点、遗漏极值可行对象或依靠空可行集成立。几个容易误读的地方是均值必须可实现、极值近似采用相对误差、单个乘积序列的 surplus 等价判据有对数差的适用条件，以及混合 Hamming 的坐标小量条件只作充分条件。

审核根据只读快照 /tmp/adcp-split-wGlInP 中的 Lean 源码和顶层说明进行。以下行号均指该快照。测试文件 /tmp/ADCPMixedProbe.lean 仅导入 Mixed，在 /data/projects/ADCP/Lean 的已有编译环境中运行。审核覆盖定义、定理接口、关键证明连接和公理依赖，不涉及源码外的文献表述，也没有重建全部依赖。

## 1. 词、图和支配数

- Mixed/Basic.lean 16–46 的 Factor 只要求非空有限顶点型和 SimpleGraph。各坐标可用不同顶点类型、不同基数和不同图，重复因子也允许。连通性、正最小度、正平均度、正则性均未要求。无边图、单点图、部分孤立的图都符合。顶点型与积的索引型限 Lean 的 Type 0，所有通常意义的有限对象都有这种表示。空顶点图不在范围内，其密度的分母本来也会为零。
- bundle 的词是依赖函数。相邻要求某坐标上的两个字母相邻且其余坐标相同。简单图无环保证恰好一处不同。chain 以单顶点无边图为空积，递归取 Mathlib 笛卡尔图积。Mixed/Product.lean 49–84 用同构把任意有限族与保留重数的列表对接。空索引族的积有一个顶点。有限索引的可判等实例可用经典逻辑取得，独立测试的 Row 中不需要该字段。
- ADCP/GraphModel.lean 106–136 的 IsDominatingSet 是所选点的**闭**邻域之并覆盖全图。dominationNumber 是所有此类集合基数的自然数下确界。全体顶点给出可行集，dominationNumber_spec、dominationNumber_le 分别证明达到与最小性。孤立点只能自身覆盖。独立测试另以“集合外的每个词都有集合内的邻居”为定义，枚举所有覆盖集合并取有限最小值，再证明相邻、支配及最小值逐一等价（测试 36–58、114–143）。

## 2. 归一化、总平均度、因子二阶矩

记 $N_i=|V_i|>0$，$d_i(x)=|N_{G_i}(x)|$，$\gamma$ 为积图支配数。源码对应

$$
\mu=\sum_i\frac{2|E_i|}{N_i},\qquad
Q=\sum_i \frac{\sum_{x\in V_i}d_i(x)^2}{N_i},\qquad
\rho=\frac{(1+\mu)\gamma}{\prod_iN_i}.
$$

Mixed/Basic.lean 49–59、Mixed/Moments.lean 26–35、83–120、150–160 和 ADCP/GraphTheorem.lean 19–30 证明积的均值是各均值之和，energy 则先在每个因子内部取度数平方的均值，再求和。积图度的二阶矩还含交叉项。例如两个 $K_2$ 的 $Q=2$，积图每点度数为 2，积图二阶矩为 4。独立测试 61–69、81–90、145–176 从边数、邻集基数及全词集基数出发证明相应等式。所有度为零时 $\mu=Q=0$，积图无边，$\gamma=\prod_iN_i$，故 $\rho=1$。

Mixed/Limit.lean 89–119 的 uniform_mixed_density 量词是对每个实数 $D\ge1$ 和 $\varepsilon>0$，存在只依赖二者的 $M>0$，随后对所有有限索引、因子族，若各因子逐点度数不超过 $D$ 且 $\mu\ge M$，则 $|\rho-1|<\varepsilon$。没有对行的维数、因子顶点数或个别平均度的下界。仅让维数增长无法确保 $\mu$ 增长，例如可以不断追加无边图。固定图情形在 Mixed/Fixed.lean 20–56 分开处理零均值和正均值，fixed_power 覆盖全部非空有限图，只有以边数作分母的 fixed_asymptotic 要求正边数。Mixed/Grid.lean 28–72 要求每一边长至少 2，故总均值至少是维数，维数阈值可统一。

## 3. 上下极值与量词

Mixed/Extrema.lean 18–32 用 $C(\mu,D)$ 和 $B(\mu,R)$ 所对应的 capRange、momentRange 表示全部有限因子列表可取的密度。二者都要求总均值**精确等于** $\mu$。前者要求每个因子的每个顶点度数不超过 $D$，后者要求 $Q\le R\mu$。预算是上界，允许未用尽。没有固定因子个数或预先限定构造类型。测试 216–253、280–297 从列表回到任意变字母词模型，双向证明两个可取值集合相等。

- **非空性**　Mixed/Interface.lean 11–12 的 RationalRate 恰指非负有理数，包括零且无分母上限。每个有限积的平均度必为这个形式。Mixed/Clique.lean 23–51 以含孤立点的匹配因子实现任意这样的总均值，Mixed/Rounding.lean 71–77 推出 $D,R\ge1$ 时两类均非空。测试 299–311 证明两类分别非空的充要条件。Mixed/Extrema.lean 45–64 给出包含关系和有界性，密度在 $[0,1+\mu]$。实数上、下确界运算在这里有通常的数学含义。若把均值随意改为无理数，取值集将变空。
- **上确界**　令 $U(\mu,R)=1+(1+\mu)e^{-\mu/R}$。Mixed/Upper.lean 47–66 对任意 $\varepsilon>0$ 先选 $T$，随后对一切非负有理 $\mu\ge T$ 和实数 $R\ge1$ 同时得到
  $$
  (1-\varepsilon)U(\mu,R)\le\sup C(\mu,\lfloor R\rfloor)
  \le\sup B(\mu,R)\le(1+\varepsilon)U(\mu,R).
  $$
  moment_supremum 与 cap_supremum 在均值趋向正无穷、最终为非负有理数、参数最终至少为 1 时给出比值趋于 1。cap_supremum 使用自然数上限。上确界下侧用稀疏团和孤立点构造逼近（Mixed/Clique.lean 65–80）。
- **下确界**　令 $F(s)=1-s/4$（$0\le s\le2$），$F(s)=1/s$（$s>2$）。Mixed/Infimum.lean 14–39 给出 $\inf B(\mu,1+s)/F(s)\to1$。同一均值阈值适用于所有实数 $s\ge0$，允许 $s$ 无界，$s=2$ 两支相同。$s$ 是相对超额预算，$R=1+s$。Mixed/Star.lean 88–114、Mixed/StarCover.lean 用星图与匹配因子逼近下确界。这里的下确界结论只针对二阶矩类。两种包络都控制相对误差，不保证对每一固定参数有达到极值的有限图。
- **一致阈值**　Mixed/Threshold.lean 20–21、82–116 和 Mixed/Infimum.lean 62–100 的 UniformLimit 展开为对每个 $\varepsilon>0$，存在行号 $N$，使每个 $n\ge N$ 的每个可行积都满足 $|\rho-1|<\varepsilon$。固定行中不同的图共同使用这个 $N$。在上述均值、可行性和参数条件下，整数度上限类当且仅当 $\mu_n/D_n-\log(1+\mu_n)\to+\infty$，矩预算类当且仅当 $s_n\to0$。两者是整类的一致性，不能把必要性直接加在某个单独序列上。测试 313–326、335–366 以原始词、逐行量词重述并证得这些公式。原定理允许一般滤子，底滤子上的最终性形式上平凡，但可取自然数 atTop，测试已在该非平凡情形实际实例化。

## 4. Hamming 与单序列判据

Mixed/Hamming.lean 18–48 中同字母表结论先定维数阈值，再对所有整数 $q\ge2$，故 $q$ 可随 $n$ 任意变化。归一化为 $(1+n(q-1))\gamma/q^n$。52–121 的混合模型允许每个 $q_i\ge1$，恰好一个字母不同即相邻。令 $t=\sum_i(q_i-1)$。对每个精度，存在统一的 $K\ge1$，若所有 $K(q_i-1)\le t$ 则密度在指定误差内。相应序列结论要求 $\max_i(q_i-1)/t\to0$。空索引或全单点时 $t=0$，Lean 中 $0/0=0$，积为单点且密度恰好为 1。坐标小量条件是充分条件，单个完全图也恒有密度 1。测试 368–388 直接对接唯一变位和独立最小支配数。

Mixed/SurplusDef.lean 17–46 及 Mixed/Criterion.lean 73–102 对单个序列令

$$
H_n(r)=\sum_i\max_{S\subseteq V_{n,i}}
\frac{\left|\{x:\exists y\in S,\,y\sim x\}\right|-r|S|}{|V_{n,i}|}.
$$

逐坐标取最大值后求和。邻域是各中心**开**邻域的并，允许相邻的两个中心互相进入邻域，既没有自动加上中心集，也没有删去中心集。取 $S=\varnothing$ 可保证各项非负。测试 25–31、92–106 以任意 Set 和实数上确界重建公式，通过最大值见证和逐集合上界证明相等。

surplus_criterion_energy 的前提是 $\mu_n\to+\infty$ 和 $\mu_n^2/Q_n-\log(1+\mu_n)\to+\infty$。此时
$$
\rho_n\to1\quad\Longleftrightarrow\quad
\forall\,\delta>0,\quad H_n((1+\delta)(1+\mu_n))\to0 .
$$
这里每个 $\delta$ 是固定实数，不能直接改成只检验一个 $\delta$ 或允许随 $n$ 变化的任意正数列。没有因子阶数或最大度的额外上界。因 $d^2\ge d$，有 $Q\ge\mu$。若 $\mu>0$ 则分母为正，且对数差至多为 $\mu$。在 $\mu=0$ 时按 Lean 的除法约定该差也为零。因此前一个发散前提可由后一个推出。测试 255–278 的 gap_alone 形式化证明了这个简化。无须据此修改原陈述。

**非真空性手算**　$n$ 个 $K_2$ 外加一个非空无边因子时，$\mu=Q=n$，对数差发散，阈值价格下全部超额为零。反向例子取 $n$ 个 $K_2$ 再乘一个有 $2n$ 片叶子的星图。此时 $\mu=n+4n/(2n+1)$，$Q=3n$，对数差仍趋于正无穷。取 $\delta=1/2$，只选星图中心给出的超额下界趋于 $1/4$。所有星图字母为中心的词已支配全积，故 $\rho\le(1+\mu)/(2n+1)$。右端趋于 $1/2$，排除密度趋于 1。两例表明同一判据适用区间内，左右两边既可同时成立，也可同时不成立。这两例供数学核对，未另行形式化。

## 5. 测试复核

在 /data/projects/ADCP/Lean 执行

~~~sh
lake env lean -DwarningAsError=true /tmp/ADCPMixedProbe.lean
~~~

Lean 4.34.1 退出码为 0。唯一 import 为 Mixed。测试 189–209 的 uniform_words 与 criterion_words 的结论与假设均使用 15–77 的独立定义。共 22 项 #print axioms（含主要原定理和测试结论）均只列出 propext、Classical.choice、Quot.sound，没有附加公理、占位证明或原生求值。测试验证的是公开定理与独立定义间的语义连接，所用极限结论来自已导入的定理。
