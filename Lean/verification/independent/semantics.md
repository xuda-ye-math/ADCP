# ADCP 独立语义与信赖边界审阅

> **历史审阅快照**：本文记录项目重组前早期 $P_3$ 版本的独立语义审阅，部分模块路径与行号仅对应当时快照。当前版本请参阅 [Lean README](../../README.md) 与 `verification/logs/final/`。

2026-12-12。工作目录为 `/data/projects/ADCP/Lean`。只以 `import ADCP.Theorem` 为项目入口。未使用外部证明材料，未调用其他代理。

**结论**　所核公开定理确实给出了三点无向路径的 n 重笛卡尔积最小闭邻域覆盖数的两项全列渐近结论。未发现隐藏假设、空蕴涵、错误的图或极限定义、额外公理，亦未发现同名库遮蔽。此次检查以现有 Lean 工具链和所加载的编译产物为基础，信赖边界详见下文。

## 独立形式化检查

测试文件为 `/tmp/adcp-independent-word-test.lean`，日志为 `/tmp/adcp-independent-word-test.log`。以下行号对应这份测试文件。它不导入 `ADCP.GraphModel`、`ADCP.GraphTheorem` 或项目根模块，也没有使用项目中图同构、图支配数、`gamma_spec` 或 `gamma_le` 等桥接引理。

1. 第 29–44 行。顶点为 `Fin n → Fin 3`，共有 3ⁿ 个。证明 `ADCP.Adj x y` 当且仅当存在一个坐标，其两值在 mathlib 的 `SimpleGraph.pathGraph 3` 中相邻，其他坐标逐一相等。mathlib 的 `pathGraph_adj` 要求两个自然数值相差 1，故边只有 0–1 和 1–2，两方向均可，排除环和 0–2。
2. 第 46–75 行。独立定义闭球 B(y) 为所有满足 ∑ᵢ |xᵢ−yᵢ| ≤ 1 的字，使用 `Nat.dist` 计算每个坐标的绝对差。双向证明 `ADCP.Touch x y ↔ x ∈ ball y`。若 x ≠ y，`Finset.sum_le_one_iff` 保证唯一非零差为 1，故不会误纳同时改动多坐标或端点直接互换。x = y 时也覆盖自身。
3. 第 77–122 行。让 S 在所有顶点子集 `Set (V n)` 上变化，以 ⋃_{y∈S} B(y) = 全集和 `S.ncard` 定义可行基数集，令 m(n) 为其 `sInf`。证明它与项目的 `Finset` 覆盖可行基数逐一等价，再用 `Nat.find_spec` 与 `Nat.find_min'` 直接证明 `IsLeast (feasible n) (ADCP.gamma n)`。故最小值确实取到，m(n) = γ(n)，且每一维 m(n) > 0、m(0) = 1。没有依赖空集的下确界约定。
4. 第 124–143 行。把两个公开结论分别转成下列 ε–N 断言。每个式子各自对任意实数 ε > 0 均存在自然数 N，使每个自然数 n ≥ N 都满足该式。

   - |(1 + 4n/3) m(n) / 3ⁿ − 1| < ε
   - |m(n) / (3ⁿ⁺¹ / (4n)) − 1| < ε

   第一式使用 `Metric.tendsto_atTop`。第二式直接从 `ADCP.gamma_p3_asymptotic` 出发，用 `Asymptotics.isEquivalent_iff_tendsto_one` 和最终 n > 0 时比较函数非零的证明。Lean 在 n = 0 时对除零的取值不影响这两项极限。独立断言均由 Lean 验证通过，无警告。

## 公开声明、前提和依赖

- `#print` 与 `pp.all` 确认第一项为 `Filter.Tendsto`，定义域为 `Nat` 并用 `Nat.instPreorder` 上的 `Filter.atTop`，值域为通常实数度量拓扑。乘除和幂底数都为实数，n 和 γ(n) 经自然数嵌入。第二项使用 mathlib 的 `Asymptotics.IsEquivalent`，其定义为差是比较函数的小 o。无稀疏子序列、特殊实例或隐式前提。
- `ADCP.adcp_p3` 的证明项为 `ADCP.adcp_of_frozen ADCP.frozen_supply`。`ADCP.Existence` 提供无前提的 `frozen_supply`。中间归约的条件已被实际传入的证明消去。`adcp_p3_ratio` 由 `ratio_of_adcp adcp_p3` 得到，`gamma_p3_asymptotic` 再由该比值极限得到。源文件 `ADCP/Bridge.lean` 的 `prefix_lengths` 把中间的二进制尺度选择用于所有充分大的 n。
- `#print axioms` 对 `gamma`、`frozen_supply`、三项公开结论及测试中主要断言仅输出 `propext`、`Classical.choice`、`Quot.sound`。
- 另作了独立于导入公理缓存的只读遍历。测试第 196 行起用 `env.checked.get` 读取常量，并递归展开 `ConstantInfo.getUsedConstantsAsSet` 给出的类型、值和相关声明依赖。三项主结论联合可达 **33,779** 个常量，均能解析。只有上列三项公理，未发现 `unsafe` 或 `partial`。这项检查避免只依赖 Lean 4.34.1 的 `#print axioms` 对导入声明使用的预计算结果。
- 测试第 159 行起还枚举了实际导入的 45 个 ADCP 模块、共 1,193 份 `ConstantInfo`（包括编译器生成的辅助声明）。未发现项目公理、`sorry`、`opaque` 或 `unsafe`。有 5 个标记为 `partial` 的 `_unsafe_rec` 辅助实现，分别对应 `ADCP.Packing.target` 以及 `ADCP.Packing.System` 下的 `play`、`picked`、`deps`、`choice`。已核对其名称为 `Compiler.mkUnsafeRecName` 产生的名称，原定义均为安全定义，且上述依赖遍历未触及这五个实现。Lean 编译器生成逻辑可查本地工具链的 `src/lean/Lean/Elab/PreDefinition/Basic.lean` 中的 `addAndCompilePartialRec`。
- 源码检查未发现项目中使用自定义公理、`sorry`、`admit`、`native_decide`、自定义语法、宏、动态加载或修改环境的命令。项目入口的 45 个模块只向外导入 Mathlib 或其子模块。测试文件末尾两个 `run_cmd` 仅用于读取环境和报告异常，在独立数学证明及公理打印之后执行。

## 复现

在已有相应编译产物的工作目录执行以下命令。此次均以退出码 0 完成。项目并行整合时曾短暂缺少 `ADCP/Palette.olean`，该产物恢复后已重新执行完整测试。

```sh
cd /data/projects/ADCP/Lean
lake env lean -v
lake env lean ADCP/Path.lean
lake env lean ADCP/Theorem.lean
lake env lean /tmp/adcp-independent-word-test.lean
```

Lean 为 4.34.1，提交 `5045d0056413266e57c625dcd7c365b10e377c52`。mathlib 的 HEAD 为 `d13f23b723b8a846827a245b89c10fc7d3f11612`，本地标签 `v4.34.1`。清单内 9 个包的 HEAD 与各自的锁定提交一致，Git 未报告工作树改动、未追踪文件或跳过检查的索引条目。`LEAN_PATH` 下各实际存在的 .olean 文件没有重复的相对路径。关键声明来源也由测试日志列出，例如 `SimpleGraph.pathGraph` 来自 `Mathlib.Combinatorics.SimpleGraph.Hasse`，`Asymptotics.IsEquivalent` 来自 `Mathlib.Analysis.Asymptotics.AsymptoticEquivalent`。

```sh
lake env python3 - <<'PY'
from pathlib import Path
import json, os, subprocess
for pkg in json.loads(Path("lake-manifest.json").read_text())["packages"]:
    root = Path(".lake/packages") / pkg["name"]
    def git(*args):
        return subprocess.check_output(["git", "-C", str(root), *args], text=True).strip()
    assert git("rev-parse", "HEAD") == pkg["rev"], root
    assert not git("status", "--porcelain=v1", "--untracked-files=all"), root
    assert all(line.startswith("H ") for line in git("ls-files", "-v").splitlines()), root
seen = {}
for root in map(Path, os.environ["LEAN_PATH"].split(os.pathsep)):
    for path in root.rglob("*.olean"):
        rel = path.relative_to(root)
        assert rel not in seen, (seen.get(rel), path)
        seen[rel] = path
PY
```

检查时的 SHA-256 如下。

```text
654f81d40c18b201219dd95adb27abe63ecd46f27584ab7ae2c90381f1f31abe  ADCP/Path.lean
91d4da1567fe96bb986b684c4cbd1b36248dbc666b2b16aa7f0911ca4c1eac28  ADCP/Theorem.lean
343b1219a54d429fbe3dbace2409e26fd62e5cf67af56196788cb638d478b2ca  /tmp/adcp-independent-word-test.lean
98b8f5159aa2c72096e150176c0ba48d522cbbdca2502f4c7b425b1ac9705a92  /tmp/adcp-independent-word-test.log
```

## 检查边界

本审阅独立证明了数学对象和极限量词的对应关系，极限本身调用已导入的项目定理。检查没有重新推导整个组合构造，也没有清库、重建全库、调用 leanchecker 或逐项重放所有导入证明。依赖遍历可核对所加载证明项引用了哪些声明，不能独自证明所有编译产物对应源码或工具链二进制未被篡改。Git 检查仅就本地仓库、清单及工作树而言，未向上游验证签名。未对另行整合的根模块作独立认证。没有修改项目文件或包目录。
