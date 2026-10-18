# 实际二价标记顶点版本：装配稿数学复核

日期：2026-10-17。审查对象：`marked-vertices/new-baseline.tex`。本报告最终复核的 SHA-256 为 `BD41B2AEF4D769AC979919E27F0F67DFDC31D0AB1A68845B7CE040224AD4BFF6`。

本轮为独立、只读、针对全部改变的证明接口的数学与可读性复核；未修改论文或 Lean。已阅读新 Definition 2.5、size lemma、实际 diagram function 和展开、full contraction 分组、Sections 3–5 的全部对象与公式转换、图总尾界以及 Section 6 主证明，并检查两张更新图及其图注。没有重新认证未改动的全部分析估计、外部文献或 Lean。

## 结论

**新约定下改变的证明链已闭合，未发现尚待修复的数学阻碍。** 实际保留的二价 marked vertices 计入 `E(Γ),V(Γ)`；分析对象另外明确为全部压缩后的 `S`，其 grouped function 是实际 diagram functions 的精确有限和。重构中的 side-pointing、最低度三的计数、固定图极限和主证明均作用于这个 grouped function，没有把旧结果错套给一个新 `Γ` fiber。

审查过程中发现的三个旧记号／旧对象措辞问题已经在最终复核版本中修复，见下表。唯一余下建议是 Figure 6 图注说明“subdivisions of”；它不影响证明或图中数值。

## 证明接口与反例检查

| 接口 | 具体复核 | 结论 |
|---|---|---|
| 新 contraction | 先删树并按 boundary visit 运送 marks，再只压缩未标记度二顶点。不同角中的树轮廓不会混合；支持 marks 的顶点在链压缩时保留。 | 新 `Γ` 确实含实际 marked vertices；marks 在树内、链内或高价顶点均被覆盖。 |
| Definition 2.5 的排除项 | 连通、最低度二且非 cycle 保证至少一个度数至少三的顶点。树与单圈已在 contraction 中先分离。 | 不会把 `h=0` 的全二价 cycle 偷渡进 `h>0` diagram sum。 |
| Degree bounds | 重算 `Σ_{deg≥3}(deg−2)=2h`，以及 `3h+b−E=Σ_{deg≥3}(deg−3)`。一个度二顶点可承载两面 marks，故使用 `b≤s`，没有误用 `b=s`。 | `1≤V−b≤2h`、`h+1≤E−b≤3h` 与等号条件正确。 |
| 实际 diagram function 和 cumulant 展开 | 新 reduction 唯一，纤维互不相交。每次收缩同时删一个顶点和一条边。 | 仍有 `N^{V(Γ)−E(Γ)}=N^{−h}`；树项 `N`、单圈项 `1` 均保持。 |
| `Γ→S` 与 grouped function | 完全压缩直接进行或经过新 reduction 进行，得到同一骨架和相同 side assignment。原始 Wick 图集合因此被新 fibers 互不相交地分解。 | `widehat F` 等于旧侧标记计数，是精确恒等式，不是渐近替代。 |
| 有限性与同链多个 marks | 每个被压缩的度二顶点至少有一个 mark，故至多插入 `s` 个顶点。沿链不同位置的次序保留；同一度二顶点的两个不同 marked corners 只产生一个顶点。 | 每个 `S` 的 refinement 集有限、与 `K` 无关；没有缺少次序、阶乘或对称性因子。 |
| Sections 3–5 的局部公式 | 用的是 `E(S)` 条边、`2E(S)` 个 sides、`Λ_S(n)`、`m_{widehat ζ_r}` 与 retained corners of `S`。这些是在完全压缩后分配原始 corners 的变量。 | side-pointing 精确计算 grouped count；没有声称它计算一个固定新 corner-marked fiber。 |
| 固定图极限定理 | 左侧是 `N^{−h}λ_K^{−p}widehat F_{K,S,widehat ζ}`；三价指示量用 `deg_S`。所有有限临界 corner weights 均在最低度三的 `S` 上使用。 | 避开新 marked-corner 导数临界发散的障碍；未错误声称新 `Γ` 的单独极限。 |
| 图计数和 Uniform Graph Bound | map count 明确只数最低度三的 `S`。证明先把所有实际 `Γ` 的和按 `S` 重分组，再使用 `h+1≤E(S)≤3h`。 | 没有将 `E(Γ)≤3h` 用于实际含二价点的图，也没有遗漏 refinements 的权重。 |
| 大缺陷尾界 | 实际 `Γ` fibers 的总和仍逐个等于具有缺陷 `h` 的连通 Wick 图数；matching identity 依然使用原始 `U` 的顶点数。 | 原 coefficient bound、阈值 `6p` 和尾界极限次序继续适用。 |
| 主定理证明 | 固定 `H` 后按共同的无色 `(S,widehat ζ)` 分组；类有限。固定 grouped limit、连续性、异常项和实际 `Γ` 总尾界给出同一个累积量比较。 | 没有交换未经控制的无限和与极限；moment–cumulant 的有限乘积步骤也保留。 |

对“marks 都在高价顶点”“两个 faces 的 marks 在同一二价顶点”“两个 marks 沿同一压缩链分处不同顶点”“loop 的两个 incidences”“bridge 的两个同面 sides”等边界情况分别检查，均与该分组一致。

## 可重复的差异核对

- 主定理的完整 theorem environment 与 `before-baseline.tex` 逐字相同。
- Sections 3–5 共 107 个 displayed formulas；反向替换 `S→Γ`、`widehat ζ→ζ` 和 grouped-function hat 后，与前一已接受审查的 `proposed-baseline.tex` 全部逐字相同。没有在批量改名中改变指数、常数、归一化或系数抽取。
- 新分析桥梁已经独立按图类集合分解证明，因此上述公式保留不只是文字替换；它们确实计算同一个原始 Wick 图集合。
- 新 `b` 恒等式与 full contraction 中 `E,V` 各减少 `b` 的关系直接重算，未由旧 `E≤3h` 误推。

## 审查发现与处理

| 位置／问题 | 分类与严重度 | 已验证的修复 | 最终状态 |
|---|---|---|---|
| 固定图 theorem 开头仍称 `(S,η)` 为 marked reduced graph，混淆 side data 与新 corner data。 | 对象措辞问题，minor。 | 改为 “Fix fully contracted data `(S,widehat ζ)`”。 | 已修复并复核。 |
| 改名为 `η` 后，与 Riemann boundary cutoff `η` 及 matching 记号冲突。 | 记号问题，minor。 | auxiliary side images 统一为 `widehat ζ`，保留已有 scalar cutoff 和 matchings。 | 已修复并复核。 |
| 重构证明残留 “side `η_r`”；roadmap 仍说 “only trivalent reduced graphs” 并把新 reduction 的 marks 称为 side marks。 | 未定义记号和对象范围问题，minor。 | 残留改为 `widehat ζ_r`；roadmap 明确先保留 marked degree-two vertices，再 full contraction，并把三价结论限定于 fully contracted graphs；Section 2 开头改为保留 marked corners。 | 已修复并复核。 |

没有发现 critical、major 或 moderate 的新增数学问题。

## 图与图注

已直接查看两张最终 PNG 和 TikZ 数据：

- Figure 5 的三阶段计数为 `(V,E)=(18,19),(11,12),(3,4)`；最后保留上方真实二价 marked vertex，`E−V=1`。
- Figure 6 三幅为 `(V,E)=(4,5),(3,4),(4,5)`。分别有两处度二 marked vertices；其中一处承载两个不同面的 opposite marked corners。所有面标记均位于正确角，`s=3` 且 `χ=2`。
- `b=2<s=3` 的图例准确示范了新 lemma，而不是暗中采用 `b=s`。

可选的局部图注修正：开头可写 “Planar marked reduced graphs obtained by subdividing (a) a theta graph; (b) two loops at one vertex; (c) two loops joined by a bridge.” 因为插入 degree-two vertices 后，图中几条闭合曲线是多边组成的 cycles，严格图论意义下不再各是一条 loop edge。“Loops contribute two half-edges” 如保留，宜说明指 fully contracted forms。当前图中的计数和证明不受该措辞影响。

## 证据范围

这是新约定造成的全部改变接口的局部数学闭合复核，辅以精确文本比较和两张图的检查。未重跑论文编译，未运行 Lean，也未把其他代理的构建说成本代理验证。本稿可以使用 grouped route 完成新约定；不能据此另行宣称任意单独新 `Γ` fiber 的极限已证明。
