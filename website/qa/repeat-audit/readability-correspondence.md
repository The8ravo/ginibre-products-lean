# 新版 TeX 与 Lean：独立对应关系及可读性复核

审查基线：Git `ee937ec187a9c8f5fb967ad5d07d11c5290fb714`；`website/scripts/manuscript-baseline.tex` SHA-256 `55efb77a1562327078c2fad2a3ccd5e3cd84ac0da55973138e6cc72c0bae37ee`。逐一读取 36 个编号 statement、`lean_anchors.json` / `navigation_links.json` 的对应说明和实际 Lean 源文件签名；关键归一化、重建计数、主定理处进一步展开定义并追查桥接。本角色独立检查表述和对应关系，不以有锚点或通过编译来认证数学正确性；未编辑生产文件、未运行全量构建。逐项原始证据见同目录 `correspondence-evidence.md`。

结论：本次对应审查没有确认主定理的假设、窗口量词、归一化或结论发生缩弱。确认两项网站注释的编辑错误，均不改变数学 statement。必须保留已有的组合对应边界说明；特别不能把第 4 节的分量定理或含保留顶点 corner 的边级定理说成纸面裸矩阵、裸边函数的一模一样的 Lean 声明。

## 36 个编号 statement 对应台账

“组合”表示需展开定义、重排有限积/和，或组合列出的实际桥接定理；不表示已经对整份论文进行了数学闭合证明。

| TeX | 实际 Lean 入口及审查结果 |
|---|---|
| Thm 1.1 主定理 | `Main/Theorem.mainTheorem`, `mainSupremum`。展开 `MainTheoremStatement`, `WishartComparisonUniform`, `powerWindow`, `sublinearFactors`, `mixedTraceMoment` 与 TeX 一致；有限 sup 等价由 `mainTheoremStatement_iff_mainSupremumStatement` 给出。 |
| Def 2.1 colored ribbon graph | `FlagMap`, `traceFiniteOrientedRibbon`, `traceVertexLevel` 是带 twist 的有限组合表示；不是任意拓扑嵌入的分类等价定理，注释已明确。 |
| Def 2.2 sides / corners / marks | 独立的 halfedge/side/face/corner 商关系、`tracePeakMark` 及 `tracePeakFaceFiberEquiv` 保留重复边界访问；不是把 corner 等同顶点。 |
| Prop 2.3 Wick expansion | `mixedTraceMoment_eq_compatible_quotient_sum`, `jointCumulant_eq_connected_graph_defect_sum`, `traceGraph_dimensionWeight_eq_zpow`。Lean 使用谱归一化 trace，恢复正的 lambda 因子得到纸面未归一化形式，注释没有隐藏该转换。 |
| Def 2.4 Okounkov contraction | `TraceCorePruning.extract`, `LocalSuppressionData`, `suppress`, `RibbonSuppressionTransport`, `assignedReducedSide` 是构造和标记传送。定义锚点不单独证明所有删除次序的独立性；已有注释正确限界。 |
| Def 2.5 reduced / marked graphs | `MarkedMap`, `Classes`, `TraceReducedCore`, `markedSide`, `exists_standardMarkedClass`；实际 isomorphism 商、face 标记和图大小参数都保留，未用任意多出的展示坐标取代图类。 |
| Lem 2.6 size bound | `ReducedDegreeData` 的五个不等式/等式定理逐项覆盖；非空条件在下界中显式出现，与纸面 reduced graph 非空一致。 |
| Def 2.7 graph counts | `connectedGraphDefectCount` 为原始 connected matching 数；`Fibre` 的 `Nat.card` 为固定 marked class 数。不是把分析近似值当原始计数。注释有旧 S 记号，见 R2。 |
| Prop 2.8 defect expansion | `jointCumulant_eq_grouped_graph_defect_sum`、tree/cycle 分解、`connectedGraphDefectCount_eq_sum_classFibres`。有限 defect image 与纸面有限支撑的整数和相配；异常项和正 defect 分组分别有入口。 |
| Lem 3.1 tree series | `contourSeries_equation`, phase-independent count, `contourRootEquiv`, `contourCount_closed`, series uniqueness。组合覆盖相位独立、方程、唯一性、闭式系数。 |
| Def 3.2 corner passages | `Passage` 加 `Admissible` 和实际 level/sign 判别；不是仅把枚举三种标签当几何三元组证明。 |
| Lem 3.3 corner factors | 三个 `sideFactor_*` 加 `natCard_cornerContourAtPeaks`；上转的额外 z 与 color-K corner 的计数约定一致。 |
| Lem 3.4 fixed chain piece | `pieceFactor_eq_counts`, `pieceFactor_eq_sidePieceFactors`, `cast_natCard_actualCornerForests_list`。端点是否归该 piece 必须由 corner list 固定，说明保留此条件。 |
| Def 3.5 blocks | `LiteralBlockUpper`, `blockCorners`, `literalBlockKernel` 明确省去两端 lower corner；没有把两端重复计入。 |
| Lem 3.6 block series | `block_factor`, `literalBlockKernel_eq_chainBlockMatrix`。实际 lower color i 转 Lean Fin 值 K-i-1；指数 K+j-i-k-1 与桥接一致。 |
| Def 3.7 chain matrix | `literalLowerTurn_eq_chainTurningMatrix`, `matrixFormalBlockChain`, `LiteralMiddleChain`。joining turn 属中间，两个 exterior turn 不属中间。 |
| Lem 3.8 geometric identity | `sum_middleChoices_pieceFactor`, `bivariateCoeff_prefix_fussChain`, `matrixFormalBlockChain_eq_mul_inverse`, finite coefficient cutoff。枚举与几何级数是独立组件，注释没有把一般有理式当计数证明。 |
| Def 3.9 edge decoration | `MixedEdgeData`, `endpointWordsDataEquiv`, `LiteralEndColors`。direct / exterior-middle carrier 相配；strip/face 数据由固定图保留，非额外标量。 |
| Lem 3.10 edge series | 两种 end-factor 定理及 arbitrary-prefix forest counting 定理可取 end-only lists。专用 literal-edge 数据还吸收 retained corners，不能直接叫纸面 G；已有注释明确。 |
| Def 3.11 compatible decorations | `MixedGraphDecoration`, `MixedGraphEdgeData`, `FaceCompatibleCornerOwnership`。共同顶点颜色、first signs、face-preserving ownership 保留；loop 两个 incidence 分开。 |
| Lem 3.12 graph series | `graphLiteralFullEdgeSeries`, per-edge forest count, `cast_natCard_assembledForests`。Lean 将 retained corner 放入其唯一所属 edge prefix，TeX 将其单列成积；是有限积重组，不是两个不同归一化。无单独字面 H_delta 定理，注释正确。 |
| Prop 3.13 reconstruction | 原始 `Fibre ≃ PresentedMatching ≃ PacketAt` 的两个等价，packet 原始 cardinality 等式及 `literalUnsplitGraphCount`。不是只挂一个已归一化 sector 的 tautology；实际 count supplier 在 `ActualPositiveCounts.positiveDefectCounts` 中无剩余 count premise。 |
| Prop 4.1 bare chain coefficients | 正 split、裸 regular bound、multiplier mass/bound、general convolution/error 和 raw shifted-weight conversion 组合。没有单个完整 wrapper；原 lower colors i,j 对应一基 distance K-i,K-j，公式系数中的 tau 和 (K+1) 因子转换在说明中保留。 |
| Prop 4.2 matrix entry / determinant | `bivariateFussChain_entry` 是形式 divided difference；`chainResolvent_det_difference` 是交叉相乘 determinant 恒等式，非在 f=g 后非法除以零。数值解析连续性不是该签名的结论，说明已有此限界。 |
| Lem 4.3 positive split | exact split、三种 nonnegative theorem、actual weighted critical masses 和 endpoint bounds 分开提供。有限 critical mass 只属于 multiplier 和 regular part，非完整 singular kernel。 |
| Lem 4.4 decorated coefficients | arbitrary-prefix counting 加 finite Fuss power/tail、裸 regular bound、general singular convolution 组合。end-only G 与含 retained corners 的专用边 series 不同；说明明确。并未把 full G 相对近似或 full G 的有限 critical mass 写成结论。 |
| Lem 5.1 decoration sum | `leadingGraphMass_eq_retainedGraphMass`, `leadingGraphMass_trivalent` 与实际 coefficient envelope。trivalent 旋转假设由实际 reduced presentation 提供，不是主定理新增假设。 |
| Def 5.2 integral | `graphIntegral` 用每 face 的自由坐标，`simplexChartLinear_abs_det`, `measurePreserving_simplexChartSwap` 支持更换被消去坐标，未遗漏欧式表面积因子。 |
| Lem 5.3 moving side sum | `side_sum_limit`, positive-orthant continuity, integrability。Lean 的 a 是任意趋无穷实数尺度，故对 a_N 更强；统一阈值先于 n 量词。 |
| Thm 5.4 fixed graph limit | trivalent / strict-deficit 两定理加 exact raw-count/spectral-normalization 桥接。对应说明的“Proposition 3.2”错误，见 R1。 |
| Prop 5.5 one-graph bound | `literalMarkedGraphSector_le_oneGraph` 保留 k=|E|-|J| 的分母及 growing edge constant；已含 rho^p，无须再乘一次。 |
| Thm 5.6 uniform graph bound | `eventuallyModerateDominated_of_counts` 与实际 count supplier、unconditional high tail、`uniformImageTails_of_counts` 组合；h>H 与 h>=H 的 cutoff 转换需 H-1，说明保留。 |
| Prop 6.1 one face | 实际 tree/cycle counts、闭系数、n=1 单独为零及 uniform window limits 分开提供。纸面证明的 Berry–Esseen rate 不在 formal scope，见 N1。 |
| Prop 6.2 two faces | 实际 count 含 real factor 2，closed form 与 relative error 定理分别提供；uniform error 为 1/(3n1)+1/(3n2)+1/(9n1n2)，足以支持纸面 O 项。 |
| Lem A.1 coefficients | uniform_fuss_power_estimates、B closed formula、explicit relative error 合并；nu=0 及 m>=1 的不同适用范围没有混用。 |
| Lem B.1 convolution | `side_convolution_estimate` 是纸面 ordered tuple sum；`nat_mul_mixedFaceConvolution_le` 为内部卷积表示。绝对常数可取 1024，允许零 singular / regular sides。 |

## 需修复的编辑问题（非数学 statement 缩弱）

### R1：固定图极限注释引用旧编号

- 位置：`website/scripts/lean_anchors.json:345`，`literalFullGraphSector_trivalent_limit.statementNotes.fixed-diagram-limit`。
- 原文：`Proposition 3.2 supplies its identification with original reconstructed gluings`。
- 事实：新版 3.2 是 Corner passages 的 definition；重建是 Proposition 3.13。
- 拟替换：`The reconstruction formula (exact-reconstruction) identifies this array with original reconstructed gluings; the formal hypotheses retain the graph degrees, rotations and face incidence.`
- 原因：用稳定 label 描述比下一次又随编号失效更稳妥；若保留数字则改为 `Proposition 3.13`。只影响读者查证路径，相关等价和计数定理确实存在。

### R2：graph-count 注释仍用旧的 S

- 位置：同文件第 536、1577、1579、4411、4416、4426、4431、4441、4446 行，共 9 处 `mathfrak F_{K,S,zeta}(n)`。
- 对应记录及字段：`Fibre.statementNotes.marked-reduction-fibre-definition`；`connectedGraphDefectCount`、`Matching`、`ClassIndex`、`classIndex` 各自的 `note` 和同名 `statementNotes`。
- 拟替换：全部改为 `mathfrak F_{K,Gamma,zeta}(n)`，和该项目现有 plain-text 数学注释写法一致。
- 不应改的 S：`navigation_links.json` 中 `SideIncidence` 的 Lean binder `S`，及 `graphIntegral d S x` 中真正 Lean 参数 S。它们不是旧的论文图记号。
- 其他硬编码编号已核查：Proposition 4.1、Proposition 6.2、Section 6 与当前内容一致；LZ25 Definition 2.1 是外部引用，不属于本角色重新核验的新版编号。未发现第三种陈旧数学记号/章节号。

## 应明确保留的 formal-scope 边界

N1. TeX 第 1419–1424 行的一脸 cycle 证明写出 uniform `O(n^{-1/2})` Berry–Esseen rate。实际 `uniform_cycle_binomial_half : UniformCycleBinomialHalf` 给 factor-uniform 的定性收敛，采用 central paired atoms 与 radius argument；没有该速率的签名。`navigation_links.json.unlinkedResearchItems.one-face-cycle-berry-esseen-rate` 已明确排除精确对应。这是论文证明路线/强度相对于该 Lean 辅助声明的差别，不是 Prop 6.1 的 asymptotic statement 不一致；其所需 uniform quarter limit 已有闭合入口。不要声称论文每个证明内 display 都已逐字形式化，也无需为主定理添加更强 rate。

N2. 图的 surface embedding / formal flags、pruning 所有次序独立性、数值解析的 diagonal continuity、multivariate H_delta 以及 Prop 4.1 / Lem 4.4 的 end-only 包装均不是单个完全同型签名。现有映射大多诚实使用 Definition / Component / COMPOSED；本次实际追查了 raw count 等价、corner ownership 与 normalized sector 的桥接，不应将“没有单独包装”直接写成数学错误，也不应将网页的覆盖计数当作这些转换已被单一 Lean theorem 认证。

## 可精简候选与不宜删除的入口

1. 明确冗余候选：`GinibreProducts/Ribbon/TracePositivePacketEquiv.lean:167` 的 `natCard_presentedMatching_eq_packetAt`，只是 `Nat.card_congr (presentedMatchingEquivPacketAt ...)`。`rg` 在 Lean/Audit 中仅找到定义处；实际 `ActualPositiveCounts.positiveDefectCounts` 已直接使用等价与 `Nat.card_congr`。可以删除该别名，同时删除其独立锚点记录；保留同一 proposition 已有的 `presentedMatchingEquivPacketAt` 入口即可。数学内容、主定理 count supplier 都不减少。
2. `rho_shifted_FussK_coefficient_bound_succWeight`（`FussBounds.lean:320`）同样无 Lean 调用，私有 `fuss_sideWeight_le_succ` 仅服务该 wrapper。它是 A.1 的直接纸面 coefficient-index 对应，若删除需要把 anchor 改指已有 generic estimate 并写明 shift conversion。收益小于丢失的可直接查验性，建议保留；不能把无调用等同没有用途。
3. `side_convolution_estimate` 也是内部定理的短 wrapper，但它恰好把 internal convolution 变成论文 ordered side sum；保留有助审查。`oneFaceCycleCoefficient_one` 带 `[simp]`，不能凭没有显式名字调用删除。
4. 不建议将 Lean 内部 `psi`、endpoint/mass 定义一律按 TeX 是否保留符号来删。它们分离 finite multiplier 与 singular kernel、raw count 与 normalized sector，具有反复使用的语义角色；删掉可能反而重新隐藏归一化边界。

最终复核：R1/R2 均回查了实际 JSON 和当前编号；Gamma / Upsilon 的通用符号匹配为空，避免把附录 gamma function 误链为图；主定理自然数 floor 与整数 floor 的转换有 `matchedPower_eq_int_floor`，floor 后正性有 `matchedPower_pos`；空 power window 的零约定不影响最终极限。没有把编译记录或映射 notes 当作主定理/关键引理的数学证明。
