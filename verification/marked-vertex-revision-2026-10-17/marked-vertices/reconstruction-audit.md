# 实际保留二价标记顶点：重构公式与压缩恒等式

日期：2026-10-17。审查为只读推导，未修改论文或 Lean。以下是用户选择新约定后的数学论证，取代旧审计中“marks 不属于顶点集”的前提。

## 结论

新 fiber 的精确重构可以建立：**只对指定 marked corner 的局部 corner factor 作 `z∂z`，去掉原有的 side-pointing 因子 `m_ζ`**。原有树、块、端链和 edge series 均可继续使用，但 retained vertex 现在允许度二。

随后把所有保留的二价顶点也压缩，可严格证明：旧的一个 marked-side fiber 是有限个新的 marked-corner fibers 的互不相交并。该恒等式允许按旧压缩骨架转移总和的极限和尾界。

不能把旧的单图极限定理直接改名后套给一个新 fiber。新的 pointed corner factor 在临界点发散，旧证明中“retained-corner 因子具有有限临界值，归一化后总质量为一”的步骤不再适用。现有 Lean 源码也没有因此证明新对象的这些陈述。

## 1. 必须固定的对象和约定

本节只处理 `h>0` 的非树、非单圈部分。树和单圈仍按原来的异常项单独计数。

对原始带面标记的连通 Wick 图 `U`：

1. 删除所有附着树，将树中每个原始面标记携到其根部的那个 **corner / boundary visit**。
2. 仅压缩不承载任何标记的度二顶点；承载标记的度二顶点真实保留，计入 `V` 和 `E`。
3. 忘记颜色、树和链内部数据，保留嵌入、twists、面标签、面方向，以及每面一个指定 corner `c_r`。

所得新图记为 `(Γ,c)`。它必须满足：

- 图连通，至少有一个度数至少三的顶点；
- 每个顶点的度至少二；
- 每个度二顶点至少承载一个 `c_r`；
- `c_r` 是面 `r` 的一次边界访问，不是仅指一个未指定访问的顶点。

不同面的标记可以在同一度二顶点的两个不同 corners；只保留一个顶点。因为每面只有一个标记，不同标记不可能占同一个 corner。设 `b` 是保留的度二顶点个数，则 `b≤s`，而非必然 `b=s`。

定义新的 diagram function

\[
\widehat{\mathfrak F}_{K,\Gamma,c}(n)
=\#\{U\in\mathscr R_K^{\mathrm{conn}}(n):\widehat\rho(U)\cong(\Gamma,c)\}.
\]

这里的帽子只用于本审计区分新旧对象，正文可另行统一记号。

## 2. 一个 marked corner 的正确局部因子

固定新图 `Γ` 的代表和 compatible decoration `δ`。保留 Section 3 的颜色兼容条件、每条边的非空链和 `G_{δ_e}(u,v)`；它们只依赖链端与角的局部数据，不要求链端度数至少三。每个 retained corner `a` 的未标记因子仍为

\[
C_{\delta,a}(z)=z^{t_a}F_K(z)^{d_a},
\]

其中 corner table 给出：monotone 为 `(t,d)=(0,1)`，lower turn 为 `(0,i+1)`，upper turn 为 `(1,K-i+1)`。

令 `q` 是一次给定局部恢复中 color-`K` corners 的个数。该局部因子中所有这些 corners 在删树后都落到同一个 retained corner `a`。因此当 `a` 是指定的 `c_r` 时，它有且仅有 `q` 种原始标记选择，生成函数为

\[
\Theta C_{\delta,a}(z)
: =z\frac{d}{dz}C_{\delta,a}(z)
=t_a z^{t_a}F_K(z)^{d_a}
 +d_a z^{t_a+1}F_K(z)^{d_a-1}F'_K(z).
\]

这个公式包括 upper turn 的原有 color-`K` corner。特别是当 retained vertex 的颜色就是 `K` 时，`C=zF_K(z)`，所以

\[
\Theta C=zF_K(z)+z^2F'_K(z).
\]

第一项选择原来就存在的 corner；第二项选择恢复树中的其他 color-`K` corner。省去第一项会漏计。

在 intermediate-color upper turn 中，`z` 来自通往 `K` 的树路径；该路径也随删树一起归入根 corner，故同一导数公式适用。monotone 与 lower turn 中原有位置不是 color `K`，其标记必须来自恢复树，正由 `zC′` 计数。

## 3. 新 fiber 的精确系数公式

把每个 retained corner `a` 配给其面方向上紧随的 side `σ(a)`。这只是分配计数变量，并不把新标记从 corner 改成 side。为各 side 保留独立变量 `z_σ`，即使两个 sides 属于同一个面。

令 `M={c_1,…,c_s}`，定义

\[
\widehat H_{\delta,c}(\mathbf z)
=\prod_{a\notin M}C_{\delta,a}(z_{\sigma(a)})
 \prod_{r=1}^s
   (\Theta C_{\delta,c_r})(z_{\sigma(c_r)})
 \prod_{e\in E(\Gamma)}
   G_{\delta_e}(z_e^u,z_e^v).
\]

导数只作用于单个指定的 corner factor，**不作用于整个 side 或整个乘积**。使用原来的 face-total lattice `Λ_Γ(n)`，新公式为

\[
\boxed{
\widehat{\mathfrak F}_{K,\Gamma,c}(n)
=\sum_{\delta\in\operatorname{Dec}_K(\Gamma)}
  \sum_{m\in\Lambda_\Gamma(n)}
       [\mathbf z^m]\widehat H_{\delta,c}(\mathbf z).
}
\]

右侧没有 `∏_r m_{ζ_r}`。

### 双向计数证明

正向恢复：选择每条新边的完整非空链及其内部未标记 corner restorations，随后恢复所有 retained corners。只有指定的 `c_r` 因子带一个原始 color-`K` 标记，其余位置不选标记。兼容数据确定粘合、颜色、twists 和面方向；每面选出的 color-`K` corner 又唯一确定原始 trace polygon 的起点与全部边标签。

删树后，每个选中的原始标记都落在指定 `c_r`。新边的所有内部度二顶点均不承载标记，所以全部压缩；每个新图中的度二顶点至少有一个被标记的 corner，所以全部保留。故所得图的新 reduction 恰好是 `(Γ,c)`。

反向恢复：从 fiber 中的 `U` 删树并只压缩未标记度二顶点。新边的链、局部颜色、端链和 blocks 的切分由原有 Section 3 的规则唯一恢复。原始标记只能位于该 `c_r` 的局部 corner restoration 中；若它位于其他根 corner 或新边内部顶点处，删树后的标记位置就会不同。于是每个标记正好对应一个 `ΘC` 所计入的选择。两种构造互逆。

一个 oriented marked corner 固定其前后边界 incidences；局部循环序和边识别沿连通图传播，因此新 marked graph 也无非平凡自同构。不需要 symmetry divisor、`b!` 或链长因子。

固定 `K,n,Γ` 时，decorations、`Λ_Γ(n)` 及每个系数对应的 choices 均有限。形式导数不会破坏逐系数有限性。

### 为什么旧的 side-pointing 不能用于新 fiber

旧 `m_ζ` 计入该整条 side 的全部 color-`K` corners，其中包括新边内部链顶点的 corners。若把原始标记选在这些位置，删树后该内部度二顶点就必须保留，所得新图比固定 `Γ` 多一个 marked vertex。因此旧公式计的是多个新 fibers 的和，不是一个新 fiber。

## 4. 与完全压缩骨架的有限 pushforward 恒等式

从新图 `(Γ,c)` 再压缩全部 `b` 个度二顶点，得到最低度至少三的图 `D`。定义旧式 side marks `η_r`：

- 若 `c_r` 所在顶点被压缩，取该边界访问所在的压缩链 side；
- 若该顶点保留，取 `c_r` 在面方向上紧随的 side。

这定义 isomorphism classes 上的映射

\[
\pi:[(\Gamma,c)]\longmapsto[(D,\eta)].
\]

完全压缩图不为空，因为 `h>0` 且最小度二保证至少有一个度数至少三的顶点。最大度二链的内部互不相交，故映射唯一。颜色和树均已忘记，所以 `π` 不依赖 `K,N,n`。

令 `ρ` 是原先的“完全压缩后把 marks 分配给 sides”的 reduction。两个 contraction 经过同一个删树核心，因而逐个原始图满足

\[
\rho(U)=\pi(\widehat\rho(U)).
\]

故对每个旧 marked-side class `(D,η)`，有严格的集合分解

\[
\{U:\rho(U)\cong(D,\eta)\}
=\bigsqcup_{[(\Gamma,c)]:\pi(\Gamma,c)=(D,\eta)}
  \{U:\widehat\rho(U)\cong(\Gamma,c)\},
\]

从而

\[
\boxed{
\mathfrak F^{\mathrm{side}}_{K,D,\eta}(n)
=\sum_{[(\Gamma,c)]:\pi(\Gamma,c)=(D,\eta)}
      \widehat{\mathfrak F}_{K,\Gamma,c}(n).
}
\]

左侧只在本审计中指旧公式计数；正文可以直接把它写成右侧有限和，避免把旧 fiber 与新 diagram function 混用。

### 有限性与多个 marks

每个被保留的度二顶点至少承载一个面标记，所以 `b≤s`。固定 `D` 时，至多在其有限条边上插入 `s` 个度二顶点，并把面标签各异的 marks 放在对应 faces 的 corners；只有有限种组合可能性。因此 `π^{-1}(D,η)` 有限，且不依赖颜色数。

同一压缩链上的 marks 必须保留沿链的次序。两面的 marks 可以落在同一个度二顶点的两个 corners，也可以落在链上两个不同顶点；这些是不同的 refinement classes，分别计入一次。mark 在某个高价顶点的 corner 时不插入顶点。旧 side-marked class 的自同构已被面方向和 mark 消除，所以选固定 `D` 的代表不会引入额外识别或重复。

作为系数层面的复核，旧的 side-pointing 就是对 `H_δ` 作 `∏_r Θ_{η_r}`。把 chain series 展开成完整链后，乘法法则将导数分配给一个个原子 corner factors。各个被选中的 corner 确定必须保留的度二顶点；在这些顶点处切链，恰得到上述新 `Γ` 和 `\widehat H_{δ,c}`。两面标记选中同一个度二顶点时保留一个顶点、分别微分其两个独立 corner factors。这与集合分解一致。

## 5. 可以转移什么，不能直接转移什么

每次压缩一个度二顶点都使 `E,V` 各减一，因此

\[
|E(\Gamma)|-|V(\Gamma)|=|E(D)|-|V(D)|=h.
\]

上述等式可直接乘以 `N^{-h}\lambda_K^{-p}`。对固定 `h` 或任意截断范围求和，新的全部 diagram functions 与旧的全部 marked-side weights 的总和严格相等。因此：

- 全部图的正性、uniform graph bound 和 `h`-tail bound 可由原证明转移，常数及极限次序保持不变；
- 固定 `H` 的主比较应按共同的 `(D,η)` 分组，使用原来的 fixed-graph limit 对**每个有限 pushforward 和**取极限；
- 不需要先证明每个新 `(Γ,c)` 的单独极限，便可完成累积量和混合矩比较；
- 若要保留正文的 fixed-diagram theorem，它的左侧应明确是 `Σ_{π(Γ,c)=(D,η)} \widehat{\mathfrak F}_{K,Γ,c}`，其三价条件指 `D`，不是新 `Γ`。

旧的 `E≤3h` 应只用于完全压缩的 `D`。对新图，正确关系是

\[
|E(\Gamma)|\le3h+b\le3h+s,\qquad
|V(\Gamma)|\le2h+b,
\]

以及

\[
3h+b-|E(\Gamma)|
=\sum_{v:\deg(v)\ge3}(\deg(v)-3).
\]

## 6. 临界导数是实际的新分析接口

由 `F=1+zF^{K+1}`，

\[
F'_K(z)=\frac{F_K(z)^{K+2}}{K+1-KF_K(z)}.
\]

在 `z=ρ_K` 时 `F_K=τ_K=(K+1)/K`，分母为零。因此所有本节的 marked corner factors 都有发散的临界值。等价地，若 `X=F_K−1`，则

\[
\frac{\Theta C}{C}=t+d\frac{X}{1-KX}.
\]

这不妨碍形式系数公式，但阻止把旧证明中 summable corner tails 和 finite critical weights 的论证原封不动地套给一个新 fiber。若作者要求单独新 fiber 的完整极限或新三价分类，必须另证含这些导数的分析估计；本审计未把该任务说成已经完成。

通过第 4–5 节的精确有限分组，可以保留原分析证明的数学内容，完成用户所要的实际二价 marked vertices 约定。要让论文证明闭合，必须明确区分新 diagram class 和仅用于分组与分析的 fully suppressed skeleton。

## 7. 正文可采用的短分组论证

主代理已选择仅在正文加入这个分组论证，继续以原来的完整 edge series 重构分组计数，不加入本报告的 pointed-corner 公式。该选择数学上足够：用户的新 diagram function 仍按实际保留二价顶点定义，后续分析明确计算它们的有限和。

以下使用主代理的新记号：`\mathfrak F_{K,Γ,ζ}` 是实际 marked-vertex fiber，而带帽子的量是 grouped count；这与本报告前面用于区分对象的私有帽子记号不同。

```latex
Suppress all degree-two vertices of a marked reduced graph
\((\Gamma,\zeta)\), and write \(S\) for the resulting graph.
If a marked corner is suppressed, assign it to the side of its
chain; otherwise assign it to the following side in its face
direction. Write \(\eta\) for these sides and
\(\pi(\Gamma,\zeta)=(S,\eta)\). For each \((S,\eta)\), put
\[
 \widehat{\mathfrak F}_{K,S,\eta}(n)
 =\sum_{[(\Gamma,\zeta)]:\,\pi(\Gamma,\zeta)=(S,\eta)}
       \mathfrak F_{K,\Gamma,\zeta}(n).
\]
Every degree-two vertex of \(\Gamma\) carries a mark, so at most
\(s\) such vertices occur. Thus this sum is finite.

For an original ribbon graph, first suppressing the unmarked
degree-two vertices and then all remaining degree-two vertices
gives the same graph and side assignments as suppressing them
all at once. Hence the new reduction fibers form a disjoint
partition of the fiber with fully suppressed graph \((S,\eta)\).
The displayed sum therefore counts exactly the original ribbon
graphs with that fully suppressed graph and those marked sides.
We reconstruct this sum below.
```

若前面的定义已完整叙述了 `π` 的 mark assignment，正文只需保留和式和紧随的两段计数理由。有限性可再简写为“`Γ` 由 `S` 至多细分 `s` 次得到”。相同的有限分组恒等式足以转移 Uniform Graph Bound，并在主定理证明中对每个 `S` 使用已有固定图极限。不能把分组函数的非零三价极限说成各个新 fiber 的单独极限。

## 最终复核状态

已分别核对：局部 color-`K` 标记的导数含义、原有 corner 的保留项、重构的两个逆向映射、不同 sides 同属一面的情形、二价顶点上的两个标记、同链不同标记的次序、自同构、pushforward 的有限性、`E−V` 权重和临界导数。以上给出新的精确计数恒等式及总和层面的数学桥接；不声称旧 Lean 已覆盖这些新对象。
