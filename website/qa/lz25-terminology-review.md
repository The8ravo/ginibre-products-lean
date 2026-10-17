# LZ25 terminology alignment

Checked source: [Liu–Zou, arXiv:2508.17838v2, Section 2.1](https://arxiv.org/html/2508.17838v2#S2.SS1), Definitions 2.1–2.3. Also checked Section 4, Definition 4.1, and the Wishart discussion in Section 6.

| 本文概念 | 来源位置 | 本次处理 |
|---|---|---|
| ribbon graph; face | Definition 2.1 | 改成曲面上的胞腔嵌入定义；保留 vertex discs / edge strips 作为读图和后续 side、corner 的说明。 |
| reduced ribbon graph / diagram | Definition 2.2 | 使用同一名称。本文保留边侧标记，所有二度顶点仍删去。 |
| pruning + suppression | Definition 2.3 | 引用 Okounkov contraction；明确本文的标记移送规则。 |
| marked point | Definitions 2.1–2.3 | 来源记录 marked vertex；本文记录 corner visit，再移送至 side，不能直接换为 vertex。 |
| typical diagram | Definition 4.1 | 来源保留恰好 s 个二度标记点。本文的 trivalent reduced graph 是删去这些标记二度点后的版本；保留本文已有称呼，不照搬计数。 |
| colored graph | Section 6 | 来源 Wishart 使用 black/white 两类顶点；本文使用 0,…,K，保留多色定义。 |
| half-edge; side; corner; boundary circuit | 全文检索 | 未找到这些词的定义。保留本文用于避免重复边、重复顶点访问歧义的定义。 |
| carrying surface; ribbon neighborhood | 全文检索 | 未找到相同词组。保留其已有简短用途；不声称来自 LZ25。 |
| graph function | Proposition 2.4 and Section 3 有 diagram function | 来源函数是特定矩阵权重求和，本文是原像个数；按作者上一轮要求保留 graph function。 |
| Fuss–Catalan tree; lower/upper turn; block; decoration | 全文相关检索 | 本文 product 模型专有数据，保留。 |

`revised.tex` 仅改四处说明文字：ribbon graph 定义、收缩过程的出处、reduced graph 同义名、标记约定区别。公式、标签、图像和第 4 节起的所有文字逐项保持不变。`receipt.json` 记录来源及输出的 SHA-256。

这不是把来源文章的矩阵模型、marking 或枚举结论移植到本文。共享的是曲面嵌入、face 和收缩操作的基本定义；原始 Wick 图类与 formal contract 没有改变。
