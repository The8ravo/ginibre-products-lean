# Final figure readability review

Independently inspected the four current standalone PNGs in `source/output/png/` (`wick-gluing.png`, `reduction.png`, `fuss-catalan.png`, `chain-decoration.png`) and their paper placements in `detail-4.png`, `detail-7.png`, `detail-9.png`, and `detail-14.png`. This was a visual, read-only review; no PDF markers, figure edits, or builds were made.

Reviewed image paths:

| Figure | Standalone image | Paper image |
|---|---|---|
| 2 | `C:/Users/Guangyi Zou/Documents/Codex/2026-10-14/tr/reviews/ginibre-figure-notation-2026-10-17/source/output/png/wick-gluing.png` | `C:/Users/Guangyi Zou/Documents/Codex/2026-10-14/tr/reviews/ginibre-figure-notation-2026-10-17/detail-4.png` |
| 5 | `C:/Users/Guangyi Zou/Documents/Codex/2026-10-14/tr/reviews/ginibre-figure-notation-2026-10-17/source/output/png/reduction.png` | `C:/Users/Guangyi Zou/Documents/Codex/2026-10-14/tr/reviews/ginibre-figure-notation-2026-10-17/detail-7.png` |
| 7 | `C:/Users/Guangyi Zou/Documents/Codex/2026-10-14/tr/reviews/ginibre-figure-notation-2026-10-17/source/output/png/fuss-catalan.png` | `C:/Users/Guangyi Zou/Documents/Codex/2026-10-14/tr/reviews/ginibre-figure-notation-2026-10-17/detail-9.png` |
| 9 | `C:/Users/Guangyi Zou/Documents/Codex/2026-10-14/tr/reviews/ginibre-figure-notation-2026-10-17/source/output/png/chain-decoration.png` | `C:/Users/Guangyi Zou/Documents/Codex/2026-10-14/tr/reviews/ginibre-figure-notation-2026-10-17/detail-14.png` |

**Verdict: no actionable label collision, font mismatch, arrow ambiguity, or document-scaling problem found in the supplied images.**

| Figure | Visual checks |
|---|---|
| 2 — Wick gluing | All three panels are readable at paper size. Blue matrix arrows remain distinct from the thinner dark face arrows. Panel (b) visibly has opposing face directions and identifications `i=l`, `j=k`; panel (c) has agreeing face directions and `i=k`, `j=l`. Both glued results retain `\mathbb E[(X_a)_{ij}(X_a)_{ij}]` below them, with enough space from the endpoint equalities. The caption describes the new third panel. |
| 5 — Reduction | The titles visibly distinguish the original ribbon graph `\Upsilon` from the reduced ribbon graph `\Gamma`. The carried mark and the two contraction arrows are clear. All three count labels are legible. The apparent crowding between panel (b)'s `|E|=12` and panel (c)'s `|V|=2` was checked in an isolated close view: there is a clear gap, so the supplied image does not need a spacing repair. |
| 7 — Fuss–Catalan decomposition | Tree slots, root colors, the trivial-tree contribution, and the final `z` mark are legible. The repeated bottom equation is absent from the drawing. The single equation in the caption is clear. No overlapping root-color label was found in a closer view. |
| 9 — Chain decorations | The individual blocks are labeled “block 1,” “block 2,” and “block 3.” Both displayed chain-matrix expressions use the same sans-serif `\mathsf M_K` as the caption. In panel (c), every theta-edge decoration label has leaders to both highlighted short end portions. Each loop label has two distinct leaders to its two highlighted incidences; the bridge label also points to both ends. The endpoint labels are `x,y`. Labels, leaders, and formulas remain distinguishable at the document scale. |

The light gray leaders in Figure 9 are thinner than the edge strokes, as intended, but they remain visible in the paper image. No revision is requested on that basis. This verdict concerns the eight supplied images and their readability; it does not certify the mathematics or an uninspected later build.
