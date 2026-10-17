# Independent fresh-reader review

Scope: the revised ribbon-graph, side, corner, marking, and contraction language in Section 2; downstream terminology in Sections 3–6; and direct inspection of the three changed figure previews. This is a scoped readability and definition audit, not a complete proof audit or compilation certificate.

Reviewed text candidate: `text/revised.tex`, SHA-256 `9bef003e930b28b8fbfff7ac93986d5a6f37bf5f420a081864915c258dff5ceb`.

Final integrated source reviewed: `final-plain.tex`, SHA-256 `832fdd621234e62c96bfda46269e153e35a624c8de86e96cb84cc24cec56239d`.

## Result

The revised language is substantially easier to follow. It introduces the ribbon graph as an embedded finite graph with disc faces, then defines half-edges, sides, boundary circuits, and corners through familiar graph and face language. It no longer asks readers to learn vertex discs, edge strips, a ribbon neighborhood, or a pruned core before understanding the counting argument. No new technical alias replaces those objects.

The simplification preserves the information used later: separate occurrences of the two edge sides, repeated visits to a vertex, cyclic orders, twists, labels and directions of faces, and the precise movement of marked boundary visits. The contraction description makes the two operations visible and separates trees and graphs with one cycle before replacing degree-two chains. The latter description also covers loops and parallel edges.

One local terminology residue was found in the candidate: Section 3.2 started with “Read the colors along a suppressed chain.” The final integrated version now says “Read the colors along a degree-two chain”, consistent with the preceding definition. This corrects wording without changing the block definition. Stable internal labels and the later statement that matrix arguments are suppressed do not introduce reader-facing graph terminology. A fresh scan of the integrated fallback confirms that its visible labels now say vertex, edge, remove trees, contract chains, and gluing data. The final reduced-graph caption uses Euler's formula directly, consistent with its embedded-graph presentation.

No other meaning or readability failure was identified in this scope.

## Source fidelity

The exact shared source is Liu–Zou, [arXiv:2508.17838v2, Section 2.1, Definitions 2.1–2.3](https://arxiv.org/html/2508.17838v2#S2.SS1), read directly in this review session's preceding source comparison. Its embedding-based definition supports the manuscript's closed-surface specialization and permits nonorientability. The contraction terminology also matches its tree-collapse and degree-two-removal operations. The manuscript explicitly retains its different mark convention: the source marks vertices, whereas this count remembers corner visits and assigns them to sides. Consequently all degree-two vertices can be removed here. The revised text does not silently identify those conventions.

## Direct figure inspection

The following current 150-dpi PNGs were opened and inspected directly:

- `figures/source/output/png/polygon-gluing.png`: labels now say vertex and edge. Their leaders point to the intended objects; colors, pairing letters, matrix arrows, star and displayed quotient still match the caption. No clipping or symbol collision was seen.
- `figures/source/output/png/reduction.png`: the intermediate graph is labeled “After removing trees”, and the arrows say “remove trees” and “contract chains”. The three panels visibly carry the mark from the removed tree to its boundary visit and then a reduced side. The stated vertex and edge counts match the caption.
- `figures/source/output/png/chain-decoration.png`: the fixed edge data now say gluing data, consistent with the prose. The two end chains, middle matrix entry and complete `G = L M R` formula remain separated and readable. The loop example still has two separate incidences at its supporting vertex.

These three previews were directly inspected in the initial pass. The final cardinality revision was followed by another direct inspection of `reduction.png` and `marked-reduced.png`, as recorded below. The separate figure-production review covers all nine figures. This report does not claim a fresh all-nine visual inspection.

## Final short-definition and cardinality pass

The final Definition 2.5 is short and readable. It defines `E` and `V` as sets and uses `|E|` and `|V|` for their sizes. It introduces no extra display or abbreviation for those sizes. The earlier definition already supplies face labels and directions for trace gluings, and the immediately preceding contraction definition explicitly preserves them; the later isomorphism paragraph also identifies them among the retained data. Their removal from the longer repeated paragraph does not leave the marked reduction ambiguous.

The essential instruction to forget colors and internal chain data is retained in the contraction definition. It is therefore clear that a reduced graph records the uncolored embedded graph, while the decorations restore the removed information. The mark still refers to a side of a specified face and remains a boundary visit rather than an unqualified supporting vertex.

The invariant `h` is introduced in the Euler-characteristic discussion after the definition, where its role is immediately explained. Earlier figure captions now use `|E|-|V|` directly. The generic degree is already defined by half-edges, so retaining the usual `deg_S` notation where it is actually used does not require a separate introductory line in Definition 2.5. Section 3 no longer introduces a conflicting scalar `E`, and the beginning of Section 5 consistently speaks of `|V|` vertices and `h=|E|-|V|`.

The two current PNGs with cardinality bars were opened directly. The labels remain legible and separated from the drawings. Their counts agree with the illustrated graphs: the reduction panels have `(|V|,|E|)=(18,19),(11,12),(2,3)`; the three reduced examples have `(2,3),(1,2),(2,3)`. The ordinary degree labels in the reduced examples remain readable. No new collision or clipping was seen.

Directly inspected final PNG SHA-256 values:

- `reduction.png`: `704b8bf22931acac3f7df9872ac1a69025dd5f817de5a711c84c949283fcdb03`.
- `marked-reduced.png`: `e43afd47cd425ca26ccbfc3b59b4d5719c6bfd6d7b97f7c34a787123f99863d2`.

## Completion status

Scoped fresh reading complete on the final integrated source hash above. The one terminology correction was checked, and no unresolved requested repair remains. No additional definition, notation, or graph object is recommended. This does not upgrade the review to a whole-theorem proof or publication-layout audit.
