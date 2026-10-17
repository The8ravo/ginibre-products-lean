# Independent scoped audit of graph terminology

Reviewed source: `text/revised.tex`, SHA-256 `9bef003e930b28b8fbfff7ac93986d5a6f37bf5f420a081864915c258dff5ceb`.

Baseline: `baseline-plain.tex`, SHA-256 `2fda48c9ad0a85409071e09146fb014f8037ec65c1c38d034a9554b41f80f47d`.

Scope: the replacement of disc/strip and pruning/core language by embedded graphs, face boundaries and Okounkov contraction. I checked the affected definition and reconstruction interfaces, including the exceptional tree and single-cycle cases. This is not a new whole-theorem proof audit, a Lean build, a document compilation or a visual audit of the final integrated figures.

## Verdict

No unresolved mathematical issue was found within this scope. The simplification retains the embedding and its nonorientable information, the repeated face-boundary occurrences, the corner-to-side assignment and the reconstruction data. It does not replace the ribbon graph by an ordinary abstract graph.

One initial precision issue was corrected: the order-independence statement now excludes the whole-tree case. A tree contracts to one vertex, but its final colored root need not be canonical; that case has already been set aside. This does not alter the tree count.

## Direct reference check

I read [LZ25, Section 2.1, Definitions 2.1–2.3](https://arxiv.org/html/2508.17838v2#S2.SS1) directly. Definition 2.1 uses a graph embedded in a surface, with polygonal faces and a face mark. Definition 2.2 permits marked vertices of degree two. Definition 2.3 contracts attached trees and removes unmarked degree-two vertices. The revised paper uses this terminology and explicitly states its different marking convention: marks are corner occurrences and then sides, so every degree-two vertex can be removed. This is an identified variant of the source convention, rather than a claim that the marked objects coincide.

## Mathematical preservation checks

- **Embedding and real gluings.** The definition keeps the cellular surface embedding. Its local cyclic orders and twists are retained during contraction, decoration and reconstruction. The faces retain the directions of the original polygons. No orientation of the entire possibly nonorientable surface is required by these rules.
- **Sides and corners.** Defining a side as a face-boundary occurrence of an edge preserves two distinct sides when an edge is visited twice by the same face. A corner remains a local incidence gap and a separate occurrence along the oriented boundary, not merely a supporting vertex. This preserves multiplicities in the marked-corner factors.
- **Loops.** The definition continues to count two half-edges at a loop. Chain endpoints may coincide; the decoration compatibility rule still treats the two loop incidences separately.
- **Tree contraction.** Outside the whole-tree case, every subgraph of minimum degree at least two survives all degree-one contractions. The final nonisolated graph has minimum degree at least two, so its edges are uniquely determined. Every removed branch attaches to it at one vertex. Branches in different corners remain separate and inherit their plane orders. Maximal degree-two chains have disjoint interiors.
- **Exceptional graph condition.** For a connected finite multigraph, the cycle rank is `E−V+1`, unchanged by a degree-one contraction. Rank one leaves a connected graph of minimum degree at least two and degree excess zero; hence every remaining vertex has degree two and the remaining graph is a cycle. Conversely, a cycle with attached trees has rank one and exactly one cycle. Thus the replacement of “pruned core is a cycle” by “has exactly one cycle” is equivalent, including loops and parallel edges.
- **Corner ownership and reconstruction.** Tree contours still contract to their root corners. An internal chain corner is assigned to its side, and a retained-vertex corner to the side immediately following it in the face direction. The assignment remains exhaustive and single-valued. End-chain versus middle-block ownership and exclusion of retained-vertex corners from `G` are unchanged.
- **Isomorphisms and automorphisms.** The revised isomorphism paragraph retains embedding data and twists. An oriented marked side fixes a starting half-edge together with the preceding corner, hence a local directed flag. This fixes the local order; the edge gluing propagates that flag to neighboring vertices. Connectivity fixes every half-edge and side, as needed for the existing absence of a symmetry divisor. The argument does not rely merely on fixing a vertex.
- **Tree and cycle surface cases.** Tree/cycle contraction keeps the same carrying surface. The one-face tree, one-face projective-plane cycle and two-face spherical cycle cases and their indices `−1,0,0` remain unchanged. Section 6 now explicitly identifies the cycle after its attached trees have been collapsed before making its additional cuts. The `2r` versus `r` cut multiplicities, the side interchange for a one-face cycle, and the independent original face marks remain unchanged.

## Mechanical preservation checks

`audit_definition_changes.py` records `definition-audit-checks.json` for this exact source:

- all 137 ordered labels are unchanged;
- the TikZ preamble is untouched in this prose-only candidate, before the separate figure integration;
- of 965 parsed inline/display body math spans, 963 are unchanged;
- the only two changed spans are the equivalent single-cycle summation condition and the descriptive tree/cycle table. No normalization, exponent, coefficient, matrix formula, asymptotic range or theorem strength was changed in those spans.

I inspected the full text diff in addition to that mechanical comparison. The two modified descriptions are supported by the general graph argument above; the script alone is not their proof.

## Separate fresh-reader observations

The revision removes the auxiliary vertex-disc/edge-strip construction and the unused named intermediate core. A reader can now follow the operation directly: collapse attached trees, replace degree-two chains by edges, preserve the embedding, and carry marks to their sides. Necessary repeated-visit and loop conventions remain explicit. “Open disc” in the cellular-embedding definition and “disc” in the tree-neighborhood argument retain their usual topological meaning; neither introduces a new persistent object. Stable internal labels containing `pruning` are reference identifiers, not reader-facing terminology.

Final figure labels, possible collisions and the correspondence between external SVG/PDF assets and embedded TikZ are being checked separately. These reader observations do not certify figure rendering or the full main theorem.

## Final integrated source binding

I checked `final-plain.tex`, SHA-256 `2809065584db462ea7ac92ad5f38e9925d9645cebc55c1a0968d58c37b17cb8f`, after the separate figure integration. After normalizing line endings, its document body is identical to the frozen reviewed candidate except for the single prose replacement “Read the colors along a suppressed chain” by “Read the colors along a degree-two chain.” This phrase refers to the same chains already defined by the contraction. All 965 parsed body math spans and all 137 ordered labels are identical to the reviewed candidate. The independent mathematical verdict above therefore applies to the final integrated mathematical body. The changed TikZ preamble remains covered by the separate figure review, not by this mathematical-body comparison. The reproducible receipt now includes this exact final source binding.

## Subsequent author-requested cardinality revision

The binding above records the earlier graph-language freeze. The subsequent full-body set/cardinality conversion and shorter reduced-graph definition are independently reviewed in `cardinal/independent-cardinality-audit.md`, with reproducible receipt `cardinal/independent-cardinality-checks.json`. The current final integrated source is SHA-256 `832fdd621234e62c96bfda46269e153e35a624c8de86e96cb84cc24cec56239d`. Its body is identical to the independently reviewed cardinality candidate at SHA `9b8e64758de99d2e548f2fec9f43364c299b6a87a82948bea4871c4e4736ead6`. The newer audit finds no unresolved issue within the expanded revision scope and preserves the embedding, twists, inherited face data and marking distinctions checked above. The former hashes remain historical evidence and must not be presented as the current source hash.
