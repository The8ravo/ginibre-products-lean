# Direct retained-marked reconstruction: proof scope

The actual graph index is `ActualMapClass.RetainedMapIndex`: marked bivalent vertices remain in the graph, with their actual marked corner flags. None of the new reconstruction objects below uses a minimum-degree-three auxiliary graph.

The frozen component set in `final/components-frozen.json` has strict, warning-free compilation and exact standard-axiom audits:

- `RetainedCornerForestDecoder`: arbitrary-ribbon local contours and marks owned by their exact retained corner; actual extracted contours decode to the original labelled matching and face powers.
- `RetainedCornerForestHistory`: constructed literal leaf-pruning histories, all original retained-flag inclusions, and exact transport of every indexed original peak to its prescribed retained corner.
- `RetainedCornerForestCounting`: explicit equivalence with finitely graded, locally pointed corner contours. The cardinality is the finite sum of the product of ordinary corner coefficients and one local grade multiplier for each prescribed corner mark. Literal mark positions, including eligible terminal positions, are preserved.
- `RetainedTracePresentation`: genuine retained marked-map quotient representatives, intrinsic vertex presentations, unique marked charts and the original matching-fibre/presented-matching equivalence.
- `RetainedEdgeSubdivisionRecovery`: actual suppression of unmarked bivalent vertices in an independent edge subdivision recovers the prescribed retained marked core through a genuine three-involution flag isomorphism, preserving every mark and endpoint inclusion.

`RetainedReductionAcceptance`, separately staged by the local-pointing agent, accepts a concrete independent reconstruction in its genuine retained graph fibre from its actual leaf and marked-suppression histories.

The complete packet family combines independent unit words on each edge with these exact-corner contour packets. Its actual matching bijection, both inverse identities, matching preservation, finite support and finite full-plan count have passed strict compilation and exact standard-axiom audits. The complete 20-module set is frozen in `final/components-frozen.json`.

The direct count `RetainedTracePacket.natCard_fibre` is a finite sum over independent complete unit-word plans and corner grades. Each prescribed marked corner contributes its own grade; the ordinary corner coefficients multiply over all corners of the restored subdivision. Finiteness follows from the proved equivalence with the literal original matching fibre. Converting this sum into the manuscript's compact end-decoration/transfer-matrix notation requires the separate edge-code reindexing described in `counting/reindex-scope.md`. The new theorem does not claim that last reindexing or the individual-graph asymptotics. The main theorem's already closed internal proof route remains unchanged.

The production imports are fully qualified. The root task is checking the installed 20-source family in the actual project before its fresh full closure. An isolated qualification check was superseded by that stronger project check; it is not a claimed verification certificate.
