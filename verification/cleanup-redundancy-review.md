# Conservative redundancy review

Reviewed 2026-10-15. This inventory used source imports, declaration-name searches, byte comparisons, and the existing verified build manifest. No Lean checker was run and no Lean source was edited for this review.

Production: `C:/Users/Guangyi Zou/Desktop/product RMT`.
Development stage: `C:/Users/Guangyi Zou/Documents/Codex/2026-10-14/tr/work/GinibreProducts`.

## Verified baseline and release boundary

- `verification/main-completion-verified.json` records 543 freshly built modules, closed proofs of `GinibreProducts.mainTheorem` and `GinibreProducts.mainSupremum`, and only `propext`, `Classical.choice`, and `Quot.sound` (checked 2026-10-15 14:16:26 UTC).
- The actual `GinibreProducts.Main.Theorem` transitive project-source closure has **528 modules**. The current public-library/default-audit closure has **543 modules**: those 528, ten extra public/test modules, and five umbrella/audit roots.
- Production has exactly 543 Lean files. Stage has 611. All 543 common files are byte-identical. The 68 stage-only files (55 project modules and 13 historical audits) are outside both current default roots.
- Root's selected cleanup is a minimal Main release: `GinibreProducts.lean` imports only `GinibreProducts.Main.Theorem`, and the default Audit root keeps `Audit.MainCompletion`. This should have **531 project/root/audit modules** (528 + three roots). Archive the other material; do not present it as missing mathematics.

Baseline SHA256:

| Source | SHA256 |
|---|---|
| `GinibreProducts.lean` | `37720F602A78CECDFB9EA3C4D03A7313F634B7854F293EF48199C0B8BA93F3E1` |
| `Audit.lean` | `A35EB3E2EE0BA3B8DCE3F7FF00DB11743AED7D321AEF59359A63019E3741D8DA` |
| `GinibreProducts/Main/Theorem.lean` | `710433484D6C9C2F5F453133F8FA735497DFD0DE343A139DB92AE6B88B405D77` |

## Umbrella and Audit roots

[GinibreProducts.lean](</C:/Users/Guangyi Zou/Desktop/product RMT/GinibreProducts.lean:1>) has 95 imports. Eight suffice to preserve its entire existing public import closure, so 87 direct imports are transitively redundant even without removing an API. That conservative alternative is:

```lean
import GinibreProducts.Probability.Integrability
import GinibreProducts.Probability.CoordinateConstraints
import GinibreProducts.Ribbon.FlagExamples
import GinibreProducts.Ribbon.Reconstruction
import GinibreProducts.Main.OneFactor
import GinibreProducts.Tests.WickMatchings
import GinibreProducts.Tests.WishartMoment
import GinibreProducts.Main.Theorem
```

For the selected smaller Main-only release, the following ten modules can leave the production closure. They remain valid optional mathematics/tests, not failed proof obligations.

| Current umbrella line | Module | Reason it is outside Main |
|---:|---|---|
| 5 | `Model.Wishart` | One-factor model/regression interface. |
| 10 | `Probability.Integrability` | Older polynomial/integrability interface; the final proof has its own actual trace-integrability route. |
| 17 | `Probability.CoordinateConstraints` | Pair/triple coordinate examples. |
| 20 | `Pairings.WickEquiv` | Bridge for the separate finite-matching tests. |
| 53 | `Ribbon.FlagExamples` | Explicit annulus/Möbius examples. |
| 56 | `Ribbon.Reconstruction` | General payload-list cut/glue API; actual unit-word reconstruction uses `OpenChainBlocks` and the literal coding modules. |
| 61 | `Main.OneFactor` | One-factor special-case wrapper. |
| 64 | `Tests.Matchings` | Small finite matching counts. |
| 65 | `Tests.WickMatchings` | Corresponding Wick-matching regression counts. |
| 66 | `Tests.WishartMoment` | One-dimensional Wishart moment regression. |

[Audit.lean](</C:/Users/Guangyi Zou/Desktop/product RMT/Audit.lean:1>) currently imports `Audit.Imports`, `Audit.Axioms`, and `Audit.MainCompletion`. `Audit.Axioms` prints 75 earlier component targets, including six targets from the optional modules above (`gramMatrix_one`, `mixedTraceMoment_one`, `wishartComparisonUniform_one`, two matching-count tests, and `mixedTraceMoment_wishart_one`; lines 29–42 and 55). Removing the optional imports while retaining that audit unchanged will therefore break the audit. Move the whole legacy audit to the archive, or retain explicit test imports in a separate regression target.

Keep [Audit/MainCompletion.lean](</C:/Users/Guangyi Zou/Desktop/product RMT/Audit/MainCompletion.lean:1>): it gives closed examples of both original statements and prints their actual axioms. Its two targets cover the complete proof dependency chain; they accept no supplied reconstruction or analytic hypothesis. `Audit.Imports` is a pinned-mathlib availability smoke test, not a mathematical prerequisite of Main.

## Small unused declarations inside retained modules

The following identifiers have exactly one lexical identifier occurrence across **all 611 stage Lean sources**, namely their declaration. They are not instances or `[simp]` lemmas. This is strong static evidence, not an elaborator dependency proof: change one small batch and let root rebuild. Public API compatibility is separate from whether Main needs the name.

| Candidate | Exact declaration | Conservative action |
|---|---|---|
| [TracePositiveWordPlan](</C:/Users/Guangyi Zou/Desktop/product RMT/GinibreProducts/Ribbon/TracePositiveWordPlan.lean:88>) | private `pairedStart_eq` | Highest-confidence removal: unused private definitional lemma; its file has no `exact?`, `apply?`, or `library_search` usage. Keep `pairedStart` and the actual paired-width/height proofs. |
| [CycleTraceDecoding](</C:/Users/Guangyi Zou/Desktop/product RMT/GinibreProducts/Ribbon/CycleTraceDecoding.lean:254>) | `oneFaceLabel`, `twoFaceLabel` (254, 257) | Optional thin aliases of the used general `faceLabel`. |
| [CycleTraceDecoding](</C:/Users/Guangyi Zou/Desktop/product RMT/GinibreProducts/Ribbon/CycleTraceDecoding.lean:260>) | `oneFaceDecode`, `twoFaceDecode` (260, 261) | Optional thin aliases of the used `Packet.decode`. Do not remove `OneFacePacket`/`TwoFacePacket` or the decoder. |
| [PositiveTraceMatching](</C:/Users/Guangyi Zou/Desktop/product RMT/GinibreProducts/Ribbon/PositiveTraceMatching.lean:54>) | `decodeMatching` | Unused Sigma packaging of `powers` and `positiveMatching`; keep the latter actual matching construction. |
| [TraceGraph](</C:/Users/Guangyi Zou/Desktop/product RMT/GinibreProducts/Ribbon/TraceGraph.lean:35>) | `compatibleTraceGraph` | Unused wrapper around `traceGraph K n M.val`. |
| [TraceGraph](</C:/Users/Guangyi Zou/Desktop/product RMT/GinibreProducts/Ribbon/TraceGraph.lean:59>) | `traceGraphEdgeEquiv` | Unused named composition of already retained edge equivalences. |
| [LiteralOpenChainCoding](</C:/Users/Guangyi Zou/Desktop/product RMT/GinibreProducts/Decorations/LiteralOpenChainCoding.lean:221>) | `EndpointUnitWords` | Unused fixed-length alias. **Keep `PositiveEndpointUnitWords`**, which is used by the actual positive Plan coding and includes positive length. |
| [LiteralOpenChainCoding](</C:/Users/Guangyi Zou/Desktop/product RMT/GinibreProducts/Decorations/LiteralOpenChainCoding.lean:180>) | `endColorsEquiv` | Only the unused named `Equiv` wrapper is a candidate; keep the underlying conversions and inverse lemmas used by exterior coding. |
| [Cumulants/Finite](</C:/Users/Guangyi Zou/Desktop/product RMT/GinibreProducts/Cumulants/Finite.lean:222>) | `ComponentAssembly` | Unused generic dependent-type packaging. |
| [Tails/RelabelAction](</C:/Users/Guangyi Zou/Desktop/product RMT/GinibreProducts/Tails/RelabelAction.lean:434>) | `LabeledMap` | Unused abbreviation of `MarkedData (Fin (2 * E)) s`. |

Lower-priority public convenience lemmas also have one lexical mention: `planStartEquiv_val`, `planStartEquiv_next`, and `planRowSlots_val` in [TracePositivePacketEncoding](</C:/Users/Guangyi Zou/Desktop/product RMT/GinibreProducts/Ribbon/TracePositivePacketEncoding.lean:94>) (94, 98, 142), and `natCard_presentedMatching_eq_packetAt` in [TracePositivePacketEquiv](</C:/Users/Guangyi Zou/Desktop/product RMT/GinibreProducts/Ribbon/TracePositivePacketEquiv.lean:167>). They document useful interfaces, and their removal saves little. Prefer keeping the cardinality corollary as the readable statement of the actual fibre count. Do not mass-delete the hundreds of unmentioned theorems: attributes, notation, and proof-search tactics can use declarations without spelling their names.

## Stale proof-status comments

1. **Update** [Main/TargetEquivalence.lean:4](</C:/Users/Guangyi Zou/Desktop/product RMT/GinibreProducts/Main/TargetEquivalence.lean:4>) and [line 20](</C:/Users/Guangyi Zou/Desktop/product RMT/GinibreProducts/Main/TargetEquivalence.lean:20>). “unproved full comparison” and “still an unproved proposition” are obsolete. Suggested wording: “Equivalent specifications of the full comparison. This file proves their logical equivalence; `Main.Theorem` supplies closed proofs of both specifications.” Keep the definitions and equivalence theorem: Main uses them.
2. `Audit/Checkpoint003.lean:60` (“still open”) and `Audit/Checkpoint004.lean:70` (“still unproved”) describe historical development states. These files are stage-only and outside default roots. Archive them with a dated historical label; do not rewrite history to imply those earlier checkpoints proved Main.
3. **Keep, optionally add downstream references:** [Main/ExactCountReduction.lean:9](</C:/Users/Guangyi Zou/Desktop/product RMT/GinibreProducts/Main/ExactCountReduction.lean:9>) accurately describes a conditional theorem *in that file*. `ActualPositiveCounts.positiveDefectCounts` and `ActualCycleCounts.oneFaceCycleCount`/`twoFaceCycleCount` discharge its inputs at [Main/Theorem.lean:17](</C:/Users/Guangyi Zou/Desktop/product RMT/GinibreProducts/Main/Theorem.lean:17>). Do not delete the conditional API or remove its hypotheses merely to make its comment sound unconditional.
4. Also accurate local-scope comments: `Model/WindowSupremum.lean:8` (the supremum equivalence itself does not prove the comparison), `Series/CycleCutCounting.lean:66` (the algebraic cancellation itself does not identify actual cuts), `Main/DefectTruncation.lean:16`, and `Ribbon/PruningCornerArrival.lean:30`. These do not describe remaining gaps in the final theorem.

## Actual reconstruction stages that must remain

The large helper count reflects separate mathematical obligations. Preserve the following stages and their transitive dependencies even when a development-era wrapper with a similar name is archived.

| Stage | Actual retained modules / decisive interface |
|---|---|
| Original Gaussian coefficient and connected decomposition | `Probability.TraceWick`, `Probability.WickQuotient`, `Cumulants.TraceFullTransport`, actual trace/flag graph and vertex levels. |
| Genuine strict leaf history and exact original corner gaps | `TraceCorePruning`, `PruningCornerNoncrossing`, `PruningBoundaryExpansion`, `TraceForestExpansion`, `TraceOwnedExpansionMarks`, `TraceForestRecovery`; retains every original occurrence, including zero interiors. |
| Same-history degree-two suppression | `SuppressionFirstReturn`, `SuppressionHighCarrier`, `SuppressionSideIntervals`, `SuppressionSideOwner`, `SuppressionSideNaturality`, `SuppressionCornerCoordinates`; widths and owners come from actual first arrivals. |
| Canonical marked reduced class | `MarkedFaceOrientation`, `MarkedFlagIsoUniqueness`, `MarkedSideIncidence`, `TraceReducedCore`/`Comparison`/`Marks`, `TraceClassFibrePresentation`; actual raw marks and unique representative charts avoid an automorphism factor. |
| Independent actual edge words and insertion | `TraceSuppressionWords`, `TraceClassSideCharts`, `TracePositiveWordPlan`, `EdgeSubdivisionColors`/`Levels`/`EndpointColors`, `TracePositiveSubdivision`; positive paths, actual endpoint roles, and paired XOR are derived. |
| Genuine partial contours, grades and owned marks | `RibbonColoredContours`, `TraceCornerRows`, `RibbonContourRowEquiv`, `RibbonContourNaturality`, `OwnedCornerSeries`, **`SuppressedForestGrading`**; upper terminal marks and their grade shift remain explicit. |
| Both original positive-fibre inverses | `SuppressedForestDecoder`, `SuppressedForestHistory`, `PositiveTracePacketAcceptance`, `PositiveTracePlanRecovery`, `PositiveTracePacketExtensionality`, `TracePositivePacketDecoding`, [TracePositivePacketEquiv:160](</C:/Users/Guangyi Zou/Desktop/product RMT/GinibreProducts/Ribbon/TracePositivePacketEquiv.lean:160>). |
| Literal positive-length open-chain coding | `OpenChainLowerOrder`, `OpenChainBlocks`, `OpenChainCornerIntervals`/`CanonicalCorners`/`CornerLists`, `LiteralOpenChainCoding`, `LiteralOpenChainCounting`; exact direct/exterior branches, strict middle peaks and the complete reversed right end. |
| Actual positive packet cardinality | `PositiveTracePacketGraded`, Plan coding/corner and coded-forest reindex modules, [PositiveTracePacketCounting:124](</C:/Users/Guangyi Zou/Desktop/product RMT/GinibreProducts/Ribbon/PositiveTracePacketCounting.lean:124>). Mark multiplier is owned-side `m⟨j,none⟩`, not the whole face power. |
| Original class sum | [ActualClassCountSum:76](</C:/Users/Guangyi Zou/Desktop/product RMT/GinibreProducts/Limits/ActualClassCountSum.lean:76>) then [ActualPositiveCounts:21](</C:/Users/Guangyi Zou/Desktop/product RMT/GinibreProducts/Main/ActualPositiveCounts.lean:21>). |
| Actual zero-defect/cycle count | `TraceZeroCore`, actual normalization/forward extraction, `CycleTraceDecoding`, `CyclePacketExtensionality`, [CycleCutPacketEquiv:95](</C:/Users/Guangyi Zou/Desktop/product RMT/GinibreProducts/Ribbon/CycleCutPacketEquiv.lean:95>) and 174, `CycleRootedPacketCounting`, finite cut sums, reflection factor two, [ActualCycleCounts:22](</C:/Users/Guangyi Zou/Desktop/product RMT/GinibreProducts/Exceptional/ActualCycleCounts.lean:22>) and 34. Keep literal periodic cut occurrences and the full inverse-K start. |
| Actual tree count and analytic completion | [TraceTreeCounting:161](</C:/Users/Guangyi Zou/Desktop/product RMT/GinibreProducts/Ribbon/TraceTreeCounting.lean:161>), `ActualTreeComparison`, fixed-graph bounds, full defect tails, `ExactCountReduction`, [Main/Theorem:17](</C:/Users/Guangyi Zou/Desktop/product RMT/GinibreProducts/Main/Theorem.lean:17>) and 22. |

In particular, stage-only `SuppressedForestCounting` is an alternative count wrapper; it is not a reason to remove the necessary `SuppressedForestGrading`. Likewise stage-only `TraceSuppressionCornerFactors` and `BoundaryExpansionFibre` are valid alternate APIs; their absence from Main does not eliminate the actual word, first-return, leaf-history, or contour inverse obligations above.

## Stage-only source inventory

These 55 **module identifiers** are absent from production and unreachable from both current default roots. They are suitable for a separate development archive, not for copying into the minimal release. They are not identified as false or unproved.

```text
GinibreProducts.Decorations.GraphColorBounds
GinibreProducts.Decorations.GraphGeometryBounds
GinibreProducts.Decorations.LocalColorBounds
GinibreProducts.Estimates.BetaScaling
GinibreProducts.Estimates.BinomialRatioTail
GinibreProducts.Estimates.CubeMajorant
GinibreProducts.Estimates.FaceBoundaryNull
GinibreProducts.Estimates.FaceChart
GinibreProducts.Estimates.FaceScaling
GinibreProducts.Estimates.GraphSideSumBounds
GinibreProducts.Estimates.IteratedSimplexMajorant
GinibreProducts.Estimates.MovingRiemann
GinibreProducts.Estimates.QuadratureComposition
GinibreProducts.Estimates.QuadraturePerturbation
GinibreProducts.Estimates.SingularQuarterBlocks
GinibreProducts.Limits.ActualSingularGraph
GinibreProducts.Limits.ChainKernelConvolution
GinibreProducts.Limits.FussKernelConvolution
GinibreProducts.Limits.LiteralReducedGraphLimit
GinibreProducts.Limits.LiteralSingularUniform
GinibreProducts.Limits.ProductKernelConvolution
GinibreProducts.Limits.ReducedRegularSectorBound
GinibreProducts.Limits.SingularGraphLimit
GinibreProducts.Limits.TrivalentDecorationSum
GinibreProducts.Limits.WeightedUniformity
GinibreProducts.Ribbon.AttachedTreePartialContour
GinibreProducts.Ribbon.BoundaryExpansionFibre
GinibreProducts.Ribbon.BoundaryFibreCounting
GinibreProducts.Ribbon.BoundaryPruningConsequences
GinibreProducts.Ribbon.ColoredBoundaryExpansionFibre
GinibreProducts.Ribbon.EdgeSubdivisionFibre
GinibreProducts.Ribbon.FaceSlots
GinibreProducts.Ribbon.LeafBoundaryEquiv
GinibreProducts.Ribbon.LeafInsertion
GinibreProducts.Ribbon.LeafInsertionSigns
GinibreProducts.Ribbon.OwnedBoundaryFibre
GinibreProducts.Ribbon.PeriodicBoundary
GinibreProducts.Ribbon.PeriodicBoundaryCount
GinibreProducts.Ribbon.PeriodicBoundaryMarks
GinibreProducts.Ribbon.PeriodicRibbonWord
GinibreProducts.Ribbon.PruningVertexRetraction
GinibreProducts.Ribbon.RibbonSlotPresentation
GinibreProducts.Ribbon.SuppressedForestCounting
GinibreProducts.Ribbon.TraceCornerForestMarks
GinibreProducts.Ribbon.TraceCornerForests
GinibreProducts.Ribbon.TraceGraphLayerDefect
GinibreProducts.Ribbon.TraceSuppressionCornerFactors
GinibreProducts.Series.ContourCornerForests
GinibreProducts.Series.ContourSpineMarks
GinibreProducts.Series.CornerForestMarks
GinibreProducts.Series.CornerForests
GinibreProducts.Series.LogDerivative
GinibreProducts.Series.ScalarLog
GinibreProducts.Series.ScalarMatrixLog
GinibreProducts.Series.TreeMarks
```

The 13 stage-only audit modules are `Audit.ActualFixedDefect`, `BoundaryIntervals`, `Checkpoint003`, `Checkpoint004`, `DefectTails`, `DefectTruncation`, `ExactCountAndColors`, `FixedGraphAnalytic`, `FixedGraphAssembly`, `FixedGraphLimits`, `ReconstructionInterfaces`, `RowPositiveReconstruction`, and `SuppressedForestAssembly` (all under the `Audit` namespace).

After any selected edit, root should rebuild the changed modules in dependency order, rebuild the two final targets from the reduced root closure, rerun the strict axiom audit, and issue new source/object hashes. This report itself is not permission to replace any missing mathematical step with a hypothesis or admission.
