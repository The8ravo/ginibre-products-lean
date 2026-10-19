# Direct marked-Gamma website scope audit

Read-only audit of canonical manuscript SHA256 `2eb63bb987a48d73883ee6ef2b8e5689da51c52d18d52f9fb6fbf92b923ac7cc` against current `scripts/lean_anchors.json`, `scripts/navigation_links.json`, actual production Lean sources, and the existing `dist/proof-data.json` module index. No production file changed. New staged Lean modules are not treated as installed proofs.

## Remove obsolete source labels and navigation entries

The following labels do not occur in this manuscript and must be removed from anchor label arrays, statement-label arrays/notes, equation navigation, and symbol scopes: `fully-contracted-diagram-definition`, `fully-contracted-diagram-function`, `marked-side-pointing-identity`, `marked-side-regrouping-subsection`, `side-count-lattice`.

Delete obsolete symbol entries `ribbon-fully-contracted-graph`, `ribbon-fully-contracted-marked-side`, `ribbon-fully-contracted-class`, `ribbon-grouped-diagram-function`, `local-side-count-lattice`. Do not rename their old types or formulas to Gamma.

The audit task's names `critical-color-factorization` and `graph-lattice-integral-definition` are not labels in the current canonical file. Their actual current counterparts are `critical-level-sum`/`decoration-sum-bound` and `graph-integral-definition`/`graph-integral`.

## Statements/formulas requiring changed correspondence

| Current manuscript label | Existing linked declarations | Required action |
|---|---|---|
| `exact-reconstruction`, `exact-marked-coefficients`, `marked-corner-pointing-identity` | `TracePositiveClassFibre.presentedMatchingEquiv`, `.presentedMatchingEquivPacketAt`; `PositiveTracePacket.natCard_packetAt_eq_literalUnsplitGraphCount`; `Limits.literalUnsplitGraphCount` | Old packet/count is a fully suppressed minimum-degree-three class with side-wide pointing. Remove these as direct identity/proof links for the new fixed retained-Gamma fibre. Existing actual retained `TraceRetainedClassFibre.Fibre` is the correct definition endpoint, but its partition theorem alone is not the reconstruction equivalence. Await new retained packet bridge. |
| `unmarked-reconstruction-product`, `decorated-graph-series-lemma` | `Decorations.graphLiteralFullEdgeSeries`, `LiteralBlockEdgeData.withKernel`, `LiteralDirectEdgeData.series` | These remain local edge components only. They absorb assigned unpointed retained corners and do not define the new whole `H_{delta,zeta}` with fixed-corner derivatives. Relabel `local-unmarked-reconstruction-series` title/formula and link the marked-corner counting component separately. |
| `split-marked-coefficients` | `sum_literalFixedRegularCoefficient_eq_fullSeries`; `literalFullGraphSector_eq_fullSeries`; `literalFullGraphSector_eq_lambda_normalized_count` | Old side-pointed full-sector identity is not the new exact fixed-Gamma coefficient identity. At most a related local regular/singular algebra component; do not retain `identity` correspondence or statement proof claim. The bivariate edge split itself remains exact. |
| `critical-level-sum`, `decoration-sum-bound` | `leadingGraphMass_trivalent`; `retainedGraphMass_trivalent`; `leadingGraphMass_eq_retainedGraphMass` | New condition is E=3h+s, with s marked bivalent vertices and unmarked trivalent vertices. Old all-trivalent mass omits every marked-corner d multiplier. Keep old trivalent theorems as the unmarked local vertex component only. New actual marked-bivalent local mass and marked graph product are needed for a whole identity. |
| `decoration-coefficient-bound`, `decoration-sum-bound` | `literalFaceCoefficient_bound`, `_of_faceOwnership` | Both explicitly assume degree>=3 at every vertex. They have no independent q_r factors, marked-corner derivative, or mixed-sign bivalent compensation. Remove as direct bound/statement correspondence. Local edge/corner coefficient estimates may remain components. |
| `graph-integral-definition`, `graph-integral` | `Estimates.graphIntegral`, `.rawGraphKernel`, `.graphIntegrand`; `simplexChartLinear_abs_det`, `measurePreserving_simplexChartSwap` | **Different integral**, not a change of notation. Old dimension=2E-s, integrand has product of marked side lengths (power +1). New dimension=2E, integrand has residual face length power -1/2 and prefactor (4pi)^(-s). Remove `definition` claim and the old chart-swap links from this definition. A relation would need a separately proved beta-convolution identity. |
| `moving-fiber-riemann` | `side_sum_limit`, `continuousOn_graphIntegral`, `integrable_graphIntegrand` | These concern precisely the old integral/lattice/normalization a^(-E/2). New lattice has q_r residual counts, power -1/2, scale a^(-(E-s)/2). Remove current statementLabels; keep only explicitly related method links if useful. |
| `side-convolution-bound`, `side-convolution-estimate` | `side_convolution_estimate`, `nat_mul_mixedFaceConvolution_le`; `singularFaceConvolution_fixed_bound` | Old literal sum has no independent (q+1)^(-1/2) factor, uses outer n multiplier, and growth parameter ell_1/4. New sum has c=ell_1/4+1/2. Downgrade to related unpointed convolution component, remove exact/literal statement note. |
| `fixed-diagram-limit` | `literalFullGraphSector_trivalent_limit`, `_strict_deficit_limit`, `_eq_lambda_normalized_count` | Old limit has E=3h,V=2h and all vertices degree3, old integral, grouped old fibre. New leading condition E=3h+s,V=2h+s. Remove direct statementLabels; any related link must explicitly say it proves the internal fully suppressed formulation, not the individual retained-Gamma limit. |
| `nonleading-graph-bound`, `one-pattern-bound`, `one-diagram-bound` | `literalMarkedGraphSector_normalized_le`, `_le_oneGraph`, `_uniformly_zero` | Explicit degree>=3 assumptions and old exponent p^(k/2), not new p^((k-s)/2) marked-corner estimate. Remove direct statementLabels and exact correspondence notes. These are related internal estimates only. |
| `real-map-count` | Any old `MapCount`/`Classes` item | New q<=3h+s and actual retained marked-vertex isomorphism classes. Old min3 class count does not directly prove this literal count. No exact statement anchor currently exists; do not add one without an actual retained-class count theorem. Existing retained finiteness/range components can be linked with restricted scope. |

## Symbol navigation that is currently mathematically stale

Delete or replace these entries, rather than changing just S to Gamma:

- `series-decoration-leading-weight`: old `literalSingularGraphMass` omits new product of marked d exponents. Keep only local multiplier-amplitude components with an explicit scope note.
- `limits-graph-integral`, `limits-free-side-measure`, `limits-graph-side-sum`, `limits-normalized-graph-side-sum`: old dimension, kernel and normalization.
- `limits-leading-decoration-mass`: old all-trivalent graph mass omits marked d factors.
- `limits-fixed-regular-coefficient`, `limits-marked-regular-sector`, `limits-full-normalized-graph-sector`, `limits-trivalent-profile`: old fixed-class arrays and side-wide pointing.
- `limits-side-lengths`: `SideIncidence` still models two side occurrences; `sideLength` additionally chooses/recovers an omitted side and is not the new vector of all free side lengths. Restrict link to the occurrence incidence only.
- `ribbon-marked-point`/equivalent zeta entries: retain actual `RetainedMarkedMap.markedCorner`/retained mark transport, not `TraceReducedCore.markedSide`.

## Honest existing components available in current source index

- Actual retained map/marks/count: `Ribbon/ActualMarkedVertexMap.lean` `ActualMapClass.RetainedMarkedMap`; `ActualMarkedVertexRange.lean` `RetainedMapIndex`; `MarkedReductionPushforward.lean` `TraceRetainedClassFibre.Fibre`, `.classIndex`, `.connectedGraphDefectCount_eq_sum_classFibres`.
- Actual degree bounds: `RetainedMarkedMap.bivalentCount_le_marks`, `.edge_le_three_defect_add_marks`, `.edge_le_three_defect_add_bivalent`, `.trivalent_higher_iff_edge_eq`. These prove the existing b-count range components. New E=3h+s saturation/marks-distinct characterization needs the new staged leading theorem for a single complete link.
- Fixed corner pointing: `Ribbon/BoundaryCornerSeries.lean` `natCard_pointedCornerContourAtPeaks` gives exact coefficient n times unpointed corner coefficient; `Ribbon/OwnedCornerSeries.lean` `pointedCornerEquivMark`, `natCard_pointedCorner_viaMarks`, `cornerMarkPosition_injective`. These genuinely correspond to a **fixed prescribed corner**; use as components of `marked-corner-pointing-identity` and `decorated-graph-series-lemma`, not complete original-fibre reconstruction.
- `OwnedCornerSeries.natCard_pointedOwnedContours` is generic in owner; only owner=id specializes to prescribed corners. With the old side owner it allows a mark in any corner of that side. Do not silently use the latter interpretation.
- `Decorations/VertexFactorization.lean` `retainedGraphWeight_eq_prod_vertex`, `retainedGraphMass_eq_prod_localDecorationMass` are degree-free products of actual end-chain/local vertex choices. They are valid local factorization components; the old mass itself is unpointed and requires the marked-d multiplier extension for the new W_delta identity.
- `Decorations/CubicMass.lean` `cubic_vertex_color_mass`, `cubic_color_mass` and `TrivalentMass.localDecorationMass_trivalent` still prove the unmarked degree-three local contribution exactly.
- All unchanged local tree, bare chain, end-chain, decorated-edge regular/singular coefficient formulas can retain their existing scopes, provided they exclude retained-vertex marked corners as the manuscript does.

## Statements that remain valid at aggregate/main level

Do **not** unnecessarily remove the main theorem's unconditional `Main/Theorem.lean::mainTheorem` and `mainSupremum` links. The main statement is unchanged.

The final defect-summed uniform bounds/tails are also unchanged. Existing `ActualFixedDefect.eventuallyModerateDominated_of_counts`, `.uniformImageTails_of_counts`, `connectedGraphDefectImage_high_tail_uniformly_small`, together with the actual retained-fibre partition, support those aggregate statements even though the internal proof uses fully suppressed data. Keep them as component links with that honest scope. They do **not** prove the new per-Gamma intermediate proposition.

The aggregate transport theorem `sum_retainedFibres_eq_sum_fullySuppressedFibres` can remain in the dependency browser/internal source. It need not be shown as a named paper symbol. The exact actual retained partition alone explains the manuscript's summed-Gamma expression. Avoid long obsolete S descriptions in ordinary symbol notes.

No new marked-corner coefficient, marked-bivalent mass, direct fixed-Gamma integral or reconstruction theorem was counted as installed/verified by this audit.
