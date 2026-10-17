# Bounded analytic cleanup proposal

Read-only review of the parent-supplied `safe-candidates.json` and the compiled-environment constant-use graph `expression-dependencies.json`, followed by source inspection. No production source was edited.

Recommendation: remove **20 current safe candidates**, then remove their **five-declaration closed tail-support family**. Total: **24 theorem/lemma declarations and one definition**. This is a coherent removal of obsolete wrappers, not a recommendation to remove every currently unreferenced mathematical fact.

The parent evidence says every primary candidate has zero incoming actual type/proof constant references, exactly one whole-Lean-tree source token occurrence, no current selected manuscript/navigation target, and no adjacent declaration attribute. I also inspected the proposed cascaded family: its complete reverse dependency list is internal to this deletion set, and none of its five names occurs in either current anchor configuration.

## Primary removals: 20 declarations

Every name below is exact and fully qualified. Line numbers refer to the unchanged production snapshot at review time.

| Name | Source line | Delete? | Reason; replacement retained | Risk |
|---|---|---|---|---|
| `GinibreProducts.regularMassMatrix_total_le_succ` | `Series/ChainCriticalMass.lean:403` | Yes | Weakens the immediately preceding sharper `regularMassMatrix_total_bounds` upper bound from `K` to `K+1`. No independent statement or use. | No attributes; zero incoming actual references. |
| `GinibreProducts.summable_bivariateWeightedTail` | `Series/ChainCriticalMass.lean:427` | Yes | Direct `hA.subtype _` wrapper for an obsolete tail subtype API. Current coefficient-tail argument uses the actual product-side envelope. | No attributes; leaf. |
| `GinibreProducts.bivariateWeightedTail_nonneg` | `Series/ChainCriticalMass.lean:432` | Yes | Generic positivity wrapper for that unused tail notation. | No attributes; leaf; remove with tail definition below. |
| `GinibreProducts.bivariateWeightedTail_le_mass` | `Series/ChainCriticalMass.lean:446` | Yes | Immediate corollary of sum-plus-tail and positivity, solely within obsolete tail API. | No attributes; leaf; its deletion releases `bivariateWeightedMass_eq_sum_add_tail`. |
| `GinibreProducts.bivariateWeightedSquareSum_tendsto` | `Series/ChainCriticalMass.lean:469` | Yes | Direct `hA.hasSum.comp chainSquareTruncation_tendsto`. Fixed-parameter convergence is superseded in the actual proof by uniform quantitative side-product bounds. | No attributes; leaf; retain genuine critical mass convergence/evaluation theorems earlier in file. |
| `GinibreProducts.bivariateFussRegular_critical_mass_bounds` | `Series/ChainCriticalMass.lean:477` | Yes | Rewrites actual weighted mass to `regularMassMatrix`, then calls `regularMassMatrix_bounds`. Both ingredients remain. | No attributes; leaf. |
| `GinibreProducts.bivariateFussMultiplier_critical_mass_bounds` | `Series/ChainCriticalMass.lean:485` | Yes | Same two-line mass-rewrite wrapper for the multiplier; actual mass identity and matrix bound remain. | No attributes; leaf. |
| `GinibreProducts.bivariateFussRegular_critical_row_bound` | `Series/ChainCriticalMass.lean:492` | Yes | Repeats `regularMassMatrix_row_bound` after the exact mass rewrite. Does not express a separate paper claim beyond retained results. | No attributes; leaf. |
| `GinibreProducts.bivariateFussRegular_critical_column_bound` | `Series/ChainCriticalMass.lean:498` | Yes | Column analogue of preceding rewrite-only wrapper; sharper underlying bound remains. | No attributes; leaf. |
| `GinibreProducts.bivariateFussRegular_critical_total_bound` | `Series/ChainCriticalMass.lean:504` | Yes | Total analogue, obtained solely by rewriting and projecting `regularMassMatrix_total_bounds`. | No attributes; leaf. |
| `GinibreProducts.bivariateFussRegular_squareTail_tendsto` | `Series/ChainCriticalMass.lean:510` | Yes | Only specializes generic square-tail convergence to a known summable regular series. Actual uniform proofs do not use it. | No attributes; leaf; delete together with obsolete square-tail support. |
| `GinibreProducts.bivariateFussMultiplier_squareTail_tendsto` | `Series/ChainCriticalMass.lean:518` | Yes | Multiplier specialization of same obsolete qualitative theorem. | No attributes; leaf. |
| `GinibreProducts.separatedFussSummand_weighted_coefficient_nonneg` | `Estimates/ChainCoefficientBounds.lean:48` | Yes | Expands `separatedFussSummand_weighted_coefficient_exact`, then applies positivity. Current series nonnegativity theorems cover all coefficients and are used instead. | No attributes; leaf; retain the exact coefficient formula. |
| `GinibreProducts.bivariateFussRegular_uniform_tail_bound` | `Estimates/ChainCoefficientBounds.lean:347` | Yes | Unused specialization of `sideProductCoefficientTail_bound` with the retained all-index regular bound and exact mass. | No attributes; leaf; retain `sideProductCoefficientTail_bound` and all selected coefficient statements. |
| `GinibreProducts.bivariateFussMultiplier_uniform_tail_bound` | `Estimates/ChainCoefficientBounds.lean:362` | Yes | Same unused specialization for multiplier; actual edge proof directly uses stronger literal finite-factor information. | No attributes; leaf. |
| `GinibreProducts.Decorations.leadingGraphMass_cornerOwner_independent` | `Decorations/LeadingGraphMass.lean:302` | Yes | Equality of any two owners follows by rewriting both sides with `leadingGraphMass_eq_retainedGraphMass`, which remains. | No attributes; leaf; the actual leading mass definition and exact trivalent theorem remain. |
| `GinibreProducts.Decorations.leadingGraphMass_nonneg` | `Decorations/LeadingGraphMass.lean:308` | Yes | Unused positivity corollary obtained summandwise from `multiplierAmplitude_nonneg`; the actual mass and exact sum interfaces remain. | No attributes; leaf. |
| `GinibreProducts.twoFaceCycleTerm_window_error` | `Exceptional/CycleUniform.lean:78` | Yes | Pure rewrite from `twoFaceCycleTerm` to `twoFaceCycleClosedTerm`, then exact application of `twoFaceCycleClosedTerm_window_error`. The general explicit error and selected uniform-window theorem both remain. | No attributes; leaf; do not remove the actual cycle count or selected moving-window limit. |
| `GinibreProducts.bCoefficientPrefactor_eq_leading_one` | `Main/TrivalentScaling.lean:68` | Yes | Specializes stronger used `bCoefficientLeading_eq_prefactor` to `m=1`, then simplifies. | No attributes; leaf; leading coefficient normalization and all scale-cancellation theorems remain. |
| `GinibreProducts.Limits.marked_bivariateWeightedTerm_sum_eq_lambda_normalized` | `Limits/GraphCriticalReweighting.lean:82` | Yes | Definitional specialization of the preceding exact `marked_bivariateWeightedTerm_sum_eq_total` to `r=rho K`. Genuine full graph normalization is proved and exposed separately in `LiteralFullSeries`. | No attributes; leaf; keep the general marked identity and `prod_bivariateWeightedTerm_eq_total`. |

## Cascaded tail support: five further declarations

These are **not individually safe leaves before the primary batch**. Delete only as the following closed family, after or together with the proposed primary removals.

| Exact name | Source line | Kind | Complete incoming actual-reference evidence | Decision |
|---|---|---|---|---|
| `GinibreProducts.bivariateWeightedMass_eq_sum_add_tail` | `Series/ChainCriticalMass.lean:439` | theorem | Only `bivariateWeightedTail_le_mass`, removed above. | Delete. A direct mathlib sum/complement restatement supporting only the deleted notation. |
| `GinibreProducts.bivariateWeightedSquareTail_tendsto` | `Series/ChainCriticalMass.lean:460` | theorem | Only `bivariateFussRegular_squareTail_tendsto` and `bivariateFussMultiplier_squareTail_tendsto`, both removed above. | Delete. Square-truncation specialization of the next generic tail theorem. |
| `GinibreProducts.bivariateWeightedTail_tendsto` | `Series/ChainCriticalMass.lean:455` | theorem | Only `bivariateWeightedSquareTail_tendsto`, removed in this family. | Delete. Direct mathlib `tendsto_tsum_compl_atTop_zero`; its summability argument is unused. |
| `GinibreProducts.chainSquareTruncation_tendsto` | `Series/ChainCriticalMass.lean:411` | theorem | Only `bivariateWeightedSquareSum_tendsto` and `bivariateWeightedSquareTail_tendsto`, removed above. | Delete. No current proof needs a separate square-truncation exhaustion interface. |
| `GinibreProducts.bivariateWeightedTail` | `Series/ChainCriticalMass.lean:423` | definition | Only `bivariateFussRegular_squareTail_tendsto`, `bivariateWeightedTail_tendsto`, `bivariateWeightedTail_nonneg`, `bivariateWeightedMass_eq_sum_add_tail`, `bivariateWeightedSquareTail_tendsto`, `bivariateFussMultiplier_squareTail_tendsto`, `bivariateWeightedTail_le_mass`; all removed. | Delete. Removes the extra notation and its API together. |

No `[simp]`, extensionality, instance, coercion, or notation registration is attached to these five declarations. Their names have zero occurrences in `website/scripts/lean_anchors.json` and `website/scripts/navigation_links.json`. The tail-definition dependency graph has no generated equation/instance users outside this family in the extracted constant list.

## Explicitly retain or defer other inspected safe candidates

These are not required for this bounded batch. Zero references alone are not the deletion criterion.

| Exact name | Decision and reason |
|---|---|
| `GinibreProducts.multiplierMassMatrix_polynomial` | Retain this round. It records the paper's local finite polynomial amplitude in zero-based matrix notation. More important to keep its precise matrix/polynomial interface than another version of an obsolete qualitative tail. |
| `GinibreProducts.regularMassMatrix_polynomial` | Retain this round for the same reason: explicit regular critical amplitude is a standalone paper formula. |
| `GinibreProducts.Limits.ActualModerateGraphSum.exists_presentation_class` | Retain. This expresses a constructive/isomorphism bridge from an arbitrary marked reduced map to the actual-class presentation; it has mathematical meaning beyond a scalar rewrite. |
| `GinibreProducts.Limits.ActualModerateGraphSum.literalActualMap_moderate_tail` | Retain. Its cutoff is uniform before `N,K,n`, all class charts and finite defect support. This is a stronger useful analytic interface than only the eventual bound instantiated in the main proof. |
| `GinibreProducts.mixedTraceMoment_eq_partitionSum` | Retain. Exact moment–cumulant identity for the model is a natural paper-facing interface, despite being a short wrapper. |
| `GinibreProducts.trivalent_local_color_cancellation` | Retain. Combines the actual independently summed color weight with scale cancellation; useful explanatory interface for the novelty calculation. |
| `GinibreProducts.Limits.reducedGraph_edge_le_three_defect` | Retain. Direct natural-defect formulation of the manuscript's reduced-graph size bound. |
| `GinibreProducts.Limits.reducedGraph_trivalent_vertex_card` | Retain. Direct natural-defect formulation `V=2h` in the trivalent case; independent paper fact. |
| `GinibreProducts.UniformAssembly.uniformlyCloseOn_of_finite_expansions` | Defer. It is an unused convenience wrapper around the more general truncation result; safe next-round candidate, but does not belong to the chosen local-mass/tail cleanup. |
| `GinibreProducts.ProfileComparison.mainTheoremStatement_of_common_profiles` | Defer. An unused global sufficient-condition interface; removable if the parent chooses to retire the unused common-profile route. Do not remove its lower common-profile comparison machinery merely because this final wrapper is unused. |
| `GinibreProducts.DefectTruncation.lowCutoff_nonneg` | Defer. Elementary corollary; retain with the cutoff API for now. |
| `GinibreProducts.DefectTruncation.lowCutoff_le_traceConnectedSum` | Defer. Elementary corollary of exact sum-plus-tail and tail positivity; retain with the cutoff API for now. |
| `GinibreProducts.Limits.ActualModerateGraphSum.markedSideData_faceLabels` | Defer. Definitional theorem, but exposes the face-label meaning of a canonical chart; construction-oriented API. |
| `GinibreProducts.Limits.abs_tsum_sub_le_of_probability_tail` | Defer. Unit-mass rewrite of the retained more general convolution estimate; removable independently, but no need to mix it into the finite chain API batch. |
| `GinibreProducts.Limits.mixedGraphSideSum_nonneg` | Defer. Basic positivity fact for an independently meaningful graph-side sum. |
| `GinibreProducts.Limits.normalizedGraphSideSum_nonneg` | Defer. Basic positivity of the actual normalized Riemann sum; not a duplicate definition to delete wholesale. |
| `GinibreProducts.Limits.literalEdgeModulus_nonneg` | Defer. Elementary positivity result for the quantitative modulus, whose definition is actually used in the trivalent limit. Do not cascade-delete the modulus. |

## Integration precautions

- Keep the exact weighted critical mass identities, the all-index coefficient envelopes, the quantitative literal-edge error, the trivalent leading-mass theorem, the original-count bridges, and all 447 selected declarations unchanged.
- The tail family occupies `ChainCriticalMass.lean:410–524`. Removing the whole obsolete family plus the five rewrite-only critical mass wrappers avoids leaving a disconnected API stub. Preserve `regularMassMatrix_total_bounds` immediately before it.
- Removing `chainSquareTruncation_tendsto` may make the two explicit `Mathlib.Order.Filter.AtTopBot.Finset`/`Prod` imports locally unnecessary. Do not automatically remove imports solely from local text: downstream files may have relied on transitive availability. Import cleanup can wait for targeted/full compilation evidence.
- Update the `ChainCriticalMass` module comment: its existing final sentence advertises square-tail truncations that this batch removes. Describe the retained genuine critical mass evaluations and finite matrix bounds instead.
- No production proof bodies need changing. This preserves the distinction between pruning unused API and weakening any theorem statement.
- Before mutation, recheck the deletion set against the latest extracted constant graph if another agent has edited these files; after mutation, compile the affected closure and rerun protected-signature/main-axiom audits through the parent workflow.

Fresh final check: the five-name cascade's reverse-reference closure is contained entirely in the proposed 25 names; all primary names are in the parent-provided safe set. No requested deletion relies only on a crude source grep, and no selected statement is proposed for removal.
