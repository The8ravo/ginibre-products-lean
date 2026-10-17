# Author refresh: statement and navigation mapping review

## Final proof-alignment addendum

This addendum supersedes the provisional composed mapping recorded below. Root confirmed successful targeted compilation of all four frozen final Lean modules (exit 0, no diagnostics). The four source SHA-256 values still match `finite-multiplier-frozen-sources.json` after annotation.

The general finite nonnegative multiplier class is now formalized with arbitrary fixed `c0,s0`, an arbitrary finite index type, and no bound on its cardinality or nonnegative weights. Lemma `chain-multiplier-convolution` is mapped to eight public proof declarations, all in namespace `GinibreProducts.Estimates.FiniteFussMultiplier`:

| Exact declaration | Final source location |
|---|---|
| `series_eq_monomials` | `Estimates/FiniteFussMultiplier.lean:196` |
| `total_mass` | `Estimates/FiniteFussMultiplier.lean:286` |
| `criticalMass_pos_of_series_ne_zero` | `Estimates/FiniteFussMultiplier.lean:318` |
| `normalized_nonneg` | `Estimates/FiniteFussMultiplier.lean:371` |
| `normalized_total_mass_of_series_ne_zero` | `Estimates/FiniteFussMultiplier.lean:391` |
| `normalized_bound_of_series_ne_zero` | `Estimates/FiniteFussMultiplier.lean:395` |
| `normalized_singular_coefficient_bound` | `Limits/FiniteMultiplierConvolution.lean:134` |
| `normalized_singular_convolution_uniform` | `Limits/FiniteMultiplierConvolution.lean:242` |

The mass and product-bound wrappers now take exactly the paper's nonzero-series assumption. The upper bound covers all degree pairs. The uniform relative-asymptotic theorem chooses the degree threshold before `K`, the finite type, and every allowed multiplier and its weights. Its raw leading term is the paper's exact prefactor, rather than a comparison up to a constant. The eight references are direct proofs of the lemma's separate conclusions and representation; the existing coverage rule therefore gives `direct-proof-and-specification`.

The earlier claim that the arbitrary-`c0,s0` assembly lacked a formal wrapper is no longer an active limitation. The ten provisional component associations were removed from this lemma, and the four selections used solely for those provisional associations were removed. Their other source declarations remain in the project. Existing bare-matrix and end-only `G_delta` notes retain their composed scope.

The actual corner-inclusive literal edge is routed through the general result by `Decorations/LiteralFiniteMultiplier.lean` and the updated `Limits/LiteralSingularEdge.lean`. The bridge identifies the actual multiplier series, verifies bounds `8,4`, and identifies the original critical amplitude. The map notes for the two literal singular-edge theorems now state this route and retain the distinction from bare-matrix and end-only interfaces. No extra Lean definitions were added by this mapping pass.

The paragraph ownership issue is resolved: the final parser binds `edge-split-subsection` to its own paragraph heading, with no equation number, and the display text “Separating the leading edge terms.” It no longer points to the previous equation.

Final annotation results:

- 454 selected real source declarations; no source-index diagnostics.
- 36 mapped statements and 167 explicit statement references; eight direct references for the general multiplier lemma.
- 115 symbol entries, 498 inline symbol links, and 71 equation links.
- Both statement and navigation annotation passes succeeded.
- Annotation removal recovers the approved author baseline byte for byte; no manuscript mathematics changed.
- Approved baseline SHA-256: `4e36fb7b5cea9b34be91a47c855148f5f6418c7097fc6544c99b560b3289f2a6`.
- Final annotated SHA-256: `23727e2a4da63a05516a4faeabd74d76df26c25c5dab5d9c76e1d9d34cc82b3d`.

Evidence is saved in `final-mapping-annotation-results.json`, `qa/annotation-preservation.json`, and `qa/navigation-preservation.json`. This final mapping pass did not edit ROOT or frozen Lean source, rebuild the proof index, generate the paper, package artifacts, or run full tests; root owns those integration checks. No general-multiplier research item remains in the current navigation map; the distinct Berry–Esseen-rate item is preserved.

## Initial audit record

The following record describes the provisional mapping before the new general API was implemented. Its former unformalized-wrapper finding is superseded by the final addendum above.

Reviewed `author-input.tex` against `before-standalone.tex`, the current annotation scripts and maps, and the real Lean source under `C:/Users/Guangyi Zou/Desktop/product RMT`. Author source, PDF, and ROOT were not edited by this reviewer. After the initial read-only audit, the integrating agent assigned the minimal SITE script updates below.

## Findings and disposition

| Finding | Evidence and effect | Disposition |
|---|---|---|
| The new `chain-multiplier-convolution` statement had no mapping. | The author adds Lemma 4.4 at lines 1668–1697. Statement annotation would stop at this unmapped statement. Its full arbitrary-`c0,s0` finite-mixture form is not an exported Lean theorem. | Added a **composed** mapping to ten real components, including four newly selected declarations. The common correspondence note explicitly records the unformalized assembly and the restricted scope of specialized literal-edge wrappers. |
| `positive-kernel-split` has become an alias on `chain-matrix-inverse`. | Both labels now identify Proposition 4.2. Previously they identified two statements. | Existing annotation logic already takes the union of mappings for all statement labels. It correctly retains all 16 references on the merged proposition. Added an explicit merged-proposition scope note; no duplicate statement or synthetic declaration was introduced. |
| `decorated-edge-leading-bound` was removed. | It remained an equation entry in `navigation_links.json`; `annotate_navigation.py` would reject the absent target. The author now cites `singular-entry-bound` from the decorated-edge lemma. | Removed the obsolete equation entry and recorded the normalized end-chain specialization in the surviving `singular-entry-bound` correspondence note. No surviving definition was deleted. |
| The coefficient notation changed from `m_u,m_v` to `p,q`, with `r,s` in the new normalized array. | The existing coefficient-operator symbol map had seven literal occurrences in the previous snapshot and zero in the new one. | Kept the historical spellings and added `[u^p v^q]`, `[u^r v^s]`, `b_{K,p+q}`, and `b_{K,n-r-s}`. Updated relevant degree correspondence notes. |
| Both appendices moved into the body. | `uniform-fuss-estimates` is now Lemma 4.3; `side-convolution-bound` is now Lemma 5.3. `uniform-coefficients-appendix` is absent. `face-convolution-appendix` is retained as an alias on Lemma 5.3. | Existing Lean statement mappings remain applicable. Updated the actual-manuscript appendix assertion in `test_generate_paper.py` to derive the expected appendices from the canonical baseline. Synthetic parser tests for alphabetic appendix numbering remain valid. Root separately updated the frontend assertion. |
| `edge-split-subsection` changed from a subsection to a paragraph label. | Before the parser repair, the label incorrectly resolved to the preceding equation `decorated-edge-positive-split`, number 4.18. The source has a valid label after the paragraph heading. | Reported to root, which is repairing paragraph-heading ownership in `generate_paper.py` and adding a semantic regression. This was outside the assigned map-file ownership. |

All findings above concern correspondence or navigation. They do not establish a mathematical error in the author's proof.

## Classification and exact source scope

- **Direct theorem proof:** The main theorem keeps its existing direct proof/specification mapping. The author theorem environment is byte-identical between the two snapshots. The real declarations are `GinibreProducts.mainTheorem` and `GinibreProducts.mainSupremum` in `GinibreProducts/Main/Theorem.lean`, lines 18 and 23.
- **Composed statement mappings:** Chain coefficient bounds, the merged matrix/split proposition, the uniform scalar coefficient lemma, and the decorated-edge lemma remain compositions of distinct exact source results. All selected references for these affected statements have `component` roles, so coverage conservatively classifies them as `composed-formal-components`.
- **New composed mapping; general wrapper unformalized:** Lemma 4.4 has scalar coefficient and mass identities, finite-sum identities, and genuinely general convolution/error theorems as components. The normalization of every arbitrary nonnegative finite mixture and the product envelope for every fixed `c0,s0` remain manuscript-level assembly steps. No exported declaration packages this full class. In particular, `shiftedFussPower_weightedCoefficient_bound` has the narrower hypotheses `t ≤ 4` and `ν ≤ 8*(K+1)` and is not claimed as an exact wrapper for the new statement.
- **Direct inequality within an existing component mapping:** `GinibreProducts.side_convolution_estimate` in `Estimates/SingularFaceBound.lean:344` directly proves the literal ordered side-assignment inequality with absolute constant 1024; `nat_mul_mixedFaceConvolution_le` at line 313 proves its convolution representation. The author's move and expanded proof do not change that mathematical interface. The unchanged map retains both component roles, so the coverage status is conservatively composed at the whole-lemma level.

The ten selected components for the new multiplier lemma are:

| Real declaration | Source location | Exact input supplied |
|---|---|---|
| `GinibreProducts.uniform_fuss_power_estimates` | `Estimates/FussBounds.lean:253` | Uniform scalar coefficient and tail estimates, with arbitrary real `c0` and positive `K`. |
| `GinibreProducts.tsum_normalizedFussPowerCoefficient` | `Estimates/FussBounds.lean:266` | Unit mass for each normalized unshifted Fuss-power coefficient sequence. |
| `GinibreProducts.Decorations.shiftedFussPower_criticalMass` | `Decorations/SideFiniteFactors.lean:360` | Exact convergent mass for arbitrary nonnegative monomial shift and Fuss power. |
| `GinibreProducts.Decorations.shiftedFussPower_weightedCoefficient_exact` | `Decorations/SideFiniteFactors.lean:388` | Exact normalized coefficient identity at an arbitrary shifted index. |
| `GinibreProducts.bivariateWeightedTerm_finset_sum` | `Series/ChainCriticalMass.lean:100` | Coefficient additivity for finite sums. |
| `GinibreProducts.bivariateWeightedMass_finset_sum` | `Series/ChainCriticalMass.lean:113` | Mass additivity for finite sums with summable component coefficient arrays. |
| `GinibreProducts.Decorations.bivariateWeightedTerm_mul_range` | `Decorations/BivariateCoefficientConvolution.lean:40` | Exact bivariate coefficient convolution formula. |
| `GinibreProducts.Decorations.bivariateWeightedTerm_mul_fussPsi_bound` | `Decorations/BivariateCoefficientConvolution.lean:174` | Total-length bound for any multiplier already satisfying a product envelope. |
| `GinibreProducts.Limits.psiCoefficientConvolution_error` | `Limits/SingularEdgeConvolution.lean:109` | Uniform relative error for any nonnegative array with exact mass `W` and envelope `C*W`; it requires those hypotheses as inputs. |
| `GinibreProducts.Limits.raw_singularWeight_error` | `Limits/SingularProductAsymptotic.lean:42` | Conversion between `(n+1)^(-3/2)` and the positive raw power `n^(-3/2)`. |

The four newly selected declarations are the two arbitrary-shift identities and the two finite-sum identities. No Lean source was changed. The mapping note explains the common error choice `L=2(M+1)^2`, with `x,y ≥ L+M`; this uses the existing error theorem and does not add a new formal theorem.

## Completed edits

Only these assigned SITE script files were edited:

1. `scripts/lean_anchors.json`: new composed lemma mapping, four additional real declarations, merged-proposition scope note, refreshed degree names.
2. `scripts/navigation_links.json`: obsolete equation target removed; retained normalized bound note and coefficient notation spellings refreshed.
3. `scripts/test_generate_paper.py`: current-manuscript appendix expectation derives from the canonical source.

`annotate_manuscript.py`, `annotate_navigation.py`, `audit_statement_coverage.py`, and `audit_navigation_coverage.py` need no logic change for the new statement/alias structure. Their existing role handling produces the intended composed status for the new mapping.

## Checks and integration follow-through

The source-level dry run passed with:

- 6 sections, 36 numbered statements, and 25 proofs in the new author snapshot; 135 labels; no parser reference diagnostics.
- 450 selected source declarations, no missing-file/declaration/label diagnostics, and no unretained module diagnostics.
- All 36 statements have explicit reviewed mapping notes and references; expected statement annotations total 169. The merged proposition has 16 references; the new multiplier lemma has 10.
- All 115 symbol entries retain valid source targets and valid scope labels; 71 equation navigation targets remain, all valid.
- All seven hash-guarded unlabeled display targets survive with exactly the same formula hashes.
- Added label: `chain-multiplier-convolution`. Removed labels: `decorated-edge-leading-bound`, `uniform-coefficients-appendix`.
- The main theorem environment is byte-identical between author snapshots.

Root subsequently reported that statement annotation completed successfully with 169 references and 450 selected declarations. Final paper generation, navigation annotation, source/hash coverage reports, packaging, and browser checks belong to the integration pass. No Lean compilation or new mathematical proof was performed by this mapping reviewer.

Regenerate current `qa/annotation-preservation.json`, `qa/navigation-preservation.json`, `qa/statement-coverage.json`, and `qa/navigation-coverage.json`; their old statement numbers, aliases, source hashes, and counts describe the preceding source. Historical `qa/repeat-audit/*` evidence should remain tied to its frozen baseline. `qa/estimates-notes.md` describes the earlier appendix move and should be treated as historical or superseded by the author-refresh report; it is not an accurate description of the latest layout.

Snapshot SHA-256: author `77f3660f80577e1177095fa8fb7cbd0e915d4ffdf70c6ee650b96e751884f794`; previous `57d1fffd4d7d4a2b887b228e9f9a8f872ce810b8d15a153bcac45ac9220942b5`.
