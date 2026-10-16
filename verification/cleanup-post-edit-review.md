# Post-cleanup fidelity review

Refreshed source snapshot: **2026-10-16T04:05:19.153758+00:00** (2026-10-15 in America/Los_Angeles), after residual batch 12. Stage: `C:/Users/Guangyi Zou/Documents/Codex/2026-10-14/tr/work/GinibreProducts`. Lean baseline: the verified pre-cleanup production sources at `C:/Users/Guangyi Zou/Desktop/product RMT`. Module-relative references below are under the stage's `GinibreProducts/`, except the root and `Audit/` files.

**Finding: no changed mathematical target, weakened final assumption, missing Gaussian integrability route, or new proof-trust mechanism was identified.** This refresh independently compares sources and public interfaces, traverses imports, scans the retained closure, and verifies the latest cleanup's exact edits. No compiler, build/checker, migration helper, Git operation or live progress checkpoint was run/read. No Lean, build input, checkpoint or Desktop file was edited by this reviewer. Only authorized review artifacts were updated. **Final fresh verification of the frozen 531-module closure and both closed targets remains pending.**

## Fixed target and actual proof route

- `Main/Theorem.lean:17–23` is byte-identical to the verified baseline, SHA256 `710433484D6C9C2F5F453133F8FA735497DFD0DE343A139DB92AE6B88B405D77`. `mainTheorem : MainTheoremStatement` and `mainSupremum : MainSupremumStatement` retain no supplied reconstruction, count, estimate, or tail premise.
- `Model/Definitions.lean:21–87` and `Model/WindowSupremum.lean:18–87` remain byte-identical. They use independent standard real Gaussian coordinates (`gaussianReal 0 1`), entry scaling by `sqrt(N)⁻¹`, increasing factor order, `PPᵀ`, unnormalized matrix trace, the exact λ and α formulas, and the same-dimension one-factor Wishart comparator. The natural floor equals the manuscript integer floor on the relevant positive arguments. Positive sublinear factor sequences, each fixed positive trace count, and the full closed positive compact power window retain their exact quantifiers and one dimension threshold for every admissible power vector. The finite supremum has the explicit empty-window value zero.
- `Main/TargetEquivalence.lean:22–29` retains the same target definition and equivalence. Only its two proof-status comments differ from baseline. `Model/Scales.lean`, `ScaleAsymptotics.lean`, `ScaleComparison.lean`, `MatchedWindow.lean`, `WindowAsymptotics.lean`, `Main/TraceTransfer.lean` and `Main/CumulantTransfer.lean` remain identical after newline/BOM normalization.
- The **bodies** of `Main/ActualPositiveCounts.lean`, `Exceptional/ActualCycleCounts.lean`, `Main/ExactCountReduction.lean`, `Main/DefectTruncation.lean` and `Main/FullTraceTransfer.lean` remain byte-identical. In particular, `positiveDefectCounts` at 21–29 constructs its count field by the actual original-matching/packet equivalence and packet cardinality. `ActualCycleCounts.oneFaceCycleCount` and `twoFaceCycleCount` at 22 and 34 use actual finite cut-fibre equivalences. The conditional analytic reduction's count inputs are still discharged by these unconditional suppliers in `mainTheorem`; none was moved into its assumptions. `Audit/MainCompletion.lean` remains unchanged and retains both closed examples and both axiom-print commands.

## Closure and real Gaussian integrability

Independent traversal still gives **528 Main dependencies and 531 modules including the library/audit roots**, compared with 543 baseline default imports. No new module entered the retained closure. The twelve omitted default modules are the same optional model/interface/example/test and old audit modules, all outside Main's 528-module closure. In particular, omitting the old optional `Probability.Integrability` and `Model.Wishart` imports does not remove their necessary mathematical roles from the actual proof.

The retained integrability route remains explicit:

1. `Probability/GaussianPolynomial.lean:540–567` defines `finiteGaussianLaw`, proves its actual coordinate marginals and `finiteGaussianCoords_iIndep`; `integrable_evalRealGaussianPolynomial` at 833–843 proves integrability of every finite real polynomial under that law.
2. `Probability/RealWick.lean:94–103` proves `integrable_coordinateProduct`; `integrable_model_coordinateProduct` at 209–212 specializes it to the exact model measure.
3. `Probability/TraceWick.lean:137–143` proves integrability of every labelled mixed-trace term and uses those proofs in `integral_finsetSum` at 159–177.
4. `Cumulants/TraceCumulants.lean:135–141` proves `integrable_traceSubsetIntegrand`, including the empty subset, and 182–188 identifies the full subset moment with the actual `mixedTraceMoment`.

All these modules, including `WickMatching`, are still Main dependencies. `RealWick`, `TraceWick` and `TraceCumulants` remain byte-identical; `GaussianPolynomial` and `WickMatching` differ only in newline/BOM representation. The actual Gaussian expectation was not replaced by a combinatorial definition or by an unsupported totalized-integral argument.

## Cleanup and proof-trust checks

Relative to the verified baseline, **234 retained files differ in bytes; 199 differ after newline/BOM normalization**. A declaration inventory still finds exactly three deleted private helpers—`Euler.invariant_pow`, `TracePositiveWordPlan.pairedStart_eq`, `WordLevel.rawLevel_flag`—and no added named declarations. These helpers have no registration attributes and no remaining lexical references. No public count supplier, inverse law or final reduction was removed.

The same two proof-valued declarations change from `def` to `theorem`: `SuppressionSubdivisionExtraction.intervalEndpointAlgebra` and `TraceForestExpansion.expansionBlockLengthEq`. Their proposition types are unchanged; `EdgeEndpointAlgebra` remains explicitly a `Prop`. Header changes remain unused-binder renamings and helper argument omissions, including the previously reviewed unused `BoundaryGap` proof argument and its callers. Such helper interface changes are distinct from the unchanged final theorem assumptions. Proof scripts retain their substantive constructions, with smaller simplification lists and removal of redundant tactics; this source review does not substitute for elaborating the final edits.

**Batch 11 was checked by exact reversal:** the current hashes of all seven changed files match their applied manifests. Reversing precisely the 25 inserted declaration-local `omit` directives (five non-Ribbon and twenty Ribbon) recovers all seven pre-batch file hashes byte-for-byte. Thus that batch changes neither formulas, explicit arguments, proof bodies, attributes nor documentation. The genuine positive-`K` assumptions on matrix-letter statements remain; phase-only helper statements omit only unused instances.

**Batch 12 was checked independently by exact reversal as well:** `Limits/LiteralFixedGraphComparison.lean:36`, `continuousOn_literalTrivalentGraphProfile`, adds only `[DecidableEq P.Pair]` to an existing declaration-local `omit`. The unique replacement matches manifest `cleanup-residual-12-applied-max.json` (SHA256 `27F7DC148D1104EBFD609C2204BFB070A91316BAFA7BCA98F76F40277FD5DF1A`). Its current source SHA256 is `2DACF5860D2225BCF954AEB5D655DFA0523F88A85F7549CC9D01BB722F5DC196`; removing exactly that added instance text recovers `58D42D7787D4019578DFDD29D4207550F6D09BE17DA829F61EBFA0C85416CFCA`. The stated proposition, proof body, explicit arguments, attributes and callers are unchanged. Only an unused implicit instance parameter is omitted. This file is outside the 52 selected website-anchor sources, so their source fingerprint and line references do not move. The final model, unconditional suppliers and all 19 manuscript correspondences remain unchanged.

A nested-comment/string-aware scan of all **531 retained sources** found zero `sorry`/`admit`/`sorryAx`, axiom declarations, `native_decide`, unsafe/opaque replacements, `implemented_by`/`extern`, kernel-check/reducibility overrides, environment-generating metaprograms, or disabled-linter options. The only `axioms` matches are the two intended `#print axioms` audit commands. Ordinary `noncomputable` sections and definitions do not bypass proof checking. The five pre-existing `quotPrecheck false` settings are unchanged from baseline: pinned Lean's `Lean/Elab/Quotation/Precheck.lean:30–33` describes that option as eager notation/name analysis, not kernel verification. No new trust or warning-suppression mechanism was identified.

## Fingerprints and manuscript identity

| Current source | SHA256 | Baseline comparison |
| --- | --- | --- |
| `Main/Theorem.lean` | `710433484D6C9C2F5F453133F8FA735497DFD0DE343A139DB92AE6B88B405D77` | Byte-identical |
| `Model/Definitions.lean` | `FFDCAEF83913BB6CA1F7A524A8E84E669B68B78233E3048A6A5E4651CF62A46F` | Byte-identical |
| `Main/TargetEquivalence.lean` | `5D39ED34559474171D2E2ECAE0EAC1F62AB3997E0F60D59E08CCE001D4EA227E` | Two comment changes |
| `Model/WindowSupremum.lean` | `A1A94D1B78E1B0EE490D9C4433B4E0ABBC0523C6EA62213AED5957382DEC3994` | Byte-identical |
| `Audit/MainCompletion.lean` | `E08924E48AB8E8FB7B6E8739C606A5F65F989F1A34111A6A49F2B3F8E1DED54A` | Byte-identical |
| `Main/ActualPositiveCounts.lean` | `5C52F2B622D6264DF4AA872EC6FD7E91A201DE6CE4753AA5F2E05301F156E28C` | Byte-identical |
| `Exceptional/ActualCycleCounts.lean` | `776155A3DCB94D76E6214D0A62C8305A6CCC9CD97C6B55B6D7450B48A3D4AAC8` | Byte-identical |
| `Cumulants/TraceCumulants.lean` | `CFCF6B6499EC18294C43CA4D6F64EA28BFFA08929E3B55FDA13AF207DE796315` | Byte-identical |
| `Probability/TraceWick.lean` | `4F560BB86418F82F275E114276401B1894DC813D022B099085EC6ACC7B4E6561` | Byte-identical |
| `Probability/GaussianPolynomial.lean` | `1E650CB871C1C2181CA93CFF53F170C0B887D28E82EC32271A1A7E5F5524E99F` | Normalized text identical |

Frozen 531-source closure fingerprint: `1BD1202F7FC0544800475899632F8C986AF9F73DD95C458322194E82CF1F6DD4`. Format: SHA256 of UTF-8 sorted `module-name SPACE uppercase-source-SHA256 NEWLINE` rows, including the trailing newline. This records sources only, not fresh objects.

The current Desktop `product RMT.tex` is the authorized annotated version, SHA256 `3A6BC9AD48CAC8F26EF4A6DCAAAFDA923CD4B0637443257A71F15FA2FA89614A`, identical to the website owner's annotated copy. Independently removing only its marked reference/macro blocks recovers the original unannotated bytes exactly, SHA256 `D097105515674BBD44B86A4F3CDCD91AE1D4AD34C38B381EAB38711B54A1D0A2`. The mathematical text and original numbering are unchanged. The refreshed `statement-correspondence-review.md` preserves the distinction between definitions, component proofs and direct closed exports for all 19 numbered statements.

This scoped source review finds the mathematical target and proof route preserved. Final release-level kernel certification remains the mandatory fresh 531-module build and closed-target/standard-axiom audit.
