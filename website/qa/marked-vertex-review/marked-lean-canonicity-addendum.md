# Retained marked-class canonicity addendum

The two frozen modules close the only formal-coverage boundary identified in the initial statement audit. No new mathematical or statement mismatch was found.

`MarkedSuppressionNaturality.lean` proves that the surviving flag carrier is exactly the set of original flags supported at a higher vertex or a marked vertex. Two completed partial suppressions therefore have equal carriers. The boundary first-return construction then gives a three-involution isomorphism preserving the literal indexed marks and face directions. This proves `MarkedFlagSuppressionReduction.order_independent`; arbitrary standard charts descend to the same genuine retained quotient class.

`TraceRetainedMarkedNaturality.lean:60–119` compares arbitrary `D E : TraceRetainedMarkedCore K n M hK hn`. The theorem does not require a common pruning. Core-pruning comparison preserves the contracted original corners; `corePeakMark_naturality` identifies their actual start flags. Pulling back the second suppression history makes the two high-or-marked carriers comparable. The resulting marked isomorphism commutes with the original surviving-flag inclusions and preserves endpoint roles. `edgeCount_eq` and `retained_standardCharts_class_eq` then give intrinsic size and standard-chart class equality. Thus the choice of tree pruning, partial suppression order, or label chart does not change the retained marked class. The statement adds no reconstruction or uniqueness hypothesis.

The frozen source SHA-256 values are:

| Source under `lean/GinibreProducts/Ribbon/` | SHA-256 |
|---|---|
| `MarkedSuppressionNaturality.lean` | `389E1C6B92133DA4BBC4EC671747040FAC7B5A66358407C92E5ADBB67D2B2EEF` |
| `TraceRetainedMarkedNaturality.lean` | `45F6D369F3D8A4C32E835D372E4525D919FE7FF0352B91E8ED635F0B08B43B46` |

I independently checked the second source with Lean 4.32.1: exit zero and no diagnostics (`verification/marked-lean-canonicity-trace-check.log`). I then checked `lean/Audit/MarkedCanonicityStatementAudit.lean`: exit zero, with precisely these three axiom targets:

- `MarkedFlagSuppressionReduction.order_independent`;
- `TraceRetainedMarkedCore.exists_markedComparison`;
- `TraceRetainedMarkedCore.retained_standardCharts_class_eq`.

All three depend only on `propext`, `Classical.choice`, and `Quot.sound`; no custom axiom or `sorryAx` occurs (`verification/marked-lean-canonicity-axioms-check.log`). The source, checked library, audit file, and log hashes are recorded in `verification/marked-lean-canonicity-sources.json`. These checks certify the declarations and assumptions just described; they do not replace the separate fresh build of the full manuscript dependency closure.
