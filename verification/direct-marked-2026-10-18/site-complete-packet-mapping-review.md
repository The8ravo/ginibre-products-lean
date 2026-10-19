# Complete packet production mapping review

**Freeze pass.** Independent read-only review of the seven newly linked production targets in four modules and their changed reconstruction/correspondence notes. The earlier 31 targets were not re-audited. No Lean or website production file was edited by this reviewer.

## Bound identities

| Artifact | SHA256 |
|---|---|
| Canonical manuscript | `2eb63bb987a48d73883ee6ef2b8e5689da51c52d18d52f9fb6fbf92b923ac7cc` |
| Annotated manuscript | `d724ea7c2da6b064c68f521b9a5fe13ed8da135010228db08957db5322a01de5` |
| `lean_anchors.json` | `3ffe34d0a707b1ed9954c46256163bb94dacbd5f68f13c29c60eaecc30308964` |
| `navigation_links.json` | `5da5e21594b26fd9ebad569d17bd2e3b359cfcc8704d591083d5fe86f30eb5bb` |
| `dist/proof-data.json` | `ae0318af0780735b7d45539d771ac7275f3f4c57669da7332575d989113cd2bf` |

The source index has 580 modules; generated paper data has 431 Lean anchors. All seven new fully qualified targets resolve. All four production file hashes and corresponding source-index module hashes match `site-complete-packet-links.json`:

- `RetainedCornerForestCounting.lean`: `130f9c36de0135cd0284ac7530e6a69d399e12b40b5fc680a844f802cfe1c5bf`.
- `RetainedTracePacket.lean`: `b4ee37ca2a8929dca27609aa289b58d31ab4f9125dc08167c62d73d7e8471867`.
- `RetainedTracePacketCounting.lean`: `61041f834edcc0fcc49212306f44cbde075790acec650ab29403b27bdefb55f2`.
- `RetainedTracePacketEquiv.lean`: `533cd9fec6ff0b8a46059f9b93e7861b6f77664961106678f411bf48c74cc81f`.

For all four, normalized production bodies are byte-identical to the independently reviewed staged bodies after removing import lines; the production changes are import rebasing and line-ending normalization. The semantic inverse/count review in `site-complete-packet-review.md` therefore applies unchanged.

## Seven target checks

1. `GinibreProducts.Ribbon.RetainedTracePacket.Packet` remains an independent carrier containing actual edge-word plans plus forest contours and literal fixed-corner mark occurrences. Its website role is `definition`; it does not disguise an original matching or assumed fibre identity inside that carrier.
2. `GinibreProducts.Ribbon.TraceRetainedClassFibre.fibreEquivPacketAt` is the genuine original retained-class fibre equivalence, with both inverse identities proved.
3. `GinibreProducts.Ribbon.TraceRetainedClassFibre.fibreEquivPacketAt_matching` proves that the equivalence preserves the exact original matching.
4. `GinibreProducts.Ribbon.TraceRetainedClassFibre.card_fibre_eq_card_packetAt` gives its cardinality identity.
5. `GinibreProducts.Ribbon.RetainedTracePacket.natCard_fibre` gives the actual original fibre count as the finite sum over realized edge-word plans and face-compatible corner grades of locally pointed corner coefficients.
6. `GinibreProducts.Ribbon.RetainedTracePacket.natCard_packetAt` is the corresponding independent packet count. Its finite plan support is justified by the established bijection, not by assuming the target count.
7. `GinibreProducts.Ribbon.RetainedCornerForestDecoder.natCard_packetAt` gives the exact fixed-plan corner-grade count; mark multipliers use each prescribed corner's own grade rather than a whole-side/whole-face grade.

## Changed notes and roles

The reconstruction statement and `exact-marked-coefficients` formula now correctly state that the full independent matching-fibre bijection and finite locally pointed count are proved. They no longer repeat the obsolete claim that this whole packet bridge is missing.

They remain `component` correspondences to the paper's compressed end/block decoration expression, with the explicit note that this form composes the independent plan count with local chain-series identities. This distinction is accurate: `natCard_fibre` does not literally have a multivariate `H_delta` or transfer matrix in its signature. The positive regular/singular formula similarly links the exact direct count with the actual local split/nonnegativity theorems, without pretending a single new exported declaration already states the entire compressed formula.

The fixed-plan series formula correctly links the local count and derivative identities. The current generated reconstruction statement includes the composed-correspondence note. Diagram-function and normalized-sector symbol entries point to the actual retained fibre and its direct count, and retain the distinction between exact enumeration and subsequent asymptotics.

The `direct-retained-graph-global-formulas` research-scope entry has been narrowed to analytic estimates. It explicitly leaves the general direct per-graph coefficient envelope, moving Riemann limit and individual retained-graph asymptotic at proved-local-component scope. The current generated fixed-graph-limit note also distinguishes its structural criterion from the further analytic assertions. No new complete analytic theorem is claimed.

**No actionable statement/role mismatch remains in the reviewed seven targets and changed notes.** This correspondence freeze does not replace the final full Lean closure run, axiom audit or final verification certificate.
