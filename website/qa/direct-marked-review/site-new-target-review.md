# New production-target correspondence review

**Freeze pass.** Read-only audit of the 31 newly linked declarations in 12 production modules, limited to the additions and changed scope notes. No production file was edited by this reviewer. All 31 qualified names resolve in the current 570-module source index, and all 12 source-file hashes match `site-final-linked-targets.json`. The parser's raw-byte/CRLF repair does not alter a Lean statement.

## Bound artifact identities

| Artifact | SHA256 |
|---|---|
| Canonical manuscript | `2eb63bb987a48d73883ee6ef2b8e5689da51c52d18d52f9fb6fbf92b923ac7cc` |
| Annotated manuscript | `478ccb4be7a0f3cce6f2e2e0543598ccd33c9f8f4cb0a60099efb7b28b103f54` |
| `lean_anchors.json` | `3434e56ac43a6b0bdb41a60b329b85f989e220196a3f7d807870a98c02543b48` |
| `navigation_links.json` | `927f692ba53ab679f24a745abd2e214b7f18072ba8b62d2fef51822374e30e82` |
| `dist/proof-data.json` | `329fae8ef0c4efd5debd1cd5f9d86f685d9aee218b447c65e80eb003561f59eb` |

The exact 31-name and 12-source-hash inventory is `site-final-linked-targets.json`; it was checked against production files and the source index rather than inferred from staged filenames.

## New declarations and corresponding claims

- **Fixed marked corners**: `natCard_pointedCorner_eq_coeff_derivative` genuinely counts the actual fixed-corner contour by the coefficient of `X * derivative` of its own factor. `FixedCornerPointings` and `natCard_fixedCornerPointings` retain every contour and peak occurrence and give the product of the specified corner grades. Their `component` links to the whole graph product/reconstruction are correct; they do not prove a complete graph packet count.

- **Uniform marked coefficients**: `marked_corner_coefficient_atom_bound` and its actual `sideFactor` specialization preserve the exceptional degree-one upper-turn atom and the factor d/(K+1). The own-index shifted asymptotic and actual `sideFactor` specialization prove a relative error at most 40/n, uniform in K, admissible exponent and shift, for n>=2 in the literal corner form. This matches the new marked-corner lemma. The abstract shifted theorem has d<=K+1, which contains the manuscript's 1<=d<=K regime. No fixed-K asymptotic is substituted for a uniform one.

- **Marked bivalent and leading graph mass**: the color mass is a finite sum over actual pairs of `EndChainData`; it is not just a freely declared color polynomial. Its four-case identity, equality to the cubic color polynomial and summed mass are exact. The graph weight uses the actual retained end-chain carrier and genuine cyclic corner incidences. The indexed-corner identity assumes distinct supporting vertices, and the leading theorem assumes degree2 exactly at marked vertices and degree3 otherwise. The corrected shared note now states these restrictions explicitly. In particular the optional one-corner-per-vertex carrier is not advertised as the general W_delta model when marks share a supporting vertex. The factorization/leading evaluation links remain components of the full manuscript identity, which also identifies its all-block decoration carrier.

- **Leading retained graph structure**: `RetainedMarkedMap.edge_eq_leading_iff` is on the actual retained marked map, with E=3h+s iff all face-mark supports are distinct bivalent vertices and every higher vertex has degree3. `vertex_eq_leading_of_edge_eq` gives V=2h+s. These are accurate structural components, not fixed-graph coefficient limits.

- **Actual retained reduction and presentation**: `classIndex_eq_of_concrete_reduction` accepts real leaf-pruning and partial-suppression histories with exact indexed marks and a genuine flag-map chart. It assumes no desired class equality as input. `presentedMatchingEquiv` and its cardinality theorem identify the actual fibre with the same original matching plus its unique retained-core chart. Forest decoder `mark_corner`, `markPositionEquiv`, extraction/decode equality, and marked chain-subdivision recovery have the precise scopes in `site-new-packet-scope.md`; production hashes for the three earlier frozen packet files are unchanged. Current notes expressly avoid claiming the still-missing full independent packet/count equivalence.

- **Direct integral**: independent subreview confirms that `RetainedGraphIntegral.sideFace`, `domain`, `density`, `integral`, `side_card`, `integral_eq_setIntegral`, and `integral_scale` match the new formula: all 2E genuine side coordinates, actual face incidence, positive face residuals with exponent -1/2, edge-sum exponent -3/2, and normalization (4pi)^(-s). The Lebesgue scaling exponent is (E-s)/2. Definition links now point to this own direct integral, not the older omitted-coordinate marked-side integral. `dy` links to the actual integral/side cardinality, with the correct all-coordinate title.

## Remaining limits are stated honestly

The reconstruction equation, decorated whole-graph series, general graph coefficient envelope, new face convolution, moving lattice-sum limit and individual retained-Gamma limit are still component correspondences. None of the 31 new targets proves all these global statements merely by having an `Equiv`, an integral definition, or a leading local mass. The new direct integral definition/scaling does not prove integrability, continuity or a coefficient limit; the current notes say so explicitly. Lean's real Bochner integral is totalized, so its nonnegativity alone would not prove finiteness or strict positivity; no new mapping makes that claim.

The unchanged unconditional main theorem and aggregate defect-summed tail bounds retain their earlier valid proof links. This review neither repeats their unchanged audit nor equates their internal fully suppressed argument with the new individual direct-Gamma proof.

**No actionable statement/role mismatch remains in the bound configuration bytes.** This is a semantic correspondence review, not a replacement for the fresh full Lean closure run or its verification certificate.
