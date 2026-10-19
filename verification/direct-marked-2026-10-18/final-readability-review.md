# Readability review of the direct marked-graph revision

## Final installed source: checks closed

Reviewed installed canonical source: `sites/ginibre-products/scripts/manuscript-baseline.tex`, SHA-256 `2eb63bb987a48d73883ee6ef2b8e5689da51c52d18d52f9fb6fbf92b923ac7cc`. The standalone original TeX has SHA-256 `d8b0f97598c6308171a075346703a3c2d484c8035c5565f330fdd4748749accf`.

All five local findings listed below are now resolved in the installed source:

- Both coefficients in the scalar convolution proof are `[z^n]`.
- The temporary `q_r`, `m_σ`, and two edge-side counts are explained where used.
- A side is explicitly indexed by its preceding retained corner when Section 5 uses this identification.
- The abstract no longer calls the actual leading marked graphs trivalent.
- The Section 5 opening explicitly requires the `s` marks to lie at distinct bivalent vertices.

No further readability or notation issue was found in this final check. The body explicitly keeps every marked vertex, includes marked bivalent vertices in `E,V`, and treats `ζ_r` as a retained corner. Original marks are restored in those prescribed corners. The absence of a second graph does not remove the marked points.

The second graph `S`, hatted diagram function and marks, full-contraction definitions, side lattice `Λ`, and whole-side mark multiplier are absent. There is no new persistent `C(z)` or alternate named pointing series. The recurring graph product uses the existing `H` with its prescribed marks in the subscript; temporary side/marked-corner lengths remain local to coefficient estimates. The legitimate reversed-matrix and matched-power hats remain.

Compared with the old canonical source `f005eb12584e5888b8d99071e4de7faa2b6c647db68438e24b81cd0944108a43`, the same marked graph now appears in its counting definition, reconstruction, estimates, fixed-graph limit and final sum. This removes the reader's need to switch graph spaces. The current original PDF has 32 pages, versus 33 in the preceding checked version; its SHA-256 is `8ffa772cdaaf073c5d2663f17388f078045a744ed27f906ed72865672cfc8f52`. Page count here was confirmed from PDF metadata; this editorial pass does not claim a new visual inspection.

The main-theorem block remains byte-identical, with SHA-256 `7a4ba02f0b3dd7a753f3f0a30c8fa8d68d5bdd251870d15aa3bf3c18c67adf72`. The final static scan found no duplicated labels, unresolved references, obsolete auxiliary objects, or scalar/bold coefficient mismatch. Exact results are in `readability-static-final.json`.

Verdict: the requested simplification is readable and internally consistent at the editorial/notation level. No outstanding editorial finding remains in the reviewed scope. Mathematical proof closure and Lean coverage remain separate audits. No production file was changed by this reviewer.

## Earlier candidate review: preserved history

Initially reviewed candidate: `proposed-baseline.tex`, SHA-256 `432642d8c620ead6b9fb7cd9ed3c541e771fbb2d6fb8c9ae53ad79e4c36b3bc7`. The findings and checks below describe that earlier candidate; the final installed-source review above supersedes its open-fix status.

Scope: the changed proof outline, Sections 2–6, notation interfaces, and the nine current TikZ sources/captions. This is an editorial and notation review, **not** a mathematical proof certificate or a new rendered-PDF inspection. No production file was changed.

## Historical findings: now resolved

1. **One-variable coefficients were accidentally made bold twice.** In the proof of `side-convolution-bound` (current lines 1167 and 1172), change both `[\mathbf z^n](1-z)^{-c}` to `[z^n](1-z)^{-c}`. That lemma has one scalar variable `z`; the bold notation is reserved for the vector of face variables.

2. **The local side counts need one sentence after the deletion of the side lattice.** The display `decoration-coefficient-bound` now introduces `m_σ`, `m_e^u`, and `m_e^v` without defining their roles. Replace its current closing sentence with:

   ```tex
   Here \(q_r\) counts the color-\(K\) corners supplied at
   \(\zeta_r\). The count \(m_\sigma\) comes from the edge on side
   \(\sigma\) and its assigned unmarked corner; write
   \(m_e^u,m_e^v\) for the two counts at \(e\).
   ```

   These remain local summation variables; no persistent lattice definition is needed.

3. **Explain the corner/side indexing once where it changes role.** In Section 3.4, `σ` indexes corners. In the Section 5 weight paragraph it indexes sides, while `d_{ζ_r}` again uses a corner. The intended one-to-one identification is valid but should be stated. Replace “For each side `σ`, let ...” by:

   ```tex
   Index each side by its preceding retained corner \(\sigma\).
   Let \(z^{t_\sigma}F_K(z)^{d_\sigma}\) be that corner's ordinary
   factor, and put
   ```

   Then the already displayed `W_δ` can directly follow. The existing sentence defining `d_{ζ_r}` is redundant once the indexing is explicit, although retaining it is harmless. The derivative still acts at the actual corner, not on a whole side.

4. **The abstract retains the old trivalent-graph wording.** Delete only “on trivalent graphs” from “the leading color weights on trivalent graphs are independent of K after normalization.” Actual leading `Γ` contains marked bivalent vertices, and this abstract does not need to explain their degree condition. No change to the theorem is involved.

5. **Make the leading-class condition equally precise in the Section 5 opening.** Replace “The leading sum is explicit when all marked vertices have degree two and all other vertices have degree three” by:

   ```tex
   The leading sum is explicit when the \(s\) marks lie at distinct
   degree-two vertices and all other vertices have degree three.
   ```

   The existing proof outline, local-color lemma proof and fixed-graph theorem already state the distinctness correctly. This fix prevents a reader from treating the shared-vertex examples in Figure 6 as leading classes.

All five findings are local notation/exposition issues. They do not require adding an object, definition, new graph, or proof detour.

## Checks that passed

- The auxiliary graph `S`, hatted diagram function, hatted reduced marks, the Full contraction paragraph, and their labels/references are absent throughout the proposed manuscript.
- The remaining hats are the legitimate reversed chain entries `widehat M` and matched powers/coordinates `widehat n`, `widehat x`.
- `ζ_r` is consistently an actual retained corner. Its supporting degree-two vertex remains in `E,V`; different face marks may share a vertex in distinct corners.
- The Section 3 graph product points each marked corner's own displayed factor. It explicitly restricts the derivative's scope even when other factors use the same face variable.
- The exact reconstruction uses one coefficient in the `s` face variables. No `Λ` definition, outside side-count sum, or old `prod m_ζ` mark multiplicity remains.
- The marked coefficient lemma uses the explicit expression `z^t F_K(z)^d`; no persistent `C(z)` or additional named corner series was introduced.
- Unmarked factors alone are described as having finite critical values. Marked corners are kept separate and referred to their coefficient lemma.
- The direct graph bound uses `|E|≤3h+s`; the leading condition is `|E|=3h+s`. No minimum-degree-three `3h−|E|≥0` assertion is left for the actual marked graph.
- The graph integral uses the face slack directly. It avoids an extra named marked-length variable or a second integral notation.
- The main proof sums finitely many actual `Γ` classes. It does not reintroduce grouping by another graph.
- The scalar cutoff/matching symbol `η` is distinct from the retained marks `ζ`; no hatted-mark alias is needed.
- The English uses familiar verbs and direct sentences. The additional analysis concerns the actual marked-corner weights needed by the requested reconstruction. There is no manuscript account of abandoned approaches or reviewer-facing explanation.
- The main theorem block remains byte-identical to the previous source; its hash is `7a4ba02f0b3dd7a753f3f0a30c8fa8d68d5bdd251870d15aa3bf3c18c67adf72`.

## Figure-source consistency

The nine figure sources are unchanged by this manuscript integration. Their labels were checked against the new convention:

- Figure 2(b,c) use endpoint colors `a−1,a` in equal-sized circles, with the retained index identities and arrow directions. Panel (c) has no repeated lower expectation formula.
- Figure 5(a,c) use `Υ` and `Γ`; its marked bivalent vertex is retained after the unmarked chains are suppressed.
- Figure 6 marks corner occurrences at retained bivalent vertices. The two opposite-corner marks on one vertex agree with the definition. These are valid illustrative classes; the caption does not claim they are the leading classes.
- Figure 9 keeps `x,y` for endpoints, `δ_x,δ_y` for end data, and `δ_e` leaders at both short end portions, including the two incidences of a loop.
- No auxiliary `S` or hatted mark/function appears in any mathematical TikZ label. Math labels remain in TeX math environments.

No redraw is needed for the direct convention. Final compilation and page inspection should use the final integrated source after the local fixes above.

## Editorial assessment

The direct route is easier to follow because the graph fixed in the counting definition is also the graph reconstructed and estimated. The principal gain is the removal of three persistent objects and a regrouping identity, rather than a claim based on source-line or page counts. The marked-corner coefficient estimate is necessary mathematical content and should stay explicit.

After the five local fixes, this changed proof spine has no remaining identified readability or notation obstruction. Mathematical closure remains with the independent mathematical audit and exact Lean correspondence review.
