# Verified project and private paper

The current manuscript retains marked bivalent vertices in the reduced ribbon
graph `Γ`. They count as vertices and split edges. Figures 2, 5 and 6 agree with
this convention. The current PDF has 33 pages; the website contains all 36
numbered statements and nine figures. The main theorem's statement is unchanged.

Fresh proof closure checked at 2026-10-18T07:16:41.3830222Z: 546 modules,
zero reused modules and zero warnings. Both original main targets are closed,
using only `propext`, `Classical.choice` and `Quot.sound`.

The Lean proof now constructs the actual marked graph from a Wick gluing,
proves independence of pruning and suppression choices, and proves the exact
regrouping into fully contracted graphs `S`. The existing chain estimates apply
to these grouped counts. `Main/ActualPositiveCounts.lean` uses that regrouping;
the two main theorem types are unchanged.

The previously proved general finite-multiplier convolution lemma remains in
the decorated-edge proof. The earlier cleanup removed four unused theorem
interfaces and one definition (97 lines). The stronger Berry–Esseen rate in
the one-face paper proof remains outside the literal Lean scope; the uniform
convergence required there is proved.

Current evidence: `verification/main-completion-verified.json`,
`Audit/MarkedVertices.lean`, and `website/qa/marked-vertex-revision.json`.
Earlier reports describe their own source hashes and revision dates.

Private website: https://ginibre-products-paper.zouguangyi2001.chatgpt.site/

Private GitHub: https://github.com/The8ravo/ginibre-products-lean
