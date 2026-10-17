# Verified project and private paper

The current proof closure passed a complete fresh check at
2026-10-17T10:34:07.0431813Z: 531 modules, zero reused modules and zero
warnings. `GinibreProducts.mainTheorem` and `GinibreProducts.mainSupremum`
are closed proofs using only `propext`, `Classical.choice` and `Quot.sound`.
The exact source, object and tool hashes are recorded in
`verification/main-completion-verified.json`.

The revised manuscript has 36 numbered statements, nine figures and a
33-page PDF. Its author source is `website/scripts/manuscript-baseline.tex`;
the online reader and downloadable TeX add reversible Lean navigation.
All 447 selected paper declarations remain available after the cleanup.
The manuscript uses Gamma for the reduced graph and Upsilon for its original
ribbon graph; Figure 5 and the PDF use the same notation.

The cleanup removes 20 unused theorem interfaces and one unused definition,
for a net reduction of 384 lines. The active reconstruction and analytic
proof chain is retained. Verification commands are in `README.md`.

Private website: https://ginibre-products-paper.zouguangyi2001.chatgpt.site

Private GitHub: https://github.com/The8ravo/ginibre-products-lean

The `website` directory mirrors the published source and its current proof
index. Historical source is recoverable through Git; earlier local work is
kept outside the root proof closure under `development`.
