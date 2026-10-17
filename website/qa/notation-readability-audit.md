# Notation and readability audit

Reviewed the complete `before/manuscript-baseline.tex` (1,601 lines), the nine root-level `source/*.tikz` figure bodies, `source/captions.json`, and the symbol-role entries in `sites/ginibre-products/scripts/navigation_links.json`. Source was rechecked at 2026-10-17 09:48 PDT while the assigned figure edits were in progress. Baseline SHA-256: `9416aa6f9bb41779995387cbb509af28d0de6a834f3500054714bb2bb86828e9`.

This is a notation/readability review. It does not certify mathematical correctness, external dependencies, rendered layout, or the final integrated manuscript. No manuscript or figure source was edited; no compilation was run.

## Prioritized findings

1. **Minor presentation issue — finish the Figure 2 caption after adding panel (c).** The current `source/wick-gluing.tikz` has a third panel showing `\mathbb E[(X_a)_{ij}(X_a)_{kl}]`, with identifications `i=k`, `j=l`, and matching face directions. The caption at `source/captions.json:10`, like baseline line 135, still describes only (a) and (b), then says that equal signs are also permitted. This leaves the new panel's defining distinction implicit. Short fix: replace that final sentence by “(c) Pairing two \(+\)-edges identifies \(i=k\) and \(j=l\); their face arrows agree. Two \(-\)-edges are also allowed.” Keep the final manuscript caption synchronized. The existing panel (b) convention `i=l`, `j=k` is consistent with the transpose and should stay.

2. **Optional minor clarification — distinguish individual block labels from block generating functions.** At `source/chain-decoration.tikz:24`, the three fixed blocks are labeled `B_1,B_2,B_3`. The surrounding manuscript defines `B_{ik}(u,v)` as the generating function summing the allowed upper turns (baseline lines 420–438); it never defines a single-index `B_j` family. All three pictured blocks have lower endpoint colors zero, so their sequence numbers cannot be interpreted as the existing color indices. Short fix, if desired: use the textual labels “block 1,” “block 2,” and “block 3.” This needs no new notation or prose definition. It is not a mathematical error.

## Confirmed issue already resolved during the figure edit

The first read of Figure 9 used italic `M_K` in its middle label and product formula, whereas the text, caption, and navigation metadata use `\mathsf M_K`. The fresh root source at `source/chain-decoration.tikz:65` and `:74` now uses `\mathsf M_K` in both places. No further change is needed to that font. Rebuild generated/embedded copies from this source during integration; the existing `source/output/tikz/chain-decoration.tikz` inspected during this review was still the earlier generated copy.

## Symbol-role checks that need no change

- `\Upsilon` denotes an original colored ribbon graph; `\Gamma` denotes its reduction. The current Figure 5 titles now match those roles. The Appendix B use of `\Gamma` is explicitly introduced as the gamma function at baseline line 1586, so it is not a graph-name collision.
- `\mathscr R_K(n)`, `\mathscr R_K^{\mathrm{conn}}(n)`, `\mathfrak F_{K,h}(n)`, and `\mathfrak F_{K,\Gamma,\zeta}(n)` keep their stated graph-family/count roles. `F_K` is consistently the tree series. Their font distinctions are purposeful.
- Actual lower colors `i,j` and the reversed indices `a=K-i`, `b=K-j` are explicitly connected at baseline lines 671–675 and 805. The hats on `\widehat M` have a defined role; no alias needs replacing.
- The point/side use of `\zeta_r` is expressly stated at baseline line 249. The side variables `z_\sigma`, counts `m_\sigma`, and rescaled lengths `y_\sigma` are introduced in that order and retain those roles. The `u,v` ordering stays consistent between edge series, counts, and integrals.
- Proof-local uses of `m`, `r`, `d`, `x,y`, `X,Y`, and `c` have local introductions. Examples include `m=\min\{a,b\}` in the matrix calculation, `d` as a number of direct edges in the color-bound proof, and `X=F_K-1` in the exceptional-cycle proofs. Their reuse does not justify global renaming.
- The manuscript's `|E|`, `|V|`, and degree notation are readable as written. No scalar aliases or new explanatory definitions are recommended.

## Source-only check of the requested diagram changes

The current root figure bodies contain Figure 9's paired leaders to both short endpoint segments, including both incidences of each loop; its endpoint labels are `x,y`. Figure 7's duplicate bottom equation is absent. Figure 5 has “Ribbon graph \(\Upsilon\)” and “Reduced ribbon graph \(\Gamma\).” Figure 2 contains the `XX` third panel with separate matrix and face arrows. These are source observations, not a rendered-layout sign-off. Apart from the caption follow-through above, no further confirmed persistent-symbol collision was found in the complete baseline text.
