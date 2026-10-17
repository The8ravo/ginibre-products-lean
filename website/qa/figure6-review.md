# Figure 6(c) outer-face labels and picture alignment

Edited only the copied `source/marked-reduced.tikz` source for this change.
Panels (a) and (b), headings, ribbon widths, graph shapes, and count/degree
footer rows are unchanged. Panel (c)'s drawing is translated without scaling.

## Exact changes

- Moved the outer face label `3` from `(12.5,1.87)` to the fixed location
  `(12.5,5.03)`, matching panel (b)'s face-label height.
- Moved the `\zeta_3` text from `(12.5,2.40)` to the fixed location
  `(14.55,5.00)`, matching panel (b)'s outer-mark-label height.
- Put all panel (c) graph paths, its two vertex discs, labels for bounded
  faces 1 and 2, their mark labels, all three actual mark diamonds, and all
  three direction arrows into one `yshift=-1.05cm` scope. The unshifted graph
  coordinates and paths are preserved inside that scope. This moves the
  graph's vertical centre from y = 4.00 cm to y = 2.95 cm, matching (a)/(b).
- Moved the outer-face diamond from the lower bridge boundary to the
  upper-right exterior boundary of the right loop. Its source coordinate in
  the translated scope is `(14.639,4.632)`, hence its final page location is
  `(14.639,3.582)`.
- Replaced its bridge-side arrow with
  `(14.732,4.12)--(14.705,4.43)` inside the same translated scope; the final
  page coordinates are `(14.732,3.07)--(14.705,3.38)`.
- Added a thin grey 0.4 pt leader from `(14.55,4.77)` to `(14.639,3.68)`.
  It stops just above the diamond and clearly connects the fixed top label
  to the moved mark without crossing the drawing.
- Added source comments explaining the uniform picture translation and the
  fact that the new marked side belongs to outer face 3.

## Same-face and direction check

The right loop has bounded face 2 inside it; its right-hand exterior boundary
belongs to the common outer face 3. Moving the mark from below the bridge to
that exterior loop boundary therefore keeps it on the same face. Before the
uniform translation, the new diamond is one ribbon half-width outside the
centre curve: the curve point at parameter 0.35 is approximately
`(14.519,4.578)`, and its outward normal offset gives `(14.639,4.632)`.
The uniform translation preserves this relation. The diamond is not on the
inner boundary adjacent to face 2.

The relocated arrow points upward and slightly left along the exterior loop
side. Outer face 3 lies to its right, preserving the direction convention of
panel (c)'s existing face arrows. Translation preserves all face and mark
identities and directions.

## Visual alignment and validation

The graph's centreline extent in (c) is now y = 1.90 to 4.00 cm, centred at
y = 2.95 cm. The latest render confirms that its visual centre aligns with
(a)/(b). Both fixed outer text labels are above the complete drawing, and
the thin leader makes the `\zeta_3` assignment unambiguous. The count and
degree rows remain on their original common baselines.

Compiled the updated standalone QA wrapper with TeX Live 2023 and inspected
the latest 240 dpi PNG render. No clipping, overlaps, missing glyphs,
overfull/underfull boxes, LaTeX warnings, or errors were found. The only log
warning is the expected `shellesc` notice that shell escape is disabled. The
result is one page, 433.653 x 178.049 pt including the 4 pt border, within
the builder's width limit. QA files are in `qa-figure6/` under this review
folder. The PDF marker was already run by the parent and was not rerun.
