# Author-source website correspondence review

Status: passed (staging only; no production Site, ROOT, Git or Lean files changed).

The supplied author source is preserved verbatim in `author-verbatim.tex` (SHA256 `823361345096d7e018b049a7743188ffc5b088a503f060ae1c381dbf81a06b19`). It contains all 136 existing labels and the same 37 numbered statements. There are no obsolete or new labels. The current 431 Lean anchors resolve without diagnostics, including all 229 numbered-statement references.

The main theorem, main limit, direct graph integral, local marked-corner identity, leading critical color sum, fixed-graph theorem and uniform graph/tail bounds are byte-identical as extracted by their existing labels. Other changes are prose, layout and equivalent multiplication/row layout. Existing Lean formal-scope notes therefore remain applicable; the new author source does not authorize promoting direct retained-graph analytic component links to a full theorem correspondence.

No mapping edits are needed. Staged `lean_anchors.json` and `navigation_links.json` are byte-identical to production. Reversible annotations succeed against the author source: 109 symbol entries, 500 symbol occurrences, 71 equation links; removing all annotations recovers the author's exact bytes. All seven unnumbered-display target IDs still select their unchanged original formulas. No persistent symbol has been removed or added; the shorter Figure 9 caption no longer introduces the local aliases f=F_2(u), g=F_2(v).

All 9 native TikZ bodies were compared. Figures 1--8 are identical. Figure 9 removes six x/y endpoint labels (two each in its panels b and c examples), without changing the mathematical geometry. The caption has been shortened and its explanatory weight calculation moved to body prose.

The two Lean pruning candidates `GinibreProducts.Ribbon.MarkedLeadingStratum` and `GinibreProducts.Ribbon.MarkedVertexClassInvariants` have no file references among the 431 anchors and no declaration-name references in symbol/equation navigation (all 22 declarations checked). Their deletion requires no mapping redirects. The linked actual-map leading criterion `RetainedLeadingGraphs.edge_eq_leading_iff` remains available.

Integration: install the author source, regenerate its reversible annotation, render the updated Figure 9 assets from its exact native body, rebuild proof/source data after the pruned closure is verified, and rerun the existing content/navigation/source-download tests. Keep all current components-only scope notes and the one-face Berry--Esseen-rate caveat.
