# Lean pruning review — author draft, 18 October 2026

The revised author draft preserves all 136 manuscript labels and all 37 numbered statements. Its changes do not justify removing the mathematical reconstruction, marked-corner coefficient, or graph-mass components linked by the website.

Two audit-only convenience modules can be removed:

| Module | Lines | Declarations | Why removable |
|---|---:|---:|---|
| `Ribbon/MarkedLeadingStratum.lean` | 142 | 14 | Only `Audit.DirectMarked` imports it. It repackages actual leading-degree criteria as auxiliary quotient predicates, counts, and mark/vertex equivalences. The manuscript-linked `RetainedLeadingGraphs.edge_eq_leading_iff` already states the actual leading criterion. |
| `Ribbon/MarkedVertexClassInvariants.lean` | 73 | 8 | Only the preceding module and `Audit.MarkedVertices` import it. After the first deletion, its quotient bivalent-count wrappers have no remaining proof or website consumer. Actual retained-map bivalent bounds remain. |

The active import graph contains 580 source modules. Both deleted modules lie outside the 539-module `Main.Theorem` closure and outside the 573-module closure needed by the current website anchors. Their 22 declared names occur outside the pair only in 16 audit print requests. Neither website map refers to a removed module or declaration; the site-map reviewer independently checked all 431 anchors and navigation entries.

The staged change removes those two source files and their two imports/16 print requests. The audit closure becomes 578; the main proof closure remains 539, with exactly the same source files. `Audit.DirectMarked` retains 141 targets, `Audit.MarkedVertices` retains 43, and the two closed main targets remain separately audited. No checker, theorem statement, or proof hypothesis is changed.

`lean-pruning-manifest.json` binds the old/new source hashes, exact deleted lines, declaration list, references, and closure counts. Staged replacement audit files are under `lean-pruning-stage/Audit/`. Existing LF line endings are preserved. This is a static reachability/reference review; the resulting 578-module project still requires compiler verification before a new certificate is claimed.

Further removing the 39 other audit-only modules would discard currently linked support for the new marked-corner manuscript. They are not redundant merely because the main theorem retains its original valid internal proof route. No such deletion is recommended.
