# Verified project and private paper

The manuscript reconstructs the marked reduced ribbon graph `Γ` directly,
retaining its marked bivalent vertices and corners. The auxiliary fully
contracted graph and grouped diagram function have been removed. Marked
corners contribute `z C'(z)`; the leading graphs satisfy `|E| = 3h + s`.
The main theorem's statement is unchanged.

The current PDF has 32 pages. The website contains 37
numbered statements and nine figures, with reviewed Lean correspondence
notes.

The current audit closure has 578 modules after removing two unused
ribbon modules. Its audit files request 43 and 141 targets; these
requests have not been rerun.

The last completed verification checked 580 modules at 2026-10-19T01:58:51.9130578Z,
with zero reused modules and zero warnings. The repeat run was
cancelled at the author's request. Static checks confirm that all
retained mathematical sources and the main proof's 539-module source
closure are unchanged. Both original main targets retain their prior
closed proofs, using only `propext`, `Classical.choice` and `Quot.sound`.

The direct retained-`Γ` packet interface proves the exact matching-fibre
bijection and finite-support raw-plan count through independent chain,
tree and prescribed-corner marked-position data. Both inverses preserve
the original matching. The compact endpoint-decoration/`M`-matrix
reindexing and individual-`Γ` asymptotic remain outside this literal scope.
The closed Lean main proof retains internal regrouping through
`Ribbon/MarkedReductionPushforward.lean`.

The stronger Berry–Esseen rate in the one-face proof also remains outside
the literal Lean scope; the required uniform convergence is proved.

Current evidence: `website/qa/author-update-2026-10-18.json` and
`website/qa/source-continuity.json`. The previous verification receipt
is historical; the current 578-module closure has no new complete run.

Private website: https://ginibre-products-paper.zouguangyi2001.chatgpt.site/

Private GitHub: https://github.com/The8ravo/ginibre-products-lean
