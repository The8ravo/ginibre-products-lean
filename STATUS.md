# Verified project and private paper

Fresh proof closure checked at 2026-10-17T11:18:34.5256480Z: 531 modules,
zero reused modules and zero warnings. Both original main targets are closed,
using only `propext`, `Classical.choice` and `Quot.sound`.

The repeated audit checked the 36 numbered manuscript statements and found
no mathematical mismatch in the main theorem or the key lemma contracts.
It corrected a reversed-index comment, one residual graph subscript and
outdated correspondence notes. Source-index comment/punctuation errors and
two verification-boundary defects are repaired.

This pass removes 25 unused theorem interfaces and one definition, for
216 Lean lines; both recent passes total 600 lines. All 446 retained paper
interfaces have unchanged elaborated types. The manuscript PDF has 33 pages.
The paper proof's stronger Berry--Esseen rate has no literal Lean counterpart;
the weaker uniform convergence needed for the proposition is formally proved.

Current evidence: `verification/main-completion-verified.json` and
`website/qa/repeat-statement-audit.md`.

Private website: https://ginibre-products-paper.zouguangyi2001.chatgpt.site

Private GitHub: https://github.com/The8ravo/ginibre-products-lean

Current illustration and notation revision: Figures 2, 5, 6, 7 and 9, with all 36 numbered mathematical statements and all Lean sources unchanged. Current visual evidence: `website/qa/figure-notation-revision.md`.
