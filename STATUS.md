# Verified project and private paper

The cleaned proof closure passed a complete fresh Desktop check at
2026-10-16T04:47:15Z: 531 modules, zero reused modules, zero errors and zero
warnings. Both `GinibreProducts.mainTheorem` and `GinibreProducts.mainSupremum`
are closed proofs and use only `propext`, `Classical.choice` and `Quot.sound`.
The current certificate is `verification/main-completion-verified.json`.

The scheduler supports twelve independent Lean processes, with two threads
per process and memory-aware admission. Twelve actual processes were observed.
`README.md` contains the verification command for this PC and first-clone setup.

All 19 numbered manuscript statements have corresponding Lean references
(79 explicit links in the website). The annotated TeX preserves the original
mathematical text, and the checked PDF has 27 pages. The website includes the
complete paper, searchable source, exact declaration locations and fresh
verification downloads.

Private website, restricted to the owner account:
https://ginibre-products-paper.zouguangyi2001.chatgpt.site

Private GitHub repository:
https://github.com/The8ravo/ginibre-products-lean

Website source commit: `1dc7c44d0d6d342fdff453217d752f5432608fd9`.
The pre-cleanup source is retained by tag `verified-before-cleanup`;
twelve retired files and earlier local evidence are archived under `development`.
The original manuscript is also backed up there. The `website` directory
contains the exact committed website source and checked static output.
