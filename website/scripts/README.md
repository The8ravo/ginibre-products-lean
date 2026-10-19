# Manuscript content generation

The content generator reads the manuscript and selected Lean sources without
changing either input. The annotation and packaging scripts prepare the
separate online TeX and download package. They do not invoke Lean, install
packages, or use a network service. Python 3.10 or newer uses only the
standard library.

From a clone's `website` directory (or the current staging site's directory), run:

```powershell
python scripts/generate_paper.py
python scripts/test_generate_paper.py
python scripts/validate_math.py
python scripts/audit_statement_coverage.py
python scripts/audit_navigation_coverage.py
python scripts/test_navigation_links.py
```

The generator walks the website's ancestors for a directory containing both
`product RMT.tex` and `GinibreProducts/Main/Theorem.lean`. That repository is
the default manuscript/source root, so the same scripts work after cloning
to another directory or computer. An incomplete clone requires explicit
paths instead of silently reading an unrelated Desktop manuscript.

Only the current staging layout, recognized by an ancestor's
`work/GinibreProducts/GinibreProducts/Main/Theorem.lean`, has a fallback to
the current user's `Desktop/product RMT/product RMT.tex`. No private username
or absolute machine path is stored in the scripts. The generator's
`--source`, `--lean-root`, `--output`, and `--anchors` options always override
discovery. For example, from a repository root:

```powershell
python website/scripts/generate_paper.py --source "product RMT.tex" --lean-root . --output website/dist/paper.json
python website/scripts/validate_math.py --node node
```

`validate_math.py` uses an explicit `--node` executable first, then `node` on
PATH. Only if neither is available does it use an already installed local
runtime bundle under the current user's home directory. If none is found,
it asks for `--node`; it never installs or downloads a runtime. The KaTeX
default is the already supplied local `dist/vendor/katex/katex.js`, which
can be changed with `--katex`. All validation stays offline.

Run the generator again after Lean source cleanup, then run the formula
validator. Declaration lines and SHA256 hashes are extracted anew; they are
never copied from the old blueprint's verification narrative. A generator
rerun intentionally clears the previous formula-validation diagnostic until
the validator has checked the newly generated HTML.

## Stable `paper.json` schema, version 1

| Field | Content |
| --- | --- |
| `metadata` | `title`, escaped `titleHtml`, `authors: [{name, affiliations: [text]}]`, manuscript `date`, and `source: {fileName, sha256, lineCount, byteSize}`. |
| `abstractHtml` | Abstract paragraphs, with raw escaped TeX delimiters for local KaTeX. No duplicated title or authors. |
| `sections` | Main sections and alphabetically numbered appendices: `{id, number, title, titleHtml, level: 1, labels, source, html, blocks}`. `html` includes that section's h2, subsections, statements, proofs, paragraphs, equations, and lists. The bibliography is already at the end of the sixth section. |
| `sections[].blocks` | Ordered top-level content blocks: `{id, kind, source, html}`. Statement and proof HTML retains its nested paragraphs and formulas. |
| `toc` | Flat ordered heading list: `{id, number, title, titleHtml, level, parentId, starred, labels}`. The unnumbered “How the proof works” heading has `number: null`. |
| `articleHtml` | Complete central-paper content, including `<header class="paper-title">`, abstract, all sections, and references. Use this **or** a custom metadata header plus `abstractHtml` and `sections[].html`; do not render both. |
| `labels` | Map of each exact source label to `{id, kind, number, display, source: {line}}`. Aliases retain their own HTML anchors while `id` identifies their shared block. |
| `statements` | Numbered statement objects: `{id, kind, title, titleHtml, number, labels, sectionId, source, uses, usesKind, leanAnchorIds, leanNotes, annotationSource, proofIds}`. Shared theorem numbering follows the source preamble. Explicit TeX annotations supply the ordered links; shared notes explain split formal proofs or representation differences. |
| `proofs` | Proof objects: `{id, title, proofOf, source}`. The final separately placed proof correctly targets `main-theorem`. |
| `math` | Every display row: `{id, number, labels, tex, renderTex, source}`. `tex` retains its formula; `renderTex` only removes numbering controls and wraps align rows in KaTeX's `aligned` environment. Equation numbers are external HTML text. |
| `leanAnchors` | Selected declarations: `{id, qualifiedName, name, kind, file, line, sourceEndLine, signature, signatureScope, sourceSha256, manuscriptLabels, statementLabels, statementNotes, retainedModule, role, note, verification}`. Definitions may include `definitionSource`. The signature is exact source text; section variables and typeclass context remain in the linked module. File paths are relative to the Lean repository root. |
| `explicitLeanReferences` | Every `\\leanref{qualified.name}` annotation, with its exact statement ID and manuscript line. These references override fallback label mappings. |
| `symbols` | Reviewed notation entries, exact declaration IDs, scope/conversion notes, role, TeX spelling, source lines, and inline occurrence counts. A glossary-only entry has count zero. |
| `equationLinks` | Reviewed formula correspondences with the actual equation-row ID, optional original number, role, scope note, exact declaration IDs, and TeX annotation line. Unnumbered targets also bind their unannotated formula SHA256. |
| `symbolOccurrences` | Each explicit `\\leansymbol{ID}{original TeX}` call, with its current source line and unchanged formula fragment. |
| `references` | Every exact `ref`/`eqref` occurrence, including its source line and resolved target. |
| `citations` | Every citation occurrence and resolution status. |
| `bibliography` | List of `{key, label, id, tex, source, html}`. The original arXiv link is retained. Do not append these entries again when rendering `sections[].html`. |
| `diagnostics` | Source/parsed environment inventories, content counts, unresolved references, unsupported constructs, and the narrow scope of the Lean source index. `mathValidation` is added by the local formula validator. |

Semantic content hooks for the frontend:

- `.paper-statement[data-statement-id]` matches `statements[].id`.
- `.statement-title`, `.paper-proof[data-proof-of]`, `.proof-title`, and `.qed`.
- `.paper-heading[data-level]`, `.paper-ref[data-label]`, `.paper-cite`.
- `.math` holds escaped `\(...\)` or `\[...\]` delimiters; it contains no
  generated executable markup.
- `.equation-row[id]` holds `.math` and, when numbered, `.equation-number`.
- Additional exact labels on the same source object use `.paper-anchor[id]`.

`uses` means **manuscript cross-references actually present in the statement
or its proof**. It is not a fabricated Lean proof-dependency graph.
`leanAnchors[].verification` is always `source-index-only`: this generator
does not infer a compilation certificate from a file's presence. A target
proposition such as `MainTheoremStatement` is marked `role: specification`
and is not presented as a proof of that proposition. Related supporting
components are explicitly distinguished from full statement proofs. The
separate repository verification/source graph may supply stronger evidence.
The main statement lists the unconditional `GinibreProducts.mainTheorem`
and `GinibreProducts.mainSupremum` proof declarations first; its proposition
definition is retained as a secondary specification link.

## Explicit manuscript annotations

The reviewed manuscript contains `\leanref{fully.qualified.name}` calls
immediately after every numbered statement. The small preamble macro
prints each exact name with `\nolinkurl` for safe line breaking in the PDF.
The website parser records these calls as source annotations and renders
the names through its correspondence footer. They do not become extra
mathematical text or duplicate paragraphs in `articleHtml`.

To prepare a new review copy from an **unannotated** original, use:

```powershell
python scripts/annotate_manuscript.py --source "../original-unannotated.tex" --output scripts/annotated-product-RMT.tex
```

This command never writes to its input. It refuses an already annotated
input or an output path equal to its input, and verifies that removing only
its annotation blocks recovers the original bytes exactly. The receipt is
`qa/annotation-preservation.json`. Author review and integration into the
main TeX file are separate steps.

For the staged review copy, the complete content checks are:

```powershell
python scripts/generate_paper.py --source scripts/annotated-product-RMT.tex
python scripts/test_generate_paper.py --source scripts/annotated-product-RMT.tex
python scripts/validate_math.py
python scripts/audit_statement_coverage.py --source scripts/annotated-product-RMT.tex
```

The current publication uses `scripts/annotated-product-RMT.tex`; its
annotations strip back to `scripts/manuscript-baseline.tex` byte for byte.
The author's `product RMT.tex` remains the separate editable document.
Use the explicit `--source` commands above to regenerate the published
copy. Explicit `--lean-root` paths remain available.

`lean_anchors.json` supplies reviewed roles and correspondence notes; the
explicit TeX names supply each statement's actual ordered links. Unknown
explicit names are looked up in the retained source closure and must
resolve exactly, or generation reports an error. A newly resolved name
without curated metadata is conservatively a `component`, not a complete
proof. The roles `proof`, `component`, `definition`, and `specification` are
kept distinct. In particular, Definition environments link actual
carriers or definitions rather than receiving theorem-proof badges.

`qa/statement-coverage.json` contains every numbered statement, their shared notes,
and their exact declarations, source signatures, file/line locations, and
SHA256 hashes. It checks those hashes against both the current local Lean
files and the separately generated `dist/proof-data.json` retained module
closure. Refresh that source graph after any Lean cleanup before rerunning
this audit. This check does not compile Lean or replace the repository's
separate verification certificate.

## Parsing and completeness

The parser handles this manuscript's document metadata, affiliations,
abstract, numbered and starred section headings, the four shared statement
environments, proof titles, inline/display mathematics, `equation`, `align`,
`align*`, nested arrays/matrices/cases, `notag`, labels, cross-references,
emphasis, TeX text accents, itemized lists, transparent `samepage` wrappers,
and the explicit bibliography. Comments are removed without shifting source
offsets. Text and attributes are HTML-escaped; URLs require HTTP(S).

Unknown text commands remain visibly escaped and are reported. Unknown
block environments remain literal TeX and produce an error. Missing or
duplicate labels and unresolved references are errors. Unsupported syntax is
never silently discarded. The current original manuscript has no unsupported
constructs or unresolved references.

The content tests check shared numbering, skipped align numbers, nested
math row breaks, escaping, accent conversion, unknown-construct retention,
all section/statement/proof/label inventories, every content node's presence
exactly once, unique anchors, all local fragment links, preservation of every
display formula and the inline formula count, the separately placed main
proof, the bibliography, the approved revised-baseline hash and unchanged historical main theorem, and every selected
Lean source line/hash. They also check explicit annotation ownership,
complete numbered-statement coverage, definition/proof roles, byte-exact
original recovery, namespaces, same-line attributes, and local `letI` in
source signatures. Six mocked reproducibility tests check
repository-relative discovery, the gated staging fallback, explicit and
PATH Node precedence, and the requirement that a fallback runtime actually
exist. They do not need a second checkout, temporary source files, or a
network connection.

The generated metadata and QA receipts record the current statement, proof,
label, reference, formula, and source-anchor inventories. Every numbered item
has reviewed exact correspondence notes; composed results remain distinct from
single exported Lean theorems. The parser/content and navigation test suites
check these inventories and source bindings. The formula validator uses the
local KaTeX library with `throwOnError: true` and `strict: error`. The only
trusted math extension is `href` to an exact reviewed `#symbol-ID` fragment;
arbitrary URLs, other trusted commands, and unknown fragments are rejected.

## Symbols and displayed equations

`navigation_links.json` supplies the reviewed notation entries and formula
correspondences, covering all numbered equations and selected unnumbered
defining displays. Removed manuscript aliases are absent from the notation key;
the corresponding exact Lean declarations remain in the source index. It does not claim that every formula has a single literal Lean
theorem. Component notes retain changes of normalization, zero-based indices,
coefficient representations, and hypotheses. The original matching count and
the separately defined generating coefficient are kept distinct.

The TeX uses `\leansymbol{ID}{original math}` inside formulas and
`\leanequation{LABEL}` after mapped displays. Its removable macro and equation
annotation blocks leave the mathematical manuscript byte-identical to the
approved author baseline after stripping. The generated metadata records the current clickable symbol occurrences;
the key also includes glossary-only objects and composed expressions. Whole composite estimates are not automatically linked over the
top of their constituent named symbols.

To refresh annotations from the existing reviewed `match` spellings:

```powershell
python scripts/annotate_navigation.py --source scripts/annotated-product-RMT.tex --original scripts/manuscript-baseline.tex
```

This is an intentional in-place annotation command. It first checks the
designated original bytes, removes its previous navigation annotations, adds
the reviewed links, and checks exact original recovery before saving. The
ordinary content generator remains read-only. `match` spellings are annotation
helper inputs; `scopeLabels` are descriptive research context, not runtime
regular-expression scope rules. Generic or overloaded variables and incidental
substrings should not be added as global matches.

Regenerate the paper, validate its formulas, then run both correspondence
audits and the navigation tests. `audit_navigation_coverage.py` checks the exact
current map, all annotation targets, source hashes and signatures, and the
formula hashes of unnumbered displays. `qa/navigation-coverage.json` is source
and document evidence; the separate fresh Lean closure certificate retains its
own scope. `frontend-tests/test-navigation.cjs` exercises lookup, fragment
trust, roles, source actions, the key, equation controls, and overlay history.

The reader routes `#symbol-ID`, `#equation-LABEL`, and
`#lean/decl/QUALIFIED_NAME` are shared by the website and TeX/PDF hyperlinks.
The current manuscript is compiled in its existing document editor. The
artifact-specific `qa/pdf-qa.json` identifies the current PDF and the exact
author baseline used to compile it, with figure hashes and visual checks.
`math-validation.json` records the HTML and KaTeX hashes. This syntactic
validation does not replace the frontend's separate browser/layout review.

## Direct marked-graph revision

The current manuscript keeps marked bivalent vertices and their specified
corners in `Γ` throughout reconstruction. A marked corner with factor
`C(z)` contributes `z C'(z)`. The whole-graph coefficient uses one variable
per face, and the leading graphs satisfy `|E| = 3h + s`. The auxiliary
fully contracted graph, grouped count and side-multiplicity notation are
absent from the current manuscript and navigation key.

`Ribbon.RetainedTracePacket.natCard_fibre` gives the exact retained-`Γ`
matching-fibre count through independent chain, tree and prescribed-corner
marked-position data, with both inverse laws preserving the original
matching. This raw-plan identity does not by itself establish the paper's
compact endpoint-decoration/`M`-matrix reindexing or individual-`Γ`
asymptotic. The closed main proof retains internal regrouping.

Correspondence notes distinguish full statements, raw-plan identities
and local coefficient or critical-mass results. Current scope and source
identities are recorded in `qa/author-update-2026-10-18.json`; older QA
files remain historical.

## Illustrated revision and downloads

The author-requested revision is recorded in `qa/manuscript-revision.json`;
`manuscript-baseline.tex` is its approved unannotated source. All annotation
audits compare that revision, while an independent historical hash protects
the original main theorem. Figures use `\paperfigure{slug}`, local SVG assets
and `figure_manifest.json`. The parser supports unnumbered paragraph headings
and alphabetic appendix counters; the current author source has no appendices.

`package_manuscript.py --source scripts/annotated-product-RMT.tex` prepares the current
TeX and vector-figure ZIP, validating every member and the rendered-source hash.
The current PDF is compiled from the same author baseline. The online TeX
contains reversible Lean navigation annotations; stripping them recovers
that baseline byte for byte.

For the current cleanup, the author requested no repeat Lean build.
After rebuilding the source index, `publish_previous_verification.py --project PATH`
restores the clearly labelled previous record using `qa/author-source-continuity.json`.
It compares source bytes only and does not claim a fresh build of the current closure.
