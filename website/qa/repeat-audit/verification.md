# Bounded verification-integrity recheck

Review scope: the current Desktop project at `C:/Users/Guangyi Zou/Desktop/product RMT`, using the actual current verifier bytes. Production tools, Lean sources, schedulers, certificates, objects, TeX and Site were read only. All fixtures, compiler output, proposed replacements and diffs are confined to this review directory. This is a verifier review, not an independent proof of the paper's mathematical statements.

## Findings reproduced against current production

**P2: audit identifier comparisons are case-insensitive.** `verification/VerifyAxiomAudit.ps1` still uses `-notin` and `Sort-Object -Unique` for Lean identifiers. A fresh run of the pinned Lean executable on `fixtures/CaseSensitiveAxiomCounterexample.lean` defines `Propext : False` and `Quot.Sound : False`, proves the two named dummy targets from them, and prints their actual dependencies. Lean exits 0. The unchanged current production verifier also exits 0 and incorrectly calls those axioms permitted standard axioms. The authentic compiler and verifier logs are saved under `fixtures/` with `authentic-wrong-case-axioms` and `audit-authentic-wrong-case-axioms-current` prefixes. The proposed verifier rejects that very same compiler log.

A second replay gives the unchanged verifier results for `GinibreProducts.MainTheorem` and `GinibreProducts.MainSupremum` against the genuinely selected lower-case `mainTheorem` and `mainSupremum`. The unchanged verifier accepts; the proposal rejects. Conversely, two genuinely distinct targets `Case.foo` and `Case.Foo` must both be accepted when selected explicitly. The proposal accepts them and the original verifier incorrectly rejects them as duplicates.

These results do not show a false project theorem or an extra axiom in the current project. The copied genuine production main audit log uses exactly `propext`, `Classical.choice`, and `Quot.sound`, and both old and proposed verifiers accept it.

**P2: unsupported imports can silently escape the fresh local source closure.** In the isolated graph, `GinibreProducts/Root.lean` has an indented import of an existing `GinibreProducts.Dep`. The unchanged Python graph and a byte-exact current PowerShell reader copy both return only `GinibreProducts.Root, Audit`, omitting that dependency. They agree on the same incomplete closure. The proposed Python and PowerShell readers, and the proposed Site reader, reject the unsupported header before any build or publication.

The prior `ginibre-statement-audit/trust-cleanup.md` also records an authentic stale-object example. This review independently reproduces the omission against the current readers; it does not reuse the old reader copy or rerun a project build.

## Exact proposals

Four complete review-only replacement files are below `proposed/`; matching unified diffs are beside this README:

- `proposed/verification/VerifyAxiomAudit.ps1`
- `proposed/verification/BuildLean.py`
- `proposed/CheckProject.ps1`
- `proposed/website/scripts/build_proof_data.py` (the Site's `scripts/build_proof_data.py`)

`inputs.json` binds each original path and original raw SHA256. `current/` preserves those raw originals. `prepare_proposals.py` regenerates each proposal and diff from current production inputs without writing production files.

The axiom patch uses **ordinal sets** for allowed axioms, found axioms, expected targets, actual targets, membership and uniqueness. Sorting is for presentation only. Command-prefix extraction is case-sensitive. This avoids an additional precision trap: PowerShell's `-cnotin` and `Sort-Object -CaseSensitive` are still linguistic comparisons. In this environment, `propext` and `propext` followed by U+200B compare equal under those operators, although `StringComparer.Ordinal` distinguishes them. The tests include synthetic zero-width distinctions as an exact-string regression; they do not claim those particular strings have been produced by Lean's name printer. Diagnostic matching intentionally remains case-insensitive and also rejects pathless `error:` / `warning:` output.

The header patch introduces a **deliberately restricted header policy**, rather than pretending a line regex parses all Lean syntax:

- Accept blank lines and line or nested block comments.
- Accept one column-zero `import Module.Name` per physical line, with ASCII name components and trailing whitespace/comments.
- Stop only at an explicitly listed ordinary body command. The subsequent body is Lean's responsibility.
- Reject every other nonempty header line, including indented imports, multiline module lists, import modifiers, `module`/`prelude`, quoted module names, and unsupported header continuations.
- Require whitespace/end after an ordinary-command keyword so apostrophe/Unicode-suffixed module names cannot masquerade as body commands. Reject non-CR/LF header line separators where Python and .NET would otherwise disagree about physical lines.
- Reject missing sources for the two project namespaces, including their bare root modules. PowerShell's module dictionaries are ordinal so differently cased child-module names are not conflated.

Python and PowerShell contain the same bounded policy and are tested for parity. The Site reader has the same policy, so it cannot bless a different silently truncated source index. The policy is inline in the existing bound tool files: it adds no runtime helper requiring a ninth certificate tool input. The scheduler's dispatch, caching, object checks, memory admission and process handling are unchanged.

This is intentionally stricter than Lean. A future valid Lean header outside this format should fail explicitly until the policy is deliberately extended with parity tests, or replaced with Lean's own header information. The guard is not a linter or parser for ordinary Lean bodies. It relies on actual Lean compilation to reject imports after the header has ended. It does not rebuild or attest external package objects or the compiler.

## Regression evidence and current impact

Run `run_regressions.py` with the bundled Python. It invokes the real verifier or an exact scratch copy, calls PowerShell only in `-ListOnly` mode for closure fixtures, and compiles one tiny standalone axiom counterexample without producing an object. It never invokes the project scheduler or full closure wrapper.

The preserved defective-reader replays use `current/` snapshots so that these negative controls can still be rerun after the production repair. The receipt reports whether production still matches the original reader snapshots. Do not rerun `prepare_proposals.py` after applying its own proposals: that script intentionally expects the original source patterns.

`freeze.json` binds the final tested replacement files and confirms that all original `current/` snapshots remain byte-identical to `inputs.json`.

`regression-results.json` records **120/120 passing checks**, input hashes, per-case verdicts and compiler/runtime hashes. The suite covers:

- genuine current standard-axiom output, axiom-free output, wrong-case axioms and targets;
- mixed-case axiom deduplication, distinct mixed-case selected targets, repeated exact output/source, unexpected mixed-case output, missing/extra results;
- exact-string zero-width distinctions and case-sensitive command extraction;
- path-bearing, pathless and upper-case warning/error diagnostics;
- canonical/BOM/commented headers and the unsupported-header cases listed above, through all three readers;
- missing local child/root sources and wrongly cased child-module imports;
- unchanged real-source module membership, dependency lists, order, and Python/PowerShell/Site reader agreement.

All **531 current local sources** pass the proposed format. All dependency lists, all 531 closure members and their order are unchanged. The current source-closure fingerprint at this review snapshot is `b83176dfb2033ab8480fef5afc364486fcf22f6fc4d6721fd5e1424e4d0a0f4f` (sorted `module SPACE uppercase-source-SHA256 NEWLINE` rows). The proposal therefore hardens the verification boundary without changing the current Lean proof closure.

Applying the proposals changes three certificate-bound verification inputs; the previous success receipt should then become stale. A new full strict fresh closure and axiom audit are required before publishing a new verified receipt. No such full run was performed by this agent.

Other auxiliary scripts (`verification/CheckRootModule.ps1`, `verification/InstallCleanProject.ps1`, and old reconstruction batch files) also contain import regexes. They are not used by the current `CheckMainClosure.ps1` fresh-certificate path and are not silently claimed hardened by these four proposals. If those separate workflows are revived, apply the same header policy there, or route their dependency enumeration through the hardened reader first.
