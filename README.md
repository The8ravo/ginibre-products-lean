# Ginibre products: Lean proof of Theorem 1.1

This project proves the main uniform comparison theorem in `product RMT.tex`
and its literal finite-supremum formulation. The online annotated manuscript includes
reviewed references to corresponding Lean declarations. The original manuscript
is retained in the baseline Git tag `verified-before-cleanup` and a local backup.

The public closed proofs are:

- `GinibreProducts.mainTheorem`, in `GinibreProducts/Main/Theorem.lean`.
- `GinibreProducts.mainSupremum`, in the same file.

The comparison concerns actual real-Gaussian matrix expectations, defined
as Bochner integrals. It covers every positive factor sequence K_N=o(N),
every fixed positive number of traces, and the complete compact positive
power window with the specified matched integer powers. No reconstruction
count or asymptotic comparison hypothesis remains in either theorem.

`Audit/MainCompletion.lean` checks both exact closed target types, prints
the Gaussian expectation and uniformity definitions, and audits both
proofs. They use only `propext`, `Classical.choice`, and `Quot.sound`.
The proof uses no admissions, added mathematical axioms, or native-evaluation
trust extensions.

## Reproduce the final verification

The pinned environment is Lean 4.32.1, commit
`f054605aea4b840552cca2e725580bffd1e1b704`, and mathlib commit
`520045ab14e26149ee970e2e617ca04b09bde5d6`.
The Lake manifest pins the transitive dependencies.

For a first clone on another Windows computer, install PowerShell 7,
Python 3.10 or later, Git, and Elan. Ensure `pwsh`, `python`, `git`, and
`lake` are on `PATH`. Use Elan's default `%USERPROFILE%\.elan` location,
where the checker expects the pinned Lean executable.

From the clone's root folder, use the checked-in toolchain and dependency
manifest to install Lean, obtain mathlib's precompiled dependencies, and verify:

```powershell
elan toolchain install leanprover/lean4:v4.32.1
lake exe cache get
pwsh -NoProfile -File .\verification\CheckMainClosure.ps1
```

The cache command follows the pinned mathlib README and cache documentation.
It downloads dependency build files; the final checker builds this project's
entire proof closure afresh.

On this PC, with dependencies already available, use the bundled PowerShell
from this folder:

```powershell
$projectPowerShell = Join-Path $env:USERPROFILE '.cache\codex-runtimes\codex-primary-runtime\dependencies\native\powershell\pwsh.exe'
& $projectPowerShell -NoProfile -File .\verification\CheckMainClosure.ps1
```

This freshly compiles the entire root audit import closure, verifies the
closed main types and their permitted axioms, checks source and tool hashes,
and writes `verification/main-completion-verified.json` only on success.
The mathlib tracked tree must match its pinned revision. The dependency scheduler
permits up to twelve independent compiler processes with two Lean worker threads
each. It waits for every imported local module and limits new processes when
available memory is low. A shared queue with twelve slots coordinates concurrent checkers.

For an interrupted development check, `CheckProject.ps1 -Resume -Jobs 12` reuses
only checkpoints with matching source, object, import and verification-input
hashes. The final certificate always performs a fresh build without this reuse.
Compiler warnings are collected across the dependency closure for a single
cleanup pass. Any warning makes a strict check fail; only warning-free modules
can be reused by the next strict development check.

The thread benchmarks and performance review in `verification` document the
choice of two threads per compiler and the process and memory admission tuning.
The reviewed cache migrations preserve development work under unchanged proof
checking rules. They do not produce a final certificate; historical tool and
checkpoint snapshots are excluded from the clean installation.

`lake build` builds the library and audit roots. `CheckProject.ps1 -ListOnly`
lists the verified project's import order.

## Manuscript and Lean alignment

The manuscript reconstructs each marked reduced ribbon graph `Γ` directly.
Marked bivalent vertices remain in the graph. A specified marked corner
contributes `z C'(z)`, and the leading graphs satisfy `|E| = 3h + s`.
There is no auxiliary fully contracted graph or grouped diagram function
in the paper. Its main theorem is unchanged.

The direct retained-`Γ` packet interface proves a bijection between the
original matching fibre and independent chain, tree and prescribed-corner
marked-position data. Both inverse laws preserve the original matching;
`Ribbon.RetainedTracePacket.natCard_fibre` gives the finite-support
raw-plan count. Local interfaces also prove fixed-corner pointing,
marked-corner coefficient estimates, the bivalent critical-mass identity
and the leading-graph degree criterion.

The paper's compact endpoint-decoration/`M`-matrix reindexing and its
individual-`Γ` asymptotic are not claimed as literal consequences of this
raw-plan count. The closed Lean main proof still uses internal regrouping
through `Ribbon/MarkedReductionPushforward.lean`. Its two target types are
unchanged. The current revision report records each correspondence's
precise formal scope.

Two unused ribbon modules were removed. The current audit closure has
578 modules; the main proof's 539-module source closure is unchanged.
The marked-vertex and direct-marked audit files now request 43 and 141
targets; these are not newly completed audit totals.

The last completed verification checked 580 modules at 2026-10-19T01:58:51.9130578Z,
with zero checkpoint reuse and zero warnings. At the author's request,
the repeat run was cancelled before completion. Static source checks
confirm that every retained mathematical module matches that verified
version; the two audit files changed only imports and print requests.

All 37 numbered
manuscript statements have reviewed correspondence notes that distinguish
proofs, supporting components, definitions and specifications. The
stronger Berry–Esseen rate in the one-face paper proof remains outside
the literal formal scope; the uniform limit needed there is proved.

Current evidence is in `website/qa/author-update-2026-10-18.json` and
`website/qa/source-continuity.json`. The earlier verification receipt
remains historical; no fresh verification of the 578-module closure
is claimed.

## Proof organization

- `Model` and `Probability`: actual Gaussian model, integrability, Wick formula.
- `Cumulants` and `Ribbon`: connected matching expansion and faithful marked
  graph reduction/reconstruction, including both inverse laws.
- `Series` and `Decorations`: exact tree, cycle, chain and forest counts.
- `Estimates`, `Limits` and `Tails`: uniform coefficient estimates, fixed-map
  limits and complete defect-tail bounds.
- `Main/ActualPositiveCounts.lean` and `Exceptional/ActualCycleCounts.lean`:
  unconditional original matching counts feeding the final theorem.

The root project contains the required proof closure. `development` retains
additional development sources and historical checks; its exploratory files
are not part of the root build. Historical checkpoint receipts describe their
own dates. `STATUS.md` and the current source-continuity and revision reports
give current status.
