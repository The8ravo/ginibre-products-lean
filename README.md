# Ginibre products: Lean proof of Theorem 1.1

This project proves the main uniform comparison theorem in `product RMT.tex`
and its literal finite-supremum formulation. The online annotated manuscript includes
reviewed references to corresponding Lean declarations. The original manuscript
is retained in the baseline Git tag `verified-before-cleanup` and a local backup.

The public closed proofs are:

- `GinibreProducts.mainTheorem`, in `GinibreProducts/Main/Theorem.lean`.
- `GinibreProducts.mainSupremum`, in the same file.
- `GinibreProducts.traceComparisonWithWishart`, in `GinibreProducts/Main/TraceMomentBound.lean`.
  It includes the uniform mixed-moment bounds stated in the November manuscript.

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

The November manuscript uses a transfer matrix on adjacent colors to reconstruct
the chains between retained vertices. The marked corners remain in the diagram.
The private reader, PDF, and TeX download use this author revision.

Theorem 1.1 is available as `GinibreProducts.traceComparisonWithWishart`,
including both uniform moment bounds. It uses the historical trace-comparison
proof. The latest Lean additions establish the edge transfer, the Raney
coefficient at a marked corner, and the leading two-state color sum. The
complete endpoint-assignment proof of reconstruction and the fixed-diagram
limit in the new representation are not closed in Lean. Theorem 1.2 (joint GOE
edge limit and Tracy–Widom law) has no closed Lean proof in this project.

The old main proof's 539 mathematical modules match the historical full build
byte for byte. New and edited Lean files were checked against pinned imports
from the historical build. The full project was not rebuilt for this revision.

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
own dates. `STATUS.md` gives current status.
