# Ginibre products: Lean proof of Theorem 1.1

This project proves the main uniform comparison theorem in `product RMT.tex`
and its literal finite-supremum formulation. The original manuscript and
`Lean_Formalization_Plan_Ginibre_Products.md` are preserved.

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

From this folder, run:

```powershell
$projectPowerShell = Join-Path $env:USERPROFILE '.cache\codex-runtimes\codex-primary-runtime\dependencies\native\powershell\pwsh.exe'
& $projectPowerShell -NoProfile -File .\verification\CheckMainClosure.ps1
```

This freshly compiles the entire root audit import closure, verifies the
closed main types and their permitted axioms, checks source and tool hashes,
and writes `verification/main-completion-verified.json` only on success.
The mathlib tracked tree must match its pinned revision. The existing shared
checker queue permits one compiler at a time with two Lean worker threads.

`lake build` builds the library and audit roots. `CheckProject.ps1 -ListOnly`
lists the verified project's import order.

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
own dates. `STATUS.md` and the final completion receipt give current status.
